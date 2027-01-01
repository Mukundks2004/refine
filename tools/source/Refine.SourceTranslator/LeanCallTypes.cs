using System.Text.Json.Nodes;
using System.Text.RegularExpressions;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private enum CTypeKind { Named, Pointer, Array, Function }

    [Flags]
    private enum Qualifiers { None = 0, Const = 1, Restrict = 2 }

    private sealed record CType(CTypeKind Kind, string Name = "", CType? Inner = null,
        Qualifiers Qualifiers = Qualifiers.None, bool Marked = false, CType[]? Parameters = null);

    // Clang JSON gives expressions' types as abstract C declarators, not type trees.
    private CType CallType(string spelling, JsonObject site, bool forLayout = false)
    {
        var tokens = Regex.Matches(spelling, @"[A-Za-z_][A-Za-z_0-9]*|[0-9]+|\S")
            .Select(match => match.Value).ToArray();
        var position = 0;
        string Peek(int ahead = 0) => position + ahead < tokens.Length ? tokens[position + ahead] : "";

        bool Take(string token)
        {
            if (Peek() != token)
                return false;
            position++;
            return true;
        }

        void Expect(string token)
        {
            if (!Take(token))
                Fail(site, $"unsupported C call type '{spelling}'");
        }

        Qualifiers ReadQualifiers()
        {
            var flags = Qualifiers.None;
            while (true)
                if (Take("const"))
                    flags |= Qualifiers.Const;
                else if (Take("restrict"))
                    flags |= Qualifiers.Restrict;
                else
                    return flags;
        }

        CType ReadType()
        {
            var words = new List<string>();
            var qualifiers = ReadQualifiers();
            while (Peek().Length > 0 && (char.IsAsciiLetter(Peek()[0]) || Peek()[0] == '_'))
            {
                if (Peek() == "struct")
                {
                    words.Add(tokens[position++]);
                    if (Peek().Length == 0 || !(char.IsAsciiLetter(Peek()[0]) || Peek()[0] == '_'))
                        Fail(site, $"unsupported C call type '{spelling}'");
                }
                words.Add(tokens[position++]);
                qualifiers |= ReadQualifiers();
            }
            if (words.Count == 0)
                Fail(site, $"unsupported C call type '{spelling}'");
            var name = string.Join(' ', words);
            CType type;
            if (memoryTypedefs.TryGetValue(name, out var alias))
                type = alias.Marked ? new(CTypeKind.Named, "long long", Marked: true) :
                    CallType(alias.Underlying, site, forLayout);
            else
                type = new(CTypeKind.Named, name switch
                {
                    "signed" or "signed int" => "int",
                    "unsigned" => "unsigned int",
                    "short int" or "signed short" or "signed short int" => "short",
                    "unsigned short int" => "unsigned short",
                    "long int" or "signed long" or "signed long int" => "long",
                    "unsigned long int" => "unsigned long",
                    "long long int" or "signed long long" or "signed long long int" => "long long",
                    "unsigned long long int" => "unsigned long long",
                    _ => name,
                });
            type = Qualify(type, qualifiers);
            foreach (var part in ReadDeclarator().AsEnumerable().Reverse())
                type = part with { Inner = type };
            return type;
        }

        // Each part is a constructor, listed outward from the abstract declarator's hole.
        List<CType> ReadDeclarator()
        {
            var pointers = new List<CType>();
            while (Take("*"))
                pointers.Add(new(CTypeKind.Pointer, Qualifiers: ReadQualifiers()));
            var parts = new List<CType>();
            if (Peek() == "(" && Peek(1) is "*" or "(" or "[")
            {
                position++;
                parts = ReadDeclarator();
                Expect(")");
            }
            while (true)
            {
                if (Take("["))
                {
                    var extent = Peek();
                    if (forLayout)
                    {
                        var start = position;
                        while (Peek() is not ("" or "]"))
                            position++;
                        extent = string.Concat(tokens[start..position]);
                    }
                    else if (extent is not ("" or "]") && extent.All(char.IsAsciiDigit))
                        position++;
                    Expect("]");
                    parts.Add(new(CTypeKind.Array, extent == "]" ? "" : extent));
                }
                else if (Take("("))
                {
                    if (Take(")"))
                        parts.Add(new(CTypeKind.Function));
                    else
                    {
                        var parameters = new List<CType> { ReadType() };
                        while (Take(","))
                            parameters.Add(ReadType());
                        Expect(")");
                        parts.Add(new(CTypeKind.Function, Parameters: parameters is
                            [{ Kind: CTypeKind.Named, Name: "void" }] ? [] : parameters.ToArray()));
                    }
                }
                else
                    break;
            }
            parts.AddRange(pointers.AsEnumerable().Reverse());
            return parts;
        }

        var result = ReadType();
        if (position != tokens.Length)
            Fail(site, $"unsupported C call type '{spelling}'");
        return result;
    }

    private static bool CompatibleCTypes(CType left, CType right, bool checkMarking)
    {
        if (left.Kind != right.Kind || left.Qualifiers != right.Qualifiers ||
            (checkMarking && left.Marked != right.Marked))
            return false;
        if (left.Kind == CTypeKind.Named)
            return left.Name == right.Name;
        if (!CompatibleCTypes(left.Inner!, right.Inner!, checkMarking))
            return false;
        if (left.Kind == CTypeKind.Array)
            return left.Name == right.Name || left.Name.Length == 0 || right.Name.Length == 0;
        if (left.Kind != CTypeKind.Function)
            return true;
        if (left.Parameters is not { } leftParameters || right.Parameters is not { } rightParameters)
        {
            var prototype = left.Parameters ?? right.Parameters;
            return prototype is null || prototype.All(parameter =>
                (!checkMarking || !HasMarkedComponent(parameter)) &&
                (parameter.Kind != CTypeKind.Named || parameter.Name is not
                    ("_Bool" or "char" or "signed char" or "unsigned char" or "short" or "unsigned short" or "float")));
        }
        return leftParameters.Length == rightParameters.Length &&
            leftParameters.Zip(rightParameters).All(pair => CompatibleCTypes(
                pair.First with { Qualifiers = Qualifiers.None },
                pair.Second with { Qualifiers = Qualifiers.None }, checkMarking));
    }

    private static bool HasMarkedComponent(CType type) =>
        type.Marked || type.Inner is { } inner && HasMarkedComponent(inner) ||
        type.Parameters?.Any(HasMarkedComponent) == true;

    private static CType Qualify(CType type, Qualifiers qualifiers) =>
        type.Kind == CTypeKind.Array ? type with { Inner = Qualify(type.Inner!, qualifiers) } :
        type with { Qualifiers = type.Qualifiers | qualifiers };

    private static bool ContainsFunctionType(CType type) =>
        type.Kind == CTypeKind.Function || type.Inner is { } inner && ContainsFunctionType(inner);

    private static string CallTypeSpelling(CType type, string declarator = "")
    {
        var qualifiers = ((type.Qualifiers.HasFlag(Qualifiers.Const) ? "const " : "") +
            (type.Qualifiers.HasFlag(Qualifiers.Restrict) ? "restrict " : "")).TrimEnd();
        if (type.Kind == CTypeKind.Named)
            return $"{qualifiers} {(type.Marked ? "refine_index" : type.Name)} {declarator}".Trim();
        if (type.Kind == CTypeKind.Pointer)
        {
            var pointer = $"*{qualifiers} {declarator}".TrimEnd();
            return CallTypeSpelling(type.Inner!, type.Inner!.Kind is CTypeKind.Array or CTypeKind.Function
                ? $"({pointer})" : pointer);
        }
        var suffix = type.Kind == CTypeKind.Array ? $"[{type.Name}]" : type.Parameters switch
        {
            null => "()",
            [] => "(void)",
            var parameters => $"({string.Join(", ", parameters.Select(parameter => CallTypeSpelling(parameter)))})",
        };
        return CallTypeSpelling(type.Inner!, declarator + suffix);
    }
}
