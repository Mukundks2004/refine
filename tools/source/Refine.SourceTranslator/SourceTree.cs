using System.Diagnostics.CodeAnalysis;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;

namespace Refine.SourceTranslator;

internal sealed class SourceTree
{
    private static readonly HashSet<string> Supported =
    [
        "TranslationUnitDecl", "TypedefDecl", "RecordDecl", "FieldDecl", "FunctionDecl", "ParmVarDecl", "VarDecl",
        "CompoundStmt", "DeclStmt", "ForStmt", "IfStmt", "NullStmt", "BinaryOperator",
        "CompoundAssignOperator", "UnaryOperator", "IntegerLiteral", "FloatingLiteral", "CharacterLiteral", "DeclRefExpr",
        "ImplicitCastExpr", "CStyleCastExpr", "ParenExpr", "ArraySubscriptExpr", "MemberExpr",
        "InitListExpr", "ImplicitValueInitExpr", "CallExpr",
        "UnaryExprOrTypeTraitExpr",
        "ConditionalOperator", "WhileStmt", "DoStmt", "SwitchStmt", "CaseStmt",
        "DefaultStmt", "BreakStmt", "ContinueStmt", "ReturnStmt", "ConstantExpr",
    ];
    private static readonly HashSet<string> IdProperties =
        ["id", "previousDecl", "typeAliasDeclId", "referencedMemberDecl"];
    private readonly string source;
    private readonly byte[] bytes;
    private readonly List<int> lineStarts = [0];
    private readonly Dictionary<string, string> stableIds = new(StringComparer.Ordinal);
    private readonly Dictionary<string, JsonObject> declarations = new(StringComparer.Ordinal);
    private readonly JsonObject ast;
    public bool UsesAllocationHeader { get; private set; }

    public SourceTree(string source, JsonObject ast, string? allocationHeader)
    {
        this.source = source;
        bytes = File.ReadAllBytes(source);
        for (var i = 0; i < bytes.Length; i++)
            if (bytes[i] == '\n')
                lineStarts.Add(i + 1);
        this.ast = ast;
        if (Text(ast, "kind") != "TranslationUnitDecl")
            throw new FrontendException("compiler JSON is not a translation unit");
        var children = Children(ast);
        for (var i = children.Count - 1; i >= 0; i--)
            if (children[i] is JsonObject node && node["isImplicit"]?.GetValue<bool>() == true)
                children.RemoveAt(i);
        NormalizeInitializers(ast);
        RewriteIds(ast);
        MarkAllocationDeclarations(children, allocationHeader);
        Visit(ast, Text(ast, "id"));
        foreach (var declaration in declarations.Values.Where(n => Text(n, "kind") == "TypedefDecl"))
            if (Text(declaration, "name") == "refine_index" && CanonicalType(declaration) != "long long")
                Fail(declaration, "refine_index must be a typedef of long long");
        foreach (var node in Walk(ast))
        {
            if (node["type"] is JsonObject type)
                type["isIndexTypedef"] = IsIndexType(type);
            if (Text(node, "kind") == "DeclRefExpr" &&
                !declarations.ContainsKey(Text(node["referencedDecl"] as JsonObject, "id")))
                Fail(node, "declaration reference could not be resolved");
        }
    }

    private void MarkAllocationDeclarations(JsonArray children, string? header)
    {
        if (header is null)
            return;
        var file = source;
        foreach (var node in children.OfType<JsonObject>())
        {
            var location = Primary(node["loc"] as JsonObject);
            if (Text(location, "file") is { Length: > 0 } path)
                file = path;
            if (location?["includedFrom"] is null || !SameSourceFile(file, header))
                continue;
            var name = Text(node, "name");
            if ((Text(node, "kind"), name, CanonicalType(node)) is not
                (("TypedefDecl", "size_t", "unsigned long") or
                 ("FunctionDecl", "malloc", "void *(size_t)") or
                 ("FunctionDecl", "free", "void (void *)")) ||
                Children(node).OfType<JsonObject>().Any(child => Text(child, "kind") == "CompoundStmt"))
                Fail(node, "unexpected declaration in the Refine allocation header");
            node["allocationHeader"] = true;
            if (name is "malloc" or "free")
                node["runtimeFunction"] = name;
            UsesAllocationHeader = true;
        }
    }

    private void NormalizeInitializers(JsonObject node)
    {
        if (Text(node, "kind") == "InitListExpr" && node["array_filler"] is JsonArray filler)
        {
            if (filler.Count == 0 || filler[0] is not JsonObject implicitValue ||
                Text(implicitValue, "kind") != "ImplicitValueInitExpr" ||
                Children(node).Count != 0)
                throw new FrontendException($"{source}: unsupported array initializer representation");
            node["inner"] = new JsonArray(filler.Skip(1).Select(value => value?.DeepClone()).ToArray());
            node.Remove("array_filler");
        }
        foreach (var child in Children(node).OfType<JsonObject>())
            NormalizeInitializers(child);
    }

    public JsonObject Describe(InputDescription input)
    {
        var functions = declarations.Values.Where(n => Text(n, "kind") == "FunctionDecl"
            && Text(n, "name") == input.Entry
            && Children(n).OfType<JsonObject>().Any(c => Text(c, "kind") == "CompoundStmt")).ToArray();
        if (functions.Length != 1)
            throw new FrontendException($"{source}: expected exactly one definition of entry '{input.Entry}'");
        var entry = functions[0];
        var parameters = Children(entry).OfType<JsonObject>()
            .Where(n => Text(n, "kind") == "ParmVarDecl").ToArray();
        var byName = parameters.Where(p => Text(p, "name").Length > 0)
            .ToDictionary(p => Text(p, "name"), StringComparer.Ordinal);
        var sizes = input.Sizes.ToHashSet(StringComparer.Ordinal);
        var buffers = input.Buffers.ToDictionary(StringComparer.Ordinal);
        var scalarNames = input.ScalarParameters.ToHashSet(StringComparer.Ordinal);
        var names = sizes.Concat(buffers.Keys).Concat(scalarNames).ToArray();
        if (parameters.Length != names.Length || names.Any(name => !byName.ContainsKey(name)) ||
            entry["variadic"]?.GetValue<bool>() == true)
            Fail(entry, "entry parameters must match the named size, pointer and scalar bindings");
        var size = input.SizeParameter is { } sizeName ? byName[sizeName] : null;
        if (!input.MachineInput && size?["type"]?["isIndexTypedef"]?.GetValue<bool>() != true)
            Fail(size ?? entry, "the marked model's primary size parameter must have refine_index type (or a typedef alias)");
        foreach (var name in sizes)
        {
            var parameter = byName[name];
            var type = ResolveEntryType(CanonicalType(parameter));
            if (!LeanEmitter.IsIntegralScalar(type) || type == "_Bool")
                Fail(parameter, "size parameters must have integral length types");
        }
        var scalarParameters = input.ScalarParameters.Select(name => byName[name]).ToArray();
        foreach (var parameter in scalarParameters)
        {
            var type = ResolveEntryType(CanonicalType(parameter));
            if (!LeanEmitter.IsIntegralScalar(type) && !(input.UsesEntryContract && type == "double"))
                Fail(parameter, input.UsesEntryContract ?
                    "scalar entry parameters must have supported integral or double types" :
                    "scalar entry parameters must have supported integral types");
        }
        if (input.MachineInput && (buffers.Values.Any(buffer => Regex.IsMatch(buffer.ElementType, @"\brefine_index\b")) ||
            Walk(ast).Any(node => Text(node, "kind") != "TypedefDecl" &&
                (node["type"]?["isIndexTypedef"]?.GetValue<bool>() == true ||
                 Regex.IsMatch(Text(node["type"] as JsonObject, "qualType"), @"\brefine_index\b")))))
            Fail(entry, "refine_index changes execution semantics; use input_model 'marked' for this source");
        var signature = Text(entry["type"] as JsonObject, "qualType");
        var parameterStart = signature.IndexOf('(');
        if (parameterStart < 0 || signature.AsSpan(parameterStart + 1).TrimStart().StartsWith("*"))
            Fail(entry, "entry must return void or a supported integral type");
        var returnSpelling = signature[..parameterStart].Trim();
        var returnType = ResolveEntryType(returnSpelling);
        if (returnType != "void" && !LeanEmitter.IsIntegralScalar(returnType) &&
            !(input.UsesEntryContract && (returnType == "double" || returnType.EndsWith('*'))))
            Fail(entry, input.UsesEntryContract
                ? "entry must return void, a supported scalar, or an object pointer"
                : "entry must return void or a supported integral type");
        foreach (var (name, buffer) in buffers)
            ValidateInputArray(byName[name], buffer);
        var descriptions = new JsonArray();
        foreach (var declaration in declarations.Values)
        {
            descriptions.Add(new JsonObject
            {
                ["id"] = Text(declaration, "id"),
                ["kind"] = Text(declaration, "kind"),
                ["name"] = Text(declaration, "name"),
                ["scopeId"] = Text(declaration, "scopeId"),
                ["type"] = declaration["type"]?.DeepClone(),
                ["span"] = declaration["span"]?.DeepClone(),
            });
        }
        var report = new JsonObject
        {
            ["formatVersion"] = 1,
            ["stage"] = "typed-source-only",
            ["compiler"] = "Zig 0.17.1 embedded Clang",
            ["target"] = "wasm32-freestanding",
            ["source"] = source,
            ["entryId"] = Text(entry, "id"),
            ["sizeParameterId"] = Text(size, "id"),
            ["arrayParameterId"] = input.Arrays.Count == 1 ? Text(byName[input.Arrays.Single().Key], "id") : "",
            ["scalarParameterIds"] = new JsonArray(scalarParameters.Select(p => JsonValue.Create(Text(p, "id"))).ToArray()),
            ["entryReturnType"] = returnType == "void" ? "void" : returnSpelling,
            ["model"] = input.Model,
            ["declarations"] = descriptions,
            ["ast"] = ast.DeepClone(),
        };
        if (input.UsesEntryContract)
        {
            report["inputModel"] = input.InputModel;
            report["entryBindings"] = new JsonArray(parameters.Select(parameter =>
            {
                var name = Text(parameter, "name");
                return (JsonNode)new JsonObject
                {
                    ["id"] = Text(parameter, "id"),
                    ["name"] = name,
                    ["role"] = sizes.Contains(name) ? "size" : buffers.ContainsKey(name) ? "pointer" : "scalar",
                    ["lengthParameter"] = buffers.GetValueOrDefault(name)?.LengthParameter,
                };
            }).ToArray());
        }
        if (input.Complexity.Growth.Exponent is { } exponent)
            report["growthExponent"] = exponent;
        else
            report["complexityKind"] = input.Complexity.Kind;
        return report;
    }

    private JsonObject? EntryTypedef(string name) =>
        declarations.Values.FirstOrDefault(d => Text(d, "kind") == "TypedefDecl" &&
            Text(d, "scopeId") == Text(ast, "id") && Text(d, "name") == name);

    private static bool HasConst(string spelling) => Regex.IsMatch(spelling, @"\bconst\b");

    private static string WithoutConst(string spelling) =>
        string.Join(" ", spelling.Split(' ', StringSplitOptions.RemoveEmptyEntries).Where(part => part != "const"));

    private static int QualifiersStart(string spelling) => spelling.LastIndexOf('*') + 1;

    private static (string Spelling, bool IsConst) StripOuterQualifiers(string spelling)
    {
        var start = QualifiersStart(spelling);
        var qualifiers = spelling[start..];
        var unqualified = string.Join(" ", qualifiers.Split(' ', StringSplitOptions.RemoveEmptyEntries)
            .Where(part => part is not ("const" or "restrict")));
        return ((spelling[..start] + " " + unqualified).Trim(), HasConst(qualifiers));
    }

    private static string NormalizePointerSpelling(string spelling) =>
        Regex.Replace(Regex.Replace(spelling.Trim(), @"\s+", " "), @"\s*\*\s*", "*");

    private string ResolveEntryType(string spelling)
    {
        var name = WithoutConst(spelling);
        return EntryTypedef(name) is { } alias ? WithoutConst(CanonicalType(alias)) : name;
    }

    private void ValidateInputArray(JsonObject array, ArrayDescription expected)
    {
        var pointer = Regex.Match(CanonicalType(array), @"\A(.+?)\s*\*\s*(?:(?:const|restrict)\s*)*\z");
        if (!pointer.Success)
            Fail(array, "array parameter must be a pointer to the configured element type");
        var (pointee, isConst) = StripOuterQualifiers(pointer.Groups[1].Value);
        var alias = EntryTypedef(pointee);
        var (underlying, aliasConst) = alias is null
            ? (pointee, false) : StripOuterQualifiers(CanonicalType(alias));
        isConst |= aliasConst;
        if (isConst != (expected.Access == "read_only"))
            Fail(array, "read_only arrays require const elements; read_write arrays require non-const elements");
        var marked = pointee == "refine_index" ||
            alias is not null && IsIndexType(alias["type"] as JsonObject);
        var matches = expected.ElementType == "refine_index" ? marked : !marked && (expected.ElementType switch
        {
            "u32" => underlying is "unsigned" or "unsigned int",
            "i32" => underlying is "int" or "signed" or "signed int",
            _ => NormalizePointerSpelling(underlying) == NormalizePointerSpelling(expected.ElementType),
        });
        if (!matches)
            Fail(array, expected.ElementType == "u32" ? "u32 array parameter must have type unsigned int * (const for read_only)" :
                $"array parameter must point to '{expected.ElementType}'");
    }

    private void RewriteIds(JsonNode? value)
    {
        if (value is JsonObject obj)
        {
            foreach (var (key, child) in obj.ToArray())
            {
                if (IdProperties.Contains(key) && child is JsonValue scalar &&
                    scalar.TryGetValue<string>(out var raw))
                {
                    if (!stableIds.TryGetValue(raw, out var stable))
                        stableIds.Add(raw, stable = $"n{stableIds.Count + 1}");
                    obj[key] = stable;
                }
                else
                    RewriteIds(child);
            }
        }
        else if (value is JsonArray array)
            foreach (var child in array)
                RewriteIds(child);
    }

    private void Visit(JsonObject node, string scope, bool inAllocationHeader = false)
    {
        var kind = Text(node, "kind");
        if (kind.Length == 0)
            return; // Clang uses empty child slots in ForStmt; keep them in place.
        inAllocationHeader |= node["allocationHeader"]?.GetValue<bool>() == true;
        node["span"] = inAllocationHeader ? null : Span(node);
        node["scopeId"] = scope;
        if (!Supported.Contains(kind) && !kind.EndsWith("Type", StringComparison.Ordinal))
            Fail(node, $"unsupported source node '{kind}' in the initial frontend");
        if (kind == "VarDecl" && (scope == Text(ast, "id") || node["storageClass"] is not null))
            Fail(node, "global/static/extern variables are not supported in the initial frontend");
        if (kind == "RecordDecl" && Text(node, "tagUsed") is not ("" or "struct"))
            Fail(node, "only struct records are supported");
        if (kind == "FieldDecl" && node["isBitfield"]?.GetValue<bool>() == true)
            Fail(node, "bit-fields are not supported");
        if (node["variadic"]?.GetValue<bool>() == true ||
            Text(node["type"] as JsonObject, "qualType").Contains("volatile", StringComparison.Ordinal))
            Fail(node, "variadic and volatile forms are not supported in the initial frontend");
        if (kind is "TypedefDecl" or "RecordDecl" or "FieldDecl" or "FunctionDecl" or "ParmVarDecl" or "VarDecl")
            declarations.Add(Text(node, "id"), node);
        if (kind is "TranslationUnitDecl" or "FunctionDecl" or "CompoundStmt" or "ForStmt")
            scope = Text(node, "id");
        foreach (var child in Children(node).OfType<JsonObject>())
            Visit(child, scope, inAllocationHeader);
    }

    private bool IsIndexType(JsonObject? type)
    {
        var id = Text(type, "typeAliasDeclId");
        var seen = new HashSet<string>();
        while (id.Length > 0 && seen.Add(id) && declarations.TryGetValue(id, out var declaration))
        {
            if (Text(declaration, "name") == "refine_index")
                return true;
            id = Text(declaration["type"] as JsonObject, "typeAliasDeclId");
        }
        return false;
    }

    private JsonObject? Span(JsonObject node)
    {
        var begin = Primary(node["range"]?["begin"] as JsonObject ?? node["loc"] as JsonObject);
        var end = Primary(node["range"]?["end"] as JsonObject ?? node["loc"] as JsonObject);
        if (begin?["offset"] is not JsonValue beginOffset || end?["offset"] is not JsonValue endOffset)
            return null;
        var points = new[] { Primary(node["loc"] as JsonObject), begin, end };
        var included = points.FirstOrDefault(point =>
            Text(point, "file") is { Length: > 0 } file && !SameSourceFile(file, source))
            ?? points.FirstOrDefault(point => point?["includedFrom"] is not null);
        if (included is not null)
        {
            var file = Text(included, "file");
            var location = file.Length == 0 ? "" : $"{file}:{included["line"]}:{included["col"]}: ";
            throw new FrontendException(
                location + "included declarations are not supported in the initial frontend");
        }
        var start = beginOffset.GetValue<int>();
        var stop = endOffset.GetValue<int>() + (end["tokLen"]?.GetValue<int>() ?? 0);
        if (start < 0 || stop < start || stop > bytes.Length)
            throw new FrontendException("compiler returned a source range outside the input file");
        var line = Line(start);
        var endLine = Line(stop);
        return new JsonObject
        {
            ["file"] = source,
            ["offset"] = start,
            ["endOffset"] = stop,
            ["line"] = line + 1,
            ["column"] = start - lineStarts[line] + 1,
            ["endLine"] = endLine + 1,
            ["endColumn"] = stop - lineStarts[endLine] + 1,
        };
    }

    private int Line(int offset)
    {
        var index = lineStarts.BinarySearch(offset);
        return index >= 0 ? index : ~index - 1;
    }

    private static JsonObject? Primary(JsonObject? location) =>
        location?["expansionLoc"] as JsonObject ?? location;
    private static bool SameSourceFile(string path, string expected) => Path.GetFullPath(path).Equals(expected,
        OperatingSystem.IsWindows() ? StringComparison.OrdinalIgnoreCase : StringComparison.Ordinal);
    private static string CanonicalType(JsonObject node) =>
        Text(node["type"] as JsonObject, "desugaredQualType") is { Length: > 0 } canonical
            ? canonical : Text(node["type"] as JsonObject, "qualType");
    private static string Text(JsonObject? node, string key) => node?[key]?.GetValue<string>() ?? "";
    private static JsonArray Children(JsonObject node) => node["inner"] as JsonArray ?? [];
    private static IEnumerable<JsonObject> Walk(JsonObject node)
    {
        yield return node;
        foreach (var child in Children(node).OfType<JsonObject>())
            foreach (var nested in Walk(child))
                yield return nested;
    }
    [DoesNotReturn]
    private void Fail(JsonObject node, string message) =>
        throw new FrontendException($"{source}:{node["span"]?["line"]}:{node["span"]?["column"]}: {message}");
}
