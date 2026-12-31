using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private readonly record struct ScalarType(int Width, bool Signed, bool Marked = false);
    private sealed record ScalarValue(string Text, ScalarType Type);
    private sealed record ScalarVariable(string Target, string Read, ScalarType Type);

    private readonly Dictionary<string, ScalarVariable> scalarVariables = new(StringComparer.Ordinal);
    private bool scalarMode;
    private int scalarSlotCount;

    private static readonly ScalarType MarkedType = new(0, true, true);
    private static readonly ScalarType WordType = new(32, false);
    private static readonly ScalarType IntType = new(32, true);

    private ScalarType ScalarTypeOf(JsonObject node)
    {
        if (node["type"]?["isIndexTypedef"]?.GetValue<bool>() == true)
            return MarkedType;
        return ScalarTypeName(Canonical(node), node);
    }

    private ScalarType ScalarTypeName(string name, JsonObject node)
    {
        name = string.Join(" ", name.Split(' ', StringSplitOptions.RemoveEmptyEntries)
            .Where(part => part != "const"));
        return name switch
        {
            "_Bool" => new(1, false),
            "char" or "signed char" => new(8, true),
            "unsigned char" => new(8, false),
            "short" or "short int" or "signed short" or "signed short int" => new(16, true),
            "unsigned short" or "unsigned short int" => new(16, false),
            "int" or "signed" or "signed int" or "long" or "long int"
                or "signed long" or "signed long int" => IntType,
            "unsigned" or "unsigned int" or "unsigned long" or "unsigned long int" => WordType,
            "long long" or "long long int" or "signed long long" or "signed long long int" => new(64, true),
            "unsigned long long" or "unsigned long long int" => new(64, false),
            _ => UnsupportedType(),
        };

        ScalarType UnsupportedType()
        {
            Fail(node, $"unsupported scalar type '{name}'");
            return default;
        }
    }

    private static string BoolText(bool value) => value ? "true" : "false";

    private static ScalarValue ScalarCast(ScalarType type, ScalarValue value) =>
        new($".cast {type.Width} {BoolText(type.Signed)} ({value.Text})", type);

    private static string ScalarAccount(IEnumerable<string> events, string value)
    {
        var list = events.ToArray();
        return list.Length == 0 ? value
            : $".account [{string.Join(", ", list.Select(e => "." + e))}] ({value})";
    }

    private ScalarVariable DeclareScalar(JsonObject node)
    {
        var id = Text(node, "id");
        var type = ScalarTypeOf(node);
        ScalarVariable variable;
        if (type.Marked)
        {
            var slot = indexSlots.Count;
            indexSlots.Add(id, slot);
            variable = new($".index {slot}", $".index (.local {slot})", type);
        }
        else if (type == WordType)
        {
            var slot = slots.Count;
            slots.Add(id, slot);
            variable = new($".word {slot}", $".word (.local {slot})", type);
        }
        else
        {
            var slot = scalarSlotCount++;
            variable = new($".scalar {slot}", $".local {slot}", type);
        }
        scalarVariables.Add(id, variable);
        return variable;
    }

    private ScalarVariable ScalarTarget(JsonObject node, Scope scope)
    {
        var id = Reference(node);
        if (id == sizeId && !flowMode || scope.Binders.Contains(id))
            Fail(node, "cannot modify the size parameter or an active range counter");
        if (!scalarVariables.TryGetValue(id, out var variable))
            Fail(node, "scalar expression requires a declared scalar local");
        return variable;
    }

    private string ScalarStatement(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        switch (Kind(node))
        {
            case "CompoundStmt":
            case "DeclStmt":
                return Sequence(children.Select(child => Statement(child, scope)));
            case "NullStmt":
            case "TypedefDecl":
                return ".skip";
            case "VarDecl":
                var variable = DeclareScalar(node);
                if (children.Length == 0)
                    return Account(["localWrite"], ".skip");
                var initial = ScalarCast(variable.Type, variable.Type.Marked
                    ? ScalarOperand(children.Single(), scope) : ScalarExpression(children.Single(), scope));
                return $".scalarEval (.assign ({variable.Target}) ({initial.Text}))";
            case "ForStmt":
                return Loop(node, scope);
            case "ParenExpr":
                return ScalarStatement(children.Single(), scope);
            case "IfStmt":
                if (children.Length is not (2 or 3))
                    Fail(node, "unsupported conditional shape");
                var test = ScalarExpression(children[0], scope);
                var yes = Statement(children[1], scope);
                var no = children.Length == 3 ? Statement(children[2], scope) : ".skip";
                return $".scalarIf ({test.Text}) ({yes}) ({no})";
            case "BinaryOperator" when Text(node, "opcode") == "=" &&
                Kind(Bare(children[0])) == "ArraySubscriptExpr":
                return ScalarArrayWrite(node, children[0], children[1], scope, null);
            case "CompoundAssignOperator" when Kind(Bare(children[0])) == "ArraySubscriptExpr":
                return ScalarArrayWrite(node, children[0], children[1], scope, Text(node, "opcode"));
            case "UnaryOperator" when Text(node, "opcode") is "++" or "--" &&
                Kind(Bare(children[0])) == "ArraySubscriptExpr":
                var address = Address(Bare(children[0]), scope);
                var op = Text(node, "opcode") == "++" ? "add" : "sub";
                return Account(address.Events, $".scalarStore ({address.Text}) " +
                    $"(.cast 32 false (.binary .{op} (.word (.load ({address.Text}))) (.const 1)))");
            case "BinaryOperator":
            case "CompoundAssignOperator":
            case "UnaryOperator":
            case "CStyleCastExpr":
            case "ImplicitCastExpr":
            case "ConditionalOperator":
            case "DeclRefExpr":
            case "IntegerLiteral":
            case "CharacterLiteral":
                var expression = ScalarExpression(node, scope);
                return $".scalarEval ({expression.Text})";
            default:
                Fail(node, $"cannot lower scalar statement '{Kind(node)}' with operator '{Text(node, "opcode")}'");
                return "";
        }
    }

    private string ScalarArrayWrite(JsonObject node, JsonObject target, JsonObject rhsNode,
        Scope scope, string? compound)
    {
        var address = Address(Bare(target), scope);
        var rhs = ScalarExpression(rhsNode, scope);
        if (compound is not null)
        {
            var operation = ScalarOperation(compound[..^1], node);
            var left = new ScalarValue($".word (.load ({address.Text}))", WordType);
            var compute = node["computeResultType"] as JsonObject;
            var computeType = ScalarTypeName(Text(compute, "desugaredQualType") is { Length: > 0 } canonical
                ? canonical : Text(compute, "qualType"), node);
            if (!rhs.Type.Marked)
            {
                left = ScalarCast(computeType, left);
                rhs = ScalarCast(computeType, rhs);
            }
            rhs = ScalarBinary(node, operation, left, rhs, computeType);
        }
        var converted = ScalarCast(WordType, rhs);
        return Account(address.Events, $".scalarStore ({address.Text}) ({converted.Text})");
    }

    private ScalarValue ScalarExpression(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        switch (Kind(node))
        {
            case "ParenExpr":
            case "ConstantExpr":
                return ScalarExpression(children.Single(), scope);
            case "ImplicitCastExpr":
                var implicitValue = ScalarExpression(children.Single(), scope);
                if (Text(node, "castKind") is "LValueToRValue" or "NoOp")
                    return implicitValue;
                if (implicitValue.Type.Marked)
                    return implicitValue with
                    {
                        Text = ScalarAccount(["conversion"], implicitValue.Text),
                    };
                return ScalarCast(ScalarTypeOf(node), implicitValue);
            case "CStyleCastExpr":
                if (Canonical(node) == "void")
                    return ScalarExpression(children.Single(), scope);
                var castType = ScalarTypeOf(node);
                return ScalarCast(castType, castType.Marked
                    ? ScalarOperand(children.Single(), scope) : ScalarExpression(children.Single(), scope));
            case "IntegerLiteral":
                return new($".const {Integer(node)}", ScalarTypeOf(node));
            case "CharacterLiteral":
                return ScalarCast(ScalarTypeOf(node), new($".const {Integer(node)}", IntType));
            case "DeclRefExpr":
                var id = Reference(node);
                if (id == sizeId && !flowMode)
                    return new(".index .size", MarkedType);
                var bound = scope.Binders.IndexOf(id);
                if (bound >= 0)
                    return new($".index (.bound {bound})", MarkedType);
                if (scalarVariables.TryGetValue(id, out var local))
                    return new(local.Read, local.Type);
                Fail(node, "scalar expression requires a declared scalar local");
                return new("", default);
            case "ArraySubscriptExpr":
                var address = Address(node, scope);
                return new(ScalarAccount(address.Events, $".word (.load ({address.Text}))"), WordType);
            case "ConditionalOperator":
                var condition = ScalarExpression(children[0], scope);
                var yes = ScalarExpression(children[1], scope);
                var no = ScalarExpression(children[2], scope);
                if (yes.Type.Marked || no.Type.Marked)
                {
                    yes = ScalarOperand(children[1], scope);
                    no = ScalarOperand(children[2], scope);
                }
                var conditionalType = yes.Type.Marked || no.Type.Marked ? MarkedType : ScalarTypeOf(node);
                return new($".select ({condition.Text}) ({yes.Text}) ({no.Text})", conditionalType);
            case "CompoundAssignOperator":
                return ScalarCompound(node, scope);
            case "BinaryOperator":
                var opcode = Text(node, "opcode");
                if (opcode == "=")
                {
                    var target = ScalarTarget(children[0], scope);
                    var rhs = ScalarCast(target.Type, target.Type.Marked
                        ? ScalarOperand(children[1], scope) : ScalarExpression(children[1], scope));
                    return new($".assign ({target.Target}) ({rhs.Text})", target.Type);
                }
                var left = ScalarExpression(children[0], scope);
                var right = ScalarExpression(children[1], scope);
                if (opcode == ",")
                    return new($".sequence ({left.Text}) ({right.Text})", right.Type);
                if (opcode is "&&" or "||")
                    return new($".{(opcode == "&&" ? "and" : "or")} ({left.Text}) ({right.Text})", IntType);
                if (left.Type.Marked || right.Type.Marked)
                {
                    left = ScalarOperand(children[0], scope);
                    right = ScalarOperand(children[1], scope);
                }
                return ScalarBinary(node, ScalarOperation(opcode, node), left, right, ScalarTypeOf(node));
            case "UnaryOperator":
                return ScalarUnary(node, scope);
            default:
                Fail(node, $"unsupported scalar expression '{Kind(node)}'");
                return new("", default);
        }
    }

    private ScalarValue ScalarOperand(JsonObject node, Scope scope)
    {
        var conversions = 0;
        while (Kind(node) is "ParenExpr" or "ImplicitCastExpr")
        {
            if (Kind(node) == "ImplicitCastExpr" && Text(node, "castKind") is not ("LValueToRValue" or "NoOp"))
                conversions++;
            node = Kids(node).Single();
        }
        var value = ScalarExpression(node, scope);
        return value with { Text = ScalarAccount(Enumerable.Repeat("conversion", conversions), value.Text) };
    }

    private ScalarValue ScalarUnary(JsonObject node, Scope scope)
    {
        var child = Kids(node).Single();
        var op = Text(node, "opcode");
        if (op is "++" or "--")
        {
            var target = ScalarTarget(child, scope);
            var postfix = node["isPostfix"]?.GetValue<bool>() == true;
            return new($".increment ({target.Target}) {target.Type.Width} {BoolText(target.Type.Signed)} " +
                $"{BoolText(op == "--")} {BoolText(postfix)}", target.Type);
        }
        var value = ScalarExpression(child, scope);
        if (op == "+")
            return value with
            {
                Text = ScalarAccount([value.Type.Marked ? "indexAdd" : "wordAdd"], value.Text),
            };
        if (op == "!") return new($".not ({value.Text})", IntType);
        if (op is "-" or "~")
        {
            var unary = op == "-" ? value.Type.Marked ? "indexNeg" : "neg" : "bitNot";
            var result = new ScalarValue($".{unary} ({value.Text})",
                value.Type.Marked ? MarkedType : ScalarTypeOf(node));
            if (value.Type.Marked && op == "~")
                Fail(node, "bitwise operations on marked integers are not specified");
            return result.Type.Marked ? result : ScalarCast(result.Type, result);
        }
        Fail(node, $"unsupported scalar unary operator '{op}'");
        return new("", default);
    }

    private ScalarValue ScalarCompound(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        var target = ScalarTarget(children[0], scope);
        var right = ScalarExpression(children[1], scope);
        var opcode = Text(node, "opcode");
        var operation = ScalarOperation(opcode[..^1], node);
        var left = new ScalarValue(target.Read, target.Type);
        var compute = node["computeResultType"] as JsonObject;
        var computeType = ScalarTypeName(Text(compute, "desugaredQualType") is { Length: > 0 } canonical
            ? canonical : Text(compute, "qualType"), node);
        if (!target.Type.Marked && !right.Type.Marked)
        {
            left = ScalarCast(computeType, left);
            right = ScalarCast(computeType, right);
        }
        else
            right = ScalarOperand(children[1], scope);
        var result = ScalarBinary(node, operation, left, right, computeType);
        var converted = ScalarCast(target.Type, result);
        return new($".assign ({target.Target}) ({converted.Text})", target.Type);
    }

    private ScalarValue ScalarBinary(JsonObject node, string operation, ScalarValue left,
        ScalarValue right, ScalarType resultType)
    {
        var marked = left.Type.Marked || right.Type.Marked;
        var comparison = operation is "lt" or "le" or "gt" or "ge" or "eq" or "ne";
        if (marked && operation is "bitAnd" or "bitOr" or "bitXor" or "shiftLeft" or "shiftRight")
            Fail(node, "bitwise operations on marked integers are not specified");
        var result = new ScalarValue($".{(marked ? "indexBinary" : "binary")} .{operation} " +
            $"({left.Text}) ({right.Text})",
            comparison ? IntType : marked ? MarkedType : resultType);
        return comparison || marked ? result : ScalarCast(result.Type, result);
    }

    private string ScalarOperation(string operation, JsonObject node)
    {
        return operation switch
        {
            "+" => "add",
            "-" => "sub",
            "*" => "mul",
            "/" => "div",
            "%" => "rem",
            "&" => "bitAnd",
            "|" => "bitOr",
            "^" => "bitXor",
            "<<" => "shiftLeft",
            ">>" => "shiftRight",
            "<" => "lt",
            "<=" => "le",
            ">" => "gt",
            ">=" => "ge",
            "==" => "eq",
            "!=" => "ne",
            _ => UnsupportedOperation(),
        };

        string UnsupportedOperation()
        {
            Fail(node, $"unsupported scalar operator '{operation}'");
            return "";
        }
    }
}
