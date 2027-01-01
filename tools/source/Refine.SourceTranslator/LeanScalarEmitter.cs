using System.Globalization;
using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private readonly record struct ScalarType(int Width, bool Signed, bool Marked = false,
        bool Binary64 = false);
    private sealed record ScalarValue(string Text, ScalarType Type);
    private sealed record ScalarVariable(string Target, string Read, ScalarType Type);

    private readonly Dictionary<string, ScalarVariable> scalarVariables = new(StringComparer.Ordinal);
    private bool scalarMode;
    private int scalarSlotCount;

    private static readonly ScalarType MarkedType = new(0, true, true);
    private static readonly ScalarType WordType = new(32, false);
    private static readonly ScalarType IntType = new(32, true);
    private static readonly ScalarType DoubleType = new(64, false, Binary64: true);

    private ScalarType ScalarTypeOf(JsonObject node)
    {
        if (node["type"]?["isIndexTypedef"]?.GetValue<bool>() == true)
            return MarkedType;
        return ScalarTypeName(Canonical(node), node);
    }

    private ScalarType ScalarTypeName(string name, JsonObject node)
    {
        name = UnqualifiedScalarName(name);
        if (name == "double" && memoryMode)
            return DoubleType;
        if (IntegralScalarType(name) is { } type)
            return type;
        Fail(node, $"unsupported scalar type '{name}'");
        return default;
    }

    internal static bool IsIntegralScalar(string name) => IntegralScalarType(UnqualifiedScalarName(name)) is not null;

    private static string UnqualifiedScalarName(string name) =>
        string.Join(" ", name.Split(' ', StringSplitOptions.RemoveEmptyEntries)
            .Where(part => part != "const"));

    private static ScalarType? IntegralScalarType(string name) =>
        name switch
        {
            "_Bool" => new(1, false),
            "char" or "signed char" => new(8, true),
            "unsigned char" => new(8, false),
            "short" or "short int" or "signed short" or "signed short int" => new(16, true),
            "unsigned short" or "unsigned short int" => new(16, false),
            "int" or "signed" or "signed int" or "long" or "long int" or "__ptrdiff_t"
                or "signed long" or "signed long int" => IntType,
            "unsigned" or "unsigned int" or "unsigned long" or "unsigned long int" or "__size_t" => WordType,
            "long long" or "long long int" or "signed long long" or "signed long long int" => new(64, true),
            "unsigned long long" or "unsigned long long int" => new(64, false),
            _ => null,
        };

    private static string BoolText(bool value) => value ? "true" : "false";

    private static ScalarValue ScalarCast(ScalarType type, ScalarValue value)
    {
        if (type.Binary64)
            return value.Type.Binary64 ? value : new($".intToDouble ({value.Text})", type);
        if (value.Type.Binary64)
            return new($".doubleToInt {type.Width} {BoolText(type.Signed)} ({value.Text})", type);
        return new($".cast {type.Width} {BoolText(type.Signed)} ({value.Text})", type);
    }

    private static ScalarValue ScalarTruth(ScalarValue value) =>
        value.Type.Binary64 ? new($".doubleTruth ({value.Text})", IntType) : value;

    private ScalarValue ScalarTest(JsonObject node, Scope scope) =>
        ScalarTruth(ScalarExpression(node, scope));

    private static string DoubleConstant(double value) =>
        $".doubleConst {BitConverter.DoubleToUInt64Bits(value).ToString(CultureInfo.InvariantCulture)}";

    private ScalarValue DoubleLiteral(JsonObject node)
    {
        var type = ScalarTypeOf(node);
        var text = Text(node, "value");
        if (text == "+Inf")
            return new(DoubleConstant(double.PositiveInfinity), type);
        if (double.TryParse(text, NumberStyles.Float, CultureInfo.InvariantCulture, out var value))
            return new(DoubleConstant(value), type);
        Fail(node, $"unsupported binary64 literal '{text}'");
        return new("", default);
    }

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
        if (memoryMode)
            return MemoryStatement(node, scope);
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
                var test = ScalarTest(children[0], scope);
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
                if (flowMode && NeedsDynamicArray(children[0], scope))
                {
                    var increment = ScalarArrayIncrement(node, children[0], scope);
                    return $".scalarEval ({increment.Text})";
                }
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
        if (flowMode && NeedsDynamicArray(target, scope))
        {
            var value = ScalarArrayAssignment(node, target, rhsNode, scope, compound);
            return $".scalarEval ({value.Text})";
        }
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
        if (callMode && callResults.TryGetValue(Text(node, "id"), out var result) &&
            result.Type.Kind == "scalar")
            return new($".memoryRead ({result.Address})", result.Type.Scalar);
        if (memoryMode && MemoryIsPointer(node))
            return new($".pointerNonzero ({MemoryPointer(node, scope)})", IntType);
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
                var implicitType = ScalarTypeOf(node);
                if (implicitValue.Type.Marked && !implicitType.Binary64)
                    return implicitValue with
                    {
                        Text = ScalarAccount(["conversion"], implicitValue.Text),
                    };
                return ScalarCast(implicitType, implicitValue);
            case "CStyleCastExpr":
                if (Canonical(node) == "void")
                    return ScalarExpression(children.Single(), scope);
                var castType = ScalarTypeOf(node);
                return ScalarCast(castType, castType.Marked
                    ? ScalarOperand(children.Single(), scope) : ScalarExpression(children.Single(), scope));
            case "IntegerLiteral":
                return new($".const {Integer(node)}", ScalarTypeOf(node));
            case "FloatingLiteral":
                return DoubleLiteral(node);
            case "UnaryExprOrTypeTraitExpr" when memoryMode && Text(node, "name") == "sizeof":
                var measured = node["argType"] is JsonObject measuredType
                    ? MemoryTypeName(Text(measuredType, "qualType"), node)
                    : MemoryTypeOf(children.Single());
                if (measured.Size <= 0)
                    Fail(node, "sizeof requires a supported complete type with a fixed size");
                return new($".const {measured.Size}", ScalarTypeOf(node));
            case "CharacterLiteral":
                return ScalarCast(ScalarTypeOf(node), new($".const {Integer(node)}", IntType));
            case "DeclRefExpr":
                if (memoryMode)
                    return MemoryScalarRead(node, scope);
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
            case "MemberExpr" when memoryMode:
                if (memoryMode)
                    return MemoryScalarRead(node, scope);
                if (flowMode && NeedsDynamicArray(node, scope))
                    return new($".memoryRead ({ScalarArrayPointer(node, scope)})", WordType);
                var address = Address(node, scope);
                return new(ScalarAccount(address.Events, $".word (.load ({address.Text}))"), WordType);
            case "ConditionalOperator":
                var condition = ScalarTest(children[0], scope);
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
                if (memoryMode && (opcode is "==" or "!=") &&
                    (MemoryIsPointer(children[0]) || MemoryIsPointer(children[1])))
                {
                    var comparison = $".pointerEqual ({MemoryPointer(children[0], scope)}) " +
                        $"({MemoryPointer(children[1], scope)})";
                    return new(opcode == "==" ? comparison : $".not ({comparison})", IntType);
                }
                if (memoryMode && (opcode is "<" or "<=" or ">" or ">=") &&
                    MemoryIsPointer(children[0]) && MemoryIsPointer(children[1]))
                    return new($".pointerCompare .{ScalarOperation(opcode, node)} " +
                        $"({MemoryPointer(children[0], scope)}) ({MemoryPointer(children[1], scope)})", IntType);
                if (memoryMode && opcode == "-" && MemoryIsPointer(children[0]) &&
                    MemoryIsPointer(children[1]))
                {
                    var type = MemoryTypeOf(children[0]);
                    var stride = MemoryTypeName(type.Element, node).Size;
                    return ScalarCast(ScalarTypeOf(node), new(
                        $".pointerDifference ({MemoryPointer(children[0], scope)}) " +
                        $"({MemoryPointer(children[1], scope)}) {stride}", ScalarTypeOf(node)));
                }
                if (opcode == "=")
                {
                    if (memoryMode)
                        return MemoryScalarAssignment(node, children[0], children[1], scope, null);
                    if (flowMode && Kind(Bare(children[0])) == "ArraySubscriptExpr")
                        return ScalarArrayAssignment(node, children[0], children[1], scope, null);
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
                    return new($".{(opcode == "&&" ? "and" : "or")} " +
                        $"({ScalarTruth(left).Text}) ({ScalarTruth(right).Text})", IntType);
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
            if (Kind(node) == "ImplicitCastExpr")
            {
                var cast = Text(node, "castKind");
                if (cast is "IntegralToFloating" or "FloatingToIntegral" or "FloatingToBoolean" or "FloatingCast")
                    break;
                if (cast is not ("LValueToRValue" or "NoOp"))
                    conversions++;
            }
            node = Kids(node).Single();
        }
        var value = ScalarExpression(node, scope);
        return value with { Text = ScalarAccount(Enumerable.Repeat("conversion", conversions), value.Text) };
    }

    private ScalarValue ScalarUnary(JsonObject node, Scope scope)
    {
        var child = Kids(node).Single();
        var op = Text(node, "opcode");
        if (memoryMode && op == "*")
            return MemoryScalarRead(node, scope);
        if (op is "++" or "--")
        {
            if (memoryMode)
                return MemoryScalarIncrement(node, child, scope);
            if (flowMode && Kind(Bare(child)) == "ArraySubscriptExpr")
                return ScalarArrayIncrement(node, child, scope);
            var target = ScalarTarget(child, scope);
            var postfix = node["isPostfix"]?.GetValue<bool>() == true;
            return new($".increment ({target.Target}) {target.Type.Width} {BoolText(target.Type.Signed)} " +
                $"{BoolText(op == "--")} {BoolText(postfix)}", target.Type);
        }
        var value = ScalarExpression(child, scope);
        if (op == "+")
            return value with
            {
                Text = ScalarAccount([value.Type.Binary64 ? "doubleAdd" :
                    value.Type.Marked ? "indexAdd" : "wordAdd"], value.Text),
            };
        if (op == "!") return new($".not ({ScalarTruth(value).Text})", IntType);
        if (value.Type.Binary64 && op == "-")
            return new($".doubleNeg ({value.Text})", DoubleType);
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
        if (memoryMode)
            return MemoryScalarAssignment(node, children[0], children[1], scope, Text(node, "opcode"));
        if (flowMode && Kind(Bare(children[0])) == "ArraySubscriptExpr")
            return ScalarArrayAssignment(node, children[0], children[1], scope, Text(node, "opcode"));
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

    private string ScalarArrayPointer(JsonObject node, Scope scope)
    {
        node = Bare(node);
        var children = Kids(node);
        if (Kind(node) != "ArraySubscriptExpr" || children.Length != 2 ||
            Reference(children[0]) != arrayId)
            Fail(node, "array access must use the configured array directly (no pointer aliases)");
        var index = ScalarOperand(children[1], scope);
        return $".advance (.address (Address.mk 0 0)) ({index.Text}) 4";
    }

    private bool NeedsDynamicArray(JsonObject node, Scope scope)
    {
        try
        {
            Address(Bare(node), scope);
            return false;
        }
        catch (FrontendException)
        {
            return true;
        }
    }

    private ScalarValue ScalarArrayIncrement(JsonObject node, JsonObject target, Scope scope)
    {
        var address = ScalarArrayPointer(target, scope);
        var decrease = Text(node, "opcode") == "--";
        var post = node["isPostfix"]?.GetValue<bool>() == true;
        return new($".memoryIncrement ({address}) 32 false false {BoolText(decrease)} {BoolText(post)}",
            WordType);
    }

    private ScalarValue ScalarArrayAssignment(JsonObject node, JsonObject target, JsonObject rhsNode,
        Scope scope, string? compound)
    {
        var address = ScalarArrayPointer(target, scope);
        var rhs = ScalarExpression(rhsNode, scope);
        if (compound is null)
            return new($".memoryWrite ({address}) 32 false false ({rhs.Text})", WordType);
        var operation = ScalarOperation(compound[..^1], node);
        var compute = node["computeResultType"] as JsonObject;
        var computeType = ScalarTypeName(Text(compute, "desugaredQualType") is { Length: > 0 } canonical
            ? canonical : Text(compute, "qualType"), node);
        if (rhs.Type.Marked)
        {
            if (operation is "bitAnd" or "bitOr" or "bitXor" or "shiftLeft" or "shiftRight")
                Fail(node, "bitwise operations on marked integers are not specified");
            rhs = ScalarOperand(rhsNode, scope);
        }
        return new($".memoryModify ({address}) .{operation} 32 false false " +
            $"{BoolText(rhs.Type.Marked)} {computeType.Width} {BoolText(computeType.Signed)} ({rhs.Text})",
            WordType);
    }

    private ScalarValue ScalarBinary(JsonObject node, string operation, ScalarValue left,
        ScalarValue right, ScalarType resultType)
    {
        var marked = left.Type.Marked || right.Type.Marked;
        var comparison = operation is "lt" or "le" or "gt" or "ge" or "eq" or "ne";
        if (left.Type.Binary64 || right.Type.Binary64)
        {
            if (!comparison && operation is not ("add" or "sub" or "mul" or "div"))
                Fail(node, "unsupported binary64 operation");
            left = ScalarCast(DoubleType, left);
            right = ScalarCast(DoubleType, right);
            return new($".doubleBinary .{operation} ({left.Text}) ({right.Text})",
                comparison ? IntType : DoubleType);
        }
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
