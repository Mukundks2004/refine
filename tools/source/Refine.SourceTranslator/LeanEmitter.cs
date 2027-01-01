using System.Diagnostics.CodeAnalysis;
using System.Globalization;
using System.Numerics;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter(JsonObject report, bool useRecursiveCalls = false)
{
    private sealed record Scope(List<string> Binders, List<Affine> Facts);
    private sealed record Value(string Text, List<string> Events);
    private sealed record IndexValue(Affine Form, List<string> Events);
    private readonly Dictionary<string, int> slots = new(StringComparer.Ordinal);
    private readonly Dictionary<string, int> indexSlots = new(StringComparer.Ordinal);
    private readonly string sizeId = Text(report, "sizeParameterId");
    private readonly string arrayId = Text(report, "arrayParameterId");
    private readonly string source = Text(report, "source");
    private bool flowMode;
    private bool sizeMutated;

    public string Emit(InputDescription input, string? targetNamespace = null)
    {
        try
        {
            return EmitCore(input, targetNamespace);
        }
        catch (RequiresRecursiveCallsException) when (!useRecursiveCalls)
        {
            return new LeanEmitter(report, true).EmitCore(input, targetNamespace);
        }
    }

    private string EmitCore(InputDescription input, string? targetNamespace)
    {
        var ast = report["ast"] as JsonObject
            ?? throw new FrontendException("missing typed source tree");
        var entry = Walk(ast).Single(n => Text(n, "id") == Text(report, "entryId"));
        var body = Kids(entry).Single(n => Kind(n) == "CompoundStmt");
        var hasExtendedEntry = input.ScalarParameters.Length > 0 ||
            Text(report, "entryReturnType") != "void";
        var typedInput = input.UsesEntryContract || input.Arrays.Single().Value.ElementType != "u32";
        string command;
        if (hasExtendedEntry || typedInput)
        {
            scalarMode = true;
            flowMode = true;
            memoryMode = true;
            command = EmitMemoryFlow(ast, body);
        }
        else try
            {
                command = Statement(body, new([], [Affine.Variable(sizeId)]));
            }
            catch (FrontendException)
            {
                slots.Clear();
                indexSlots.Clear();
                scalarMode = true;
                try
                {
                    command = Statement(body, new([], [Affine.Variable(sizeId)]));
                }
                catch (FrontendException)
                {
                    slots.Clear();
                    indexSlots.Clear();
                    scalarVariables.Clear();
                    scalarSlotCount = 0;
                    flowMode = true;
                    sizeMutated = Walk(body).Any(IsSizeMutation);
                    indexSlots.Add(sizeId, 0);
                    scalarVariables.Add(sizeId, new(".index 0", ".index (.local 0)", MarkedType));
                    try
                    {
                        command = $".seq (.atom (.setIndex 0 .size)) ({FlowStatement(body, new([], [Affine.Variable(sizeId)]))})";
                    }
                    catch (FrontendException)
                    {
                        slots.Clear();
                        indexSlots.Clear();
                        scalarVariables.Clear();
                        scalarSlotCount = 0;
                        switchLabels = null;
                        nextLabel = 0;
                        memoryMode = true;
                        command = EmitMemoryFlow(ast, body);
                    }
                }
            }
        if (targetNamespace is not null)
            command = LeanLayout.Format(command);
        var ns = targetNamespace ?? $"Refine.Generated.F_{input.Entry}";
        var mode = targetNamespace is null ? "--emit-lean" : "generate";
        var interfaceDefinitions = input.UsesEntryContract ? EmitConfiguredEntryInterface() :
            targetNamespace is null ? "" : hasExtendedEntry
            ? EmitExtendedEntryInterface(input, typedInput) : typedInput ? """
            def initialState (heap : Memory) : State :=
              { mem := fun _ => 0, locals := fun _ => 0, heap := heap, inputIsWord := false }

            def executeInput (fuel n : Nat) (heap : Memory) : Option Flow.Result :=
              Flow.execute unitCost n [] fuel program (initialState heap)

            """ + "\n" : flowMode ? """
            def initialState (values : List (BitVec 32)) : State :=
              { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }

            def executeInput (fuel : Nat) (values : List (BitVec 32)) : Option Flow.Result :=
              Flow.execute unitCost values.length [] fuel program (initialState values)

            """ + "\n" : """
            def initialState (values : List (BitVec 32)) : State :=
              { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }

            def executeInput (values : List (BitVec 32)) : Prod State Nat :=
              run unitCost values.length [] program (initialState values)

            """ + "\n";
        var sourceText = File.ReadAllText(source).Replace("\r\n", "\n", StringComparison.Ordinal);
        var digest = Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(sourceText))).ToLowerInvariant();
        var growthDefinition = input.Complexity.Growth.Exponent is { } exponent
            ? $"def growth (n : Nat) : Nat := n ^ {exponent}\n\n" : "";
        return $"""
            -- Generated by Refine.SourceTranslator {mode}. Do not edit.
            -- Normalized-source SHA-256: {digest}
            -- {(flowMode ? "General-flow fuel limits evaluation, not input size or modeled cost." : "Bounds are checked affine ranges; account nodes conservatively charge erased source work.")}
            import Refine

            namespace {ns}
            open Refine.HighLevel

            {(functionDefinitions.Count == 0 ? "" : string.Join("\n", functionDefinitions) + "\n")}def program : {(flowMode ? "Flow" : "Cmd")} :=
              {command}

            {growthDefinition}{interfaceDefinitions}end {ns}
            """ + "\n";
    }

    private bool IsSizeMutation(JsonObject node)
    {
        var children = Kids(node);
        return children.Length > 0 && Reference(children[0]) == sizeId &&
            (Kind(node) == "CompoundAssignOperator" ||
             Kind(node) == "BinaryOperator" && Text(node, "opcode") == "=" ||
             Kind(node) == "UnaryOperator" && Text(node, "opcode") is "++" or "--");
    }

    private string Statement(JsonObject node, Scope scope)
    {
        if (scalarMode)
            return ScalarStatement(node, scope);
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
                if (node["type"]?["isIndexTypedef"]?.GetValue<bool>() == true)
                {
                    var indexSlot = indexSlots.Count;
                    indexSlots.Add(Text(node, "id"), indexSlot);
                    if (children.Length == 0)
                        return Account(["localWrite"], ".skip");
                    var indexInitial = Signed(children.Single(), scope);
                    return Account(indexInitial.Events, $".setIndex {indexSlot} ({indexInitial.Text})");
                }
                if (Canonical(node) != "unsigned int")
                    Fail(node, "only u32 locals and canonical refine_index loop counters can be lowered");
                var slot = slots.Count;
                slots.Add(Text(node, "id"), slot);
                if (children.Length == 0)
                    return Account(["localWrite"], ".skip");
                var initial = Word(children.Single(), scope);
                return Account(initial.Events, $".set {slot} ({initial.Text})");
            case "ForStmt":
                return Loop(node, scope);
            case "IfStmt":
                if (children.Length is not (2 or 3))
                    Fail(node, "unsupported conditional shape");
                var yes = Statement(children[1], scope);
                var no = children.Length == 3 ? Statement(children[2], scope) : ".skip";
                var condition = Bare(children[0]);
                if (Marked(condition, scope) || Kind(condition) != "BinaryOperator" ||
                    Text(condition, "opcode") is not ("<" or ">" or "<=" or ">="))
                {
                    var test = Condition(condition, scope);
                    return Account(test.Events, $".ite ({test.Text}) ({yes}) ({no})");
                }
                var operands = Kids(condition);
                var left = Word(operands[0], scope);
                var right = Word(operands[1], scope);
                var op = Text(condition, "opcode");
                if (op is ">" or "<=") (left, right) = (right, left);
                if (op is "<=" or ">=") (yes, no) = (no, yes);
                return Account([.. left.Events, .. right.Events],
                    $".ite (.lt ({left.Text}) ({right.Text})) ({yes}) ({no})");
            case "BinaryOperator" when Text(node, "opcode") == "=":
            case "CompoundAssignOperator" when Text(node, "opcode") == "+=":
                var args = Kids(node);
                var targetId = Reference(args[0]);
                if (indexSlots.TryGetValue(targetId, out var indexTarget))
                {
                    var indexRhs = Signed(args[1], scope);
                    var expression = Kind(node) == "CompoundAssignOperator"
                        ? $".add (.local {indexTarget}) ({indexRhs.Text})" : indexRhs.Text;
                    return Account(indexRhs.Events, $".setIndex {indexTarget} ({expression})");
                }
                var rhs = Word(args[1], scope);
                if (Kind(node) == "CompoundAssignOperator")
                {
                    if (Text(node["computeResultType"] as JsonObject, "qualType") != "unsigned int")
                        Fail(node, "compound assignment must compute in u32");
                    var old = Word(args[0], scope);
                    rhs = new($".add ({old.Text}) ({rhs.Text})", [.. old.Events, .. rhs.Events]);
                }
                return Write(args[0], rhs, scope);
            case "UnaryOperator" when Text(node, "opcode") == "++":
                var target = Kids(node).Single();
                if (indexSlots.TryGetValue(Reference(target), out var incremented))
                    return $".setIndex {incremented} (.add (.local {incremented}) (.const 1))";
                var value = Word(target, scope);
                return Write(target, new($".add ({value.Text}) (.const 1)", value.Events), scope);
            default:
                Fail(node, $"cannot lower statement '{Kind(node)}' with operator '{Text(node, "opcode")}'");
                return "";
        }
    }

    private string Loop(JsonObject node, Scope scope)
    {
        var parts = Kids(node);
        if (parts.Length != 5 || Kind(parts[0]) != "DeclStmt" || Kind(parts[1]) != "" ||
            Kids(parts[0]).Length != 1 || Kind(Kids(parts[0])[0]) != "VarDecl")
            Fail(node, "range loop requires one newly declared marked counter");
        var counter = Kids(parts[0])[0];
        var id = Text(counter, "id");
        if (counter["type"]?["isIndexTypedef"]?.GetValue<bool>() != true ||
            Kids(counter).Length != 1)
            Fail(counter, "range counter must be initialized refine_index");
        var lo = Index(Kids(counter)[0], scope);
        if (lo.Form.Terms.Count != 0 || lo.Form.Constant < 0)
            Fail(counter, "initial range lower bound must be a nonnegative constant");
        var condition = Bare(parts[2]);
        var testParts = Kids(condition);
        if (Kind(condition) != "BinaryOperator" || Text(condition, "opcode") != "<" ||
            testParts.Length != 2 || Reference(testParts[0]) != id)
            Fail(parts[2], "range test must be counter < pure affine bound");
        var hi = Index(testParts[1], scope);
        var increment = Bare(parts[3]);
        if (Kind(increment) != "UnaryOperator" || Text(increment, "opcode") != "++" ||
            Kids(increment).Length != 1 || Reference(Kids(increment)[0]) != id)
            Fail(parts[3], "range increment must be ++counter or counter++");
        var inner = new Scope([id, .. scope.Binders],
            [.. scope.Facts, Affine.Variable(id).Add(lo.Form.Scale(-1)),
             hi.Form.Add(Affine.Variable(id).Scale(-1)).Add(Affine.Literal(-1))]);
        var body = Statement(parts[4], inner);
        List<string> testEvents = ["indexRead", .. hi.Events, "indexLt"];
        var loop = $".forRange ({lo.Form.ToIndex(sizeId, scope.Binders)}) " +
            $"({hi.Form.ToIndex(sizeId, scope.Binders)}) " +
            $"({Account([.. testEvents, "indexRead", "indexConst", "indexAdd", "localWrite"], body)})";
        return Account([.. lo.Events, "localWrite", .. testEvents], loop);
    }

    private string Write(JsonObject target, Value rhs, Scope scope)
    {
        target = Bare(target);
        if (Kind(target) == "DeclRefExpr")
        {
            var id = Reference(target);
            if (id == sizeId || scope.Binders.Contains(id))
                Fail(target, "cannot modify the size parameter or an active range counter");
            if (!slots.TryGetValue(id, out var slot))
                Fail(target, "assignment target is not a supported u32 local");
            return Account(rhs.Events, $".set {slot} ({rhs.Text})");
        }
        var address = Address(target, scope);
        return Account([.. address.Events, .. rhs.Events],
            $".store ({address.Text}) ({rhs.Text})");
    }

    private Value Word(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        switch (Kind(node))
        {
            case "ParenExpr":
                return Word(children.Single(), scope);
            case "ImplicitCastExpr" when Text(node, "castKind") is "LValueToRValue" or "NoOp":
                return Word(children.Single(), scope);
            case "ImplicitCastExpr":
            case "CStyleCastExpr":
                var child = Bare(children.Single());
                if (Canonical(node) != "unsigned int" ||
                    (Canonical(child) != "unsigned int" && Kind(child) != "IntegerLiteral"))
                    Fail(node, "only value-preserving u32 casts are supported in word expressions");
                var castValue = Word(children.Single(), scope);
                return castValue with { Events = [.. castValue.Events, "conversion"] };
            case "IntegerLiteral":
                var constant = Integer(node);
                if (constant < 0 || constant > uint.MaxValue)
                    Fail(node, "word literal must fit u32");
                return new($".const {constant}", []);
            case "DeclRefExpr":
                if (!slots.TryGetValue(Reference(node), out var slot))
                    Fail(node, "word expression requires a declared u32 local, not an index or pointer");
                return new($".local {slot}", []);
            case "ArraySubscriptExpr":
                var address = Address(node, scope);
                return new($".load ({address.Text})", address.Events);
            case "BinaryOperator" when Text(node, "opcode") == "+" && Canonical(node) == "unsigned int":
                var left = Word(children[0], scope);
                var right = Word(children[1], scope);
                return new($".add ({left.Text}) ({right.Text})", [.. left.Events, .. right.Events]);
            case "BinaryOperator" when Canonical(node) == "unsigned int":
                var operation = Text(node, "opcode") switch
                {
                    "-" => "sub",
                    "*" => "mul",
                    "/" => "div",
                    "%" => "rem",
                    "&" => "bitAnd",
                    "|" => "bitOr",
                    "^" => "bitXor",
                    "<<" => "shiftLeft",
                    ">>" => "shiftRight",
                    _ => "",
                };
                if (operation.Length == 0)
                    Fail(node, "unsupported u32 binary operation");
                var a = Word(children[0], scope);
                var b = Word(children[1], scope);
                return new($".binary .{operation} ({a.Text}) ({b.Text})", [.. a.Events, .. b.Events]);
            case "UnaryOperator" when Text(node, "opcode") == "~" && Canonical(node) == "unsigned int":
                var operand = Word(children.Single(), scope);
                return new($".bitNot ({operand.Text})", operand.Events);
            case "UnaryOperator" when Text(node, "opcode") == "-" && Canonical(node) == "unsigned int":
                var negative = Word(children.Single(), scope);
                return new($".binary .sub (.const 0) ({negative.Text})", negative.Events);
            default:
                Fail(node, "unsupported or effectful u32 expression");
                return new("", []);
        }
    }

    private Value Condition(JsonObject node, Scope scope)
    {
        node = Bare(node);
        var children = Kids(node);
        if (Kind(node) == "UnaryOperator" && Text(node, "opcode") == "!")
        {
            var inner = Condition(children.Single(), scope);
            return new($".not ({inner.Text})", inner.Events);
        }
        if (Kind(node) == "BinaryOperator")
        {
            var op = Text(node, "opcode");
            if (op is "&&" or "||")
            {
                var left = Condition(children[0], scope);
                var right = Condition(children[1], scope);
                return new($".{(op == "&&" ? "and" : "or")} ({left.Text}) ({right.Text})",
                    [.. left.Events, .. right.Events]);
            }
            if (op is "<" or ">" or "<=" or ">=" or "==" or "!=")
            {
                if (Marked(node, scope))
                {
                    var signedLeft = Signed(children[0], scope);
                    var signedRight = Signed(children[1], scope);
                    if (op is ">" or "<=") (signedLeft, signedRight) = (signedRight, signedLeft);
                    var signedTest = $".{(op is "==" or "!=" ? "indexEq" : "indexLt")} " +
                        $"({signedLeft.Text}) ({signedRight.Text})";
                    if (op is "<=" or ">=" or "!=") signedTest = $".not ({signedTest})";
                    return new(signedTest, [.. signedLeft.Events, .. signedRight.Events]);
                }
                var left = Word(children[0], scope);
                var right = Word(children[1], scope);
                if (op is ">" or "<=") (left, right) = (right, left);
                var test = $".{(op is "==" or "!=" ? "eq" : "lt")} ({left.Text}) ({right.Text})";
                if (op is "<=" or ">=" or "!=") test = $".not ({test})";
                return new(test, [.. left.Events, .. right.Events]);
            }
        }
        if (Marked(node, scope))
        {
            var signedValue = Signed(node, scope);
            return new($".not (.indexEq ({signedValue.Text}) (.const 0))", signedValue.Events);
        }
        var value = Word(node, scope);
        return new($".nonzero ({value.Text})", value.Events);
    }

    private bool Marked(JsonObject node, Scope scope)
    {
        if (Kind(node) == "ArraySubscriptExpr")
            return false;
        var id = Kind(node) == "DeclRefExpr" ? Reference(node) : "";
        return id == sizeId || scope.Binders.Contains(id) || indexSlots.ContainsKey(id) ||
            Kind(node) == "CStyleCastExpr" && node["type"]?["isIndexTypedef"]?.GetValue<bool>() == true ||
            Kids(node).Any(child => Marked(child, scope));
    }

    private Value Signed(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        switch (Kind(node))
        {
            case "ParenExpr":
                return Signed(children.Single(), scope);
            case "ImplicitCastExpr":
                var implicitValue = Signed(children.Single(), scope);
                return Text(node, "castKind") is "LValueToRValue" or "NoOp" ? implicitValue
                    : implicitValue with { Events = [.. implicitValue.Events, "conversion"] };
            case "CStyleCastExpr":
                if (node["type"]?["isIndexTypedef"]?.GetValue<bool>() != true)
                    Fail(node, "explicit conversion of a marked expression to an ordinary type is not yet supported");
                var converted = Signed(children.Single(), scope);
                return converted with { Events = [.. converted.Events, "conversion"] };
            case "IntegerLiteral":
                return new($".const {Integer(node)}", []);
            case "DeclRefExpr":
                var id = Reference(node);
                if (id == sizeId) return new(".size", []);
                var bound = scope.Binders.IndexOf(id);
                if (bound >= 0) return new($".bound {bound}", []);
                if (indexSlots.TryGetValue(id, out var slot)) return new($".local {slot}", []);
                break;
            case "UnaryOperator" when Text(node, "opcode") == "-" &&
                (Marked(node, scope) || Canonical(node) == "int" && Kind(children.Single()) == "IntegerLiteral"):
                var operand = Signed(children.Single(), scope);
                return new($".neg ({operand.Text})", operand.Events);
            case "BinaryOperator" when Marked(node, scope):
                var operation = Text(node, "opcode") switch
                {
                    "+" => "add",
                    "-" => "sub",
                    "*" => "mul",
                    "/" => "div",
                    "%" => "rem",
                    _ => "",
                };
                if (operation.Length == 0)
                    Fail(node, "unsupported marked-integer operation");
                var left = Signed(children[0], scope);
                var right = Signed(children[1], scope);
                return new($".{operation} ({left.Text}) ({right.Text})", [.. left.Events, .. right.Events]);
        }
        if (!Marked(node, scope) && Canonical(node) == "unsigned int")
        {
            var word = Word(node, scope);
            return new($".word ({word.Text})", word.Events);
        }
        Fail(node, "unsupported marked-integer expression or mixed conversion");
        return new("", []);
    }

    private Value Address(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        if (Kind(node) != "ArraySubscriptExpr" || children.Length != 2 ||
            Reference(children[0]) != arrayId)
            Fail(node, "array access must use the configured array directly (no pointer aliases)");
        var index = Index(children[1], scope);
        if (!Affine.ImpliedNonnegative(index.Form, scope.Facts))
            Fail(children[1], "cannot establish nonnegative array index from the active range bounds");
        return new(index.Form.ToIndex(sizeId, scope.Binders), index.Events);
    }

    private IndexValue Index(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        switch (Kind(node))
        {
            case "ParenExpr":
                return Index(children.Single(), scope);
            case "ImplicitCastExpr" when Text(node, "castKind") is "LValueToRValue" or "NoOp":
                return Index(children.Single(), scope);
            case "ImplicitCastExpr":
            case "CStyleCastExpr":
                if (Canonical(node) != "long long" || Kind(node) == "CStyleCastExpr" &&
                    node["type"]?["isIndexTypedef"]?.GetValue<bool>() != true)
                    Fail(node, "index conversions must preserve signed marked-integer values");
                var converted = Index(children.Single(), scope);
                return converted with { Events = [.. converted.Events, "conversion"] };
            case "IntegerLiteral":
            case "CharacterLiteral":
                var literal = Integer(node);
                if (Kind(node) == "CharacterLiteral" && literal > int.MaxValue)
                    literal -= BigInteger.One << 32;
                if (literal < 0 || literal > long.MaxValue)
                    Fail(node, "index literal must fit nonnegative signed long long");
                return new(Affine.Literal(literal), ["indexConst"]);
            case "DeclRefExpr":
                var id = Reference(node);
                if (flowMode && sizeMutated && id == sizeId)
                    Fail(node, "array indices cannot use a mutable size parameter");
                if (id != sizeId && !scope.Binders.Contains(id))
                    Fail(node, "range/index expressions may only read size and active counters");
                return new(Affine.Variable(id), ["indexRead"]);
            case "BinaryOperator" when Text(node, "opcode") is "+" or "-":
                var left = Index(children[0], scope);
                var right = Index(children[1], scope);
                var subtract = Text(node, "opcode") == "-";
                var form = left.Form.Add(right.Form.Scale(subtract ? -1 : 1));
                if (Canonical(node) != "long long" &&
                    (Canonical(node) != "int" || form.Terms.Count != 0 ||
                     form.Constant < int.MinValue || form.Constant > int.MaxValue))
                    Fail(node, "affine index arithmetic must use signed marked integers");
                return new(form, [.. left.Events, .. right.Events, subtract ? "indexSub" : "indexAdd"]);
            default:
                Fail(node, "range/index expression must be pure affine addition/subtraction");
                return new(Affine.Literal(0), []);
        }
    }

    private static BigInteger Integer(JsonObject node)
    {
        if (node["value"] is JsonValue value && value.TryGetValue<long>(out var number))
            return number;
        return BigInteger.Parse(Text(node, "value"), CultureInfo.InvariantCulture);
    }
    private static string Account(IEnumerable<string> events, string body)
    {
        var list = events.ToArray();
        return list.Length == 0 ? body : $".account [{string.Join(", ", list.Select(e => "." + e))}] ({body})";
    }
    private static string Sequence(IEnumerable<string> commands)
    {
        var list = commands.Where(c => c != ".skip").ToArray();
        return list.Length == 0 ? ".skip"
            : list.Reverse().Skip(1).Aggregate(list[^1], (rest, next) => $".seq ({next}) ({rest})");
    }
    private static JsonObject Bare(JsonObject node)
    {
        while (Kind(node) == "ParenExpr" || Kind(node) == "ImplicitCastExpr" &&
            Text(node, "castKind") is "LValueToRValue" or "NoOp" or "ArrayToPointerDecay")
            node = Kids(node).Single();
        return node;
    }
    private static string Reference(JsonObject node) => Kind(Bare(node)) == "DeclRefExpr"
        ? Text(Bare(node)["referencedDecl"] as JsonObject, "id") : "";
    private static string Canonical(JsonObject node) =>
        Text(node["type"] as JsonObject, "desugaredQualType") is { Length: > 0 } canonical
            ? canonical : Text(node["type"] as JsonObject, "qualType");
    private static JsonObject[] Kids(JsonObject node) =>
        (node["inner"] as JsonArray)?.OfType<JsonObject>().ToArray() ?? [];
    private static string Kind(JsonObject node) => Text(node, "kind");
    private static string Text(JsonObject? node, string key) => node?[key]?.GetValue<string>() ?? "";
    private static IEnumerable<JsonObject> Walk(JsonObject node) =>
        new[] { node }.Concat(Kids(node).SelectMany(Walk));
    [DoesNotReturn]
    private void Fail(JsonObject node, string message) =>
        throw new FrontendException($"{source}:{node["span"]?["line"]}:{node["span"]?["column"]}: {message}");
}
