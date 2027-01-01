using System.Text.Json.Nodes;
using System.Text.RegularExpressions;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private sealed record MemoryType(string Kind, string Name, int Size, int Alignment,
        ScalarType Scalar = default, string Element = "", int Count = 0);
    private sealed record MemoryObject(string Address, MemoryType Type, int Site);
    private sealed record MemoryField(int Offset, MemoryType Type);
    private sealed record MemoryRecord(int Size, int Alignment, List<(int Offset, MemoryType Type)> Fields);
    private sealed record EntryParameter(string Name, string Id, string Role, string Length, MemoryObject Object);

    private readonly Dictionary<string, MemoryObject> memoryObjects = new(StringComparer.Ordinal);
    private readonly Dictionary<string, JsonObject> memoryRecords = new(StringComparer.Ordinal);
    private readonly Dictionary<string, MemoryRecord> memoryLayouts = new(StringComparer.Ordinal);
    private readonly Dictionary<string, MemoryField> memoryFields = new(StringComparer.Ordinal);
    private readonly Dictionary<string, (string Underlying, bool Marked)> memoryTypedefs = new(StringComparer.Ordinal);
    private readonly List<EntryParameter> entryParameters = [];
    private bool memoryMode;
    private int memoryAllocation;
    private string memorySizeName = "";
    private bool memorySizeShadowed;
    private bool callMode;
    private MemoryObject? entryResult;

    private static string StaticMemoryAddress(int allocation) =>
        $".address (Address.local {allocation - 1} 0)";

    private string MemoryAddress(int allocation, bool callee = false) => useRecursiveCalls
        ? $".frameAddress {BoolText(callee)} {allocation - 1} 0" : StaticMemoryAddress(allocation);

    private MemoryObject NewMemoryObject(MemoryType type)
    {
        var site = ++memoryAllocation;
        return new(MemoryAddress(site), type, site);
    }

    private MemoryObject InCalleeFrame(MemoryObject item) =>
        item with { Address = MemoryAddress(item.Site, callee: true) };

    private string EmitMemoryFlow(JsonObject ast, JsonObject body)
    {
        var returnType = Text(report, "entryReturnType");
        callMode = HasEvaluatedCall(ast);
        memorySizeName = sizeId.Length == 0 ? "" :
            Text(Walk(ast).Single(node => Text(node, "id") == sizeId), "name");
        memorySizeShadowed = Walk(body).Any(node =>
            Kind(node) == "VarDecl" && Text(node, "name") == memorySizeName);
        foreach (var node in Walk(ast))
        {
            if (Kind(node) == "RecordDecl" && Text(node, "name").Length > 0 &&
                node["completeDefinition"]?.GetValue<bool>() == true)
            {
                if (!memoryRecords.TryAdd("struct " + Text(node, "name"), node))
                    Fail(node, "shadowed struct names are not yet supported in memory lowering");
            }
            if (Kind(node) == "TypedefDecl")
            {
                var name = Text(node, "name");
                var marked = name == "refine_index" ||
                    node["type"]?["isIndexTypedef"]?.GetValue<bool>() == true;
                if (!memoryTypedefs.TryAdd(name, (Canonical(node), marked)))
                    Fail(node, "shadowed typedef names are not yet supported in memory lowering");
            }
        }
        List<string> initialize = [];
        if (report["entryBindings"] is JsonArray bindings)
        {
            foreach (var binding in bindings.OfType<JsonObject>())
            {
                var id = Text(binding, "id");
                var item = NewMemoryObject(MemoryTypeOf(Walk(ast).Single(node => Text(node, "id") == id)));
                memoryObjects.Add(id, item);
                entryParameters.Add(new(Text(binding, "name"), id, Text(binding, "role"),
                    Text(binding, "lengthParameter"), item));
                if (id == sizeId && item.Type.Scalar.Marked)
                    initialize.Add($".atom (.scalarEval ({MemoryScalarWrite(item.Address, MarkedType,
                        new(".index .size", MarkedType))}))");
            }
        }
        else
        {
            var size = NewMemoryObject(new("scalar", "refine_index", 8, 8, MarkedType));
            var array = NewMemoryObject(MemoryTypeOf(Walk(ast).Single(node => Text(node, "id") == arrayId)));
            memoryObjects.Add(sizeId, size);
            memoryObjects.Add(arrayId, array);
            initialize.Add($".atom (.scalarEval (.memoryWrite ({size.Address}) 0 true true (.index .size)))");
            initialize.Add($".atom (.pointerEval (.write ({array.Address}) (.address (Address.mk 0 0))))");
            var scalarParameters = ((JsonArray?)report["scalarParameterIds"] ?? [])
                .Select(node => node?.GetValue<string>() ?? "").ToArray();
            for (var index = 0; index < scalarParameters.Length; index++)
            {
                var id = scalarParameters[index];
                var type = MemoryTypeOf(Walk(ast).Single(node => Text(node, "id") == id));
                var item = NewMemoryObject(type);
                memoryObjects.Add(id, item);
                var value = new ScalarValue($".local {index}", type.Scalar);
                initialize.Add($".atom (.scalarEval ({MemoryScalarWrite(item.Address, type.Scalar, value)}))");
            }
        }
        if (callMode)
            RegisterFunctions(ast);
        if (returnType != "void")
            entryResult = callMode ? functionById[Text(report, "entryId")].Result :
                NewMemoryObject(MemoryTypeName(returnType, report));
        var bodyText = FlowStatement(body, new([], [Affine.Variable(sizeId)]));
        var entry = initialize.AsEnumerable().Reverse().Aggregate(bodyText,
            (tail, command) => $".seq ({command}) ({tail})");
        if (!useRecursiveCalls)
            return entry;
        BuildRecursiveFunctions(bodyText);
        return $".linked functions {memoryAllocation} ({entry})";
    }

    private string EmitExtendedEntryInterface(InputDescription input, bool typedInput)
    {
        var parameters = input.ScalarParameters.Select((name, index) => (Name: name, Lean: $"arg{index}")).ToArray();
        var order = parameters.Length == 0 ? "" :
            "-- Scalar parameters: " + string.Join(", ", parameters.Select(p => $"{p.Lean} = {p.Name}")) + "\n";
        var arguments = parameters.Length == 0 ? "" : " " + string.Join(" ", parameters.Select(p => p.Lean));
        var binders = parameters.Length == 0 ? "" : $" ({arguments.TrimStart()} : Int)";
        var initialValue = typedInput ? "heap" : "values";
        var inputBinder = typedInput ? "(heap : Memory)" : "(values : List (BitVec 32))";
        var sizeBinder = typedInput ? " n" : "";
        var sizeExpr = typedInput ? "n" : "values.length";
        var state = typedInput ? "mem := fun _ => 0, locals := fun _ => 0, heap := heap, inputIsWord := false"
            : "mem := fun i => values[i]?.getD 0, locals := fun _ => 0";
        var scalarState = parameters.Length == 0 ? "" :
            ",\n    scalars := fun " + string.Join(" ", parameters.Select((p, i) => $"| {i} => {p.Lean}")) + " | _ => 0";
        var helpers = $$"""
            {{order}}def initialState {{inputBinder}}{{binders}} : State :=
              { {{state}}{{scalarState}} }

            def executeInput (fuel{{sizeBinder}} : Nat) {{inputBinder}}{{binders}} : Option Flow.Result :=
              Flow.execute unitCost {{sizeExpr}} [] fuel program (initialState {{initialValue}}{{arguments}})

            """;
        return helpers + "\n" + EmitReturnValue();
    }

    private string EmitConfiguredEntryInterface()
    {
        var args = entryParameters.Select((parameter, index) => (Parameter: parameter, Arg: $"arg{index}")).ToArray();
        var names = args.ToDictionary(item => item.Parameter.Name, item => item.Arg, StringComparer.Ordinal);
        var binders = new List<string>();
        var checks = new List<string>();
        var heap = "heap";
        var size = "0";
        foreach (var (parameter, arg) in args)
        {
            var type = parameter.Object.Type.Scalar;
            string value;
            string binderType;
            if (parameter.Role == "pointer")
            {
                binderType = "Option Address";
                value = $".pointer {arg}";
                var element = MemoryTypeName(parameter.Object.Type.Element, report);
                var location = $"addr.allocation % 3 = 0 ∧ 0 ≤ addr.offset ∧ addr.offset % {element.Alignment} = 0";
                if (Text(report, "inputModel") == "machine")
                    location += " ∧ addr.offset < 4294967296";
                if (parameter.Length.Length > 0)
                {
                    var length = names[parameter.Length];
                    checks.Add($"(decide ({length} = 0) || {arg}.isSome)");
                    if (Text(report, "inputModel") == "machine")
                        location += $" ∧ addr.offset + {element.Size} * {length} ≤ 4294967296";
                }
                checks.Add($"({arg}.map fun addr => decide ({location})).getD true");
            }
            else if (type.Binary64)
            {
                binderType = "UInt64";
                value = $".binary64 {arg}";
            }
            else
            {
                binderType = "Int";
                if (parameter.Role == "size")
                    checks.Add($"decide (0 ≤ {arg})");
                if (type.Marked)
                {
                    if (parameter.Id == sizeId)
                    {
                        size = $"{arg}.toNat";
                        binders.Add($" ({arg} : {binderType})");
                        continue;
                    }
                    value = $".index {arg}";
                }
                else
                {
                    var magnitude = System.Numerics.BigInteger.One << (type.Signed ? type.Width - 1 : type.Width);
                    if (type.Signed && parameter.Role != "size")
                        checks.Add($"decide (-{magnitude} ≤ {arg})");
                    if (!type.Signed && parameter.Role != "size")
                        checks.Add($"decide (0 ≤ {arg})");
                    checks.Add($"decide ({arg} < {magnitude})");
                    value = $".integer {type.Width} {BoolText(type.Signed)} {arg}";
                }
            }
            binders.Add($" ({arg} : {binderType})");
            var site = (useRecursiveCalls ? memoryAllocation : 0) + parameter.Object.Site - 1;
            heap += $"\n      |>.write (Address.local {site} 0) ({value})";
        }
        var signature = string.Concat(binders);
        var arguments = string.Concat(args.Select(item => " " + item.Arg));
        var order = args.Length == 0 ? "" : "-- C entry parameters: " +
            string.Join(", ", args.Select(item => $"{item.Arg} = {item.Parameter.Name}")) + "\n";
        var fits = checks.Count == 0 ? "true" : string.Join(" && ", checks);
        return $$"""
            {{order}}def inputFits{{signature}} : Bool :=
              {{fits}}

            def initialState (heap : Memory){{signature}} : State :=
              { mem := fun _ => 0, locals := fun _ => 0, inputIsWord := false
                heap := {{heap}} }

            def executeInput (fuel : Nat) (heap : Memory){{signature}} : Option Flow.Result :=
              if inputFits{{arguments}} then
                Flow.execute unitCost {{size}} [] fuel program (initialState heap{{arguments}})
              else none

            """ + "\n" + EmitReturnValue();
    }

    private string EmitReturnValue()
    {
        if (entryResult is not { } result)
            return "";
        var type = result.Type.Scalar;
        var pointer = result.Type.Kind is "pointer" or "functionPointer";
        var isBool = type.Width == 1;
        var address = useRecursiveCalls ? $"r.state.frames.base + {result.Site - 1}" : $"{result.Site - 1}";
        var pattern = pointer ? ".pointer value" : type.Binary64 ? ".binary64 value" : type.Marked ? ".index value" :
            $".integer {type.Width} {BoolText(type.Signed)} value";
        var value = isBool ? "(value != 0)" : "value";
        var resultType = pointer ? "(Option Address)" : type.Binary64 ? "UInt64" : isBool ? "Bool" : "Int";
        return $$"""
            def returnValue (r : Flow.Result) : Option {{resultType}} :=
              if r.control = .returnFlow then
                match r.state.readMemory (Address.local ({{address}}) 0) with
                | {{pattern}} => some {{value}}
                | _ => none
              else none

            """ + "\n";
    }

    private MemoryType MemoryTypeOf(JsonObject node)
    {
        if (node["type"]?["isIndexTypedef"]?.GetValue<bool>() == true)
            return new("scalar", "refine_index", 8, 8, MarkedType);
        return MemoryTypeName(Text(node["type"] as JsonObject, "qualType"), node);
    }

    private MemoryType MemoryTypeName(string name, JsonObject node)
    {
        var unqualified = Regex.Replace(name, @"\b(?:const|restrict)\b", "");
        unqualified = string.Join(" ", unqualified.Trim().Split(' ', StringSplitOptions.RemoveEmptyEntries));
        if (callMode && (unqualified.Contains('(') || unqualified.EndsWith('*')))
        {
            var type = CallType(name, node, forLayout: true);
            if (type is { Kind: CTypeKind.Pointer, Inner.Kind: CTypeKind.Function })
                return new("functionPointer", CallTypeSpelling(type), 4, 4);
            if (type is { Kind: CTypeKind.Pointer, Inner: { } pointee } && ContainsFunctionType(pointee))
                return new("pointer", CallTypeSpelling(type), 4, 4, Element: CallTypeSpelling(pointee));
        }
        else if (Regex.IsMatch(unqualified, @"\(\s*\*\s*\)\s*\("))
            return new("functionPointer", unqualified, 4, 4);
        name = unqualified;
        var arrayPointer = Regex.Match(name, @"^(.*?)\(\s*\*\s*\)((?:\[[0-9]+\])+)$");
        if (arrayPointer.Success)
            return new("pointer", name, 4, 4,
                Element: arrayPointer.Groups[1].Value.TrimEnd() + arrayPointer.Groups[2].Value);
        var array = Regex.Match(name, @"^([^\[\]]+)\[([0-9]+)\]((?:\[[0-9]+\])*)$");
        if (array.Success)
        {
            var element = MemoryTypeName(array.Groups[1].Value + array.Groups[3].Value, node);
            if (!int.TryParse(array.Groups[2].Value, out var count) || element.Size <= 0 ||
                count > int.MaxValue / element.Size)
                Fail(node, "array layout exceeds the supported static layout size");
            return new("array", name, count * element.Size, element.Alignment,
                Element: element.Name, Count: count);
        }
        var variableArray = Regex.Match(name, @"^(.*)\[([A-Za-z_][A-Za-z_0-9]*)\]$");
        if (variableArray.Success && variableArray.Groups[2].Value == memorySizeName &&
            !memorySizeShadowed && currentFunction is null)
        {
            var element = MemoryTypeName(variableArray.Groups[1].Value, node);
            if (element.Kind == "array")
                Fail(node, "multidimensional variable-length arrays are not supported");
            return new("array", name, 0, element.Alignment, Element: element.Name, Count: -1);
        }
        if (name.EndsWith(']'))
            Fail(node, "variable-length array bounds are not available in the typed compiler JSON");
        if (name.EndsWith('*'))
            return new("pointer", name, 4, 4, Element: name[..^1].TrimEnd());
        if (memoryTypedefs.TryGetValue(name, out var alias))
        {
            if (alias.Marked)
                return new("scalar", name, 8, 8, MarkedType);
            if (alias.Underlying != name)
                return MemoryTypeName(alias.Underlying, node);
        }
        if (name.StartsWith("struct ", StringComparison.Ordinal))
        {
            var record = MemoryLayout(name, node);
            return new("struct", name, record.Size, record.Alignment);
        }
        var scalar = ScalarTypeName(name, node);
        var size = scalar.Width == 1 ? 1 : scalar.Width / 8;
        return new("scalar", name, size, size, scalar);
    }

    private MemoryRecord MemoryLayout(string name, JsonObject site)
    {
        if (memoryLayouts.TryGetValue(name, out var cached))
            return cached;
        if (!memoryRecords.TryGetValue(name, out var record))
            Fail(site, $"struct layout for '{name}' is unavailable");
        var offset = 0;
        var alignment = 1;
        var fields = new List<(int Offset, MemoryType Type)>();
        foreach (var field in Kids(record).Where(child => Kind(child) == "FieldDecl"))
        {
            if (Text(field, "name").Length == 0)
                Fail(field, "anonymous struct fields are not supported");
            var type = MemoryTypeOf(field);
            offset = checked((offset + type.Alignment - 1) / type.Alignment * type.Alignment);
            memoryFields.Add(Text(field, "id"), new(offset, type));
            fields.Add((offset, type));
            offset = checked(offset + type.Size);
            alignment = Math.Max(alignment, type.Alignment);
        }
        if (fields.Count == 0)
            Fail(record, "empty structs are not supported");
        var result = new MemoryRecord(checked((offset + alignment - 1) / alignment * alignment),
            alignment, fields);
        memoryLayouts.Add(name, result);
        return result;
    }

    private IEnumerable<int> MemoryOffsets(MemoryType type, int origin = 0)
    {
        if (type.Kind == "struct")
        {
            foreach (var (offset, field) in memoryLayouts[type.Name].Fields)
                foreach (var item in MemoryOffsets(field, checked(origin + offset)))
                    yield return item;
        }
        else if (type.Kind == "array")
        {
            var element = MemoryTypeName(type.Element, report);
            for (var i = 0; i < type.Count; i++)
                foreach (var item in MemoryOffsets(element, checked(origin + i * element.Size)))
                    yield return item;
        }
        else yield return origin;
    }

    private static string MemoryOffset(string address, int offset) => offset == 0 ? address
        : $".advance ({address}) (.const {offset}) 1";

    private string MemoryLValue(JsonObject node, Scope scope)
    {
        node = Bare(node);
        if (callMode && callResults.TryGetValue(Text(node, "id"), out var result))
            return result.Address;
        var children = Kids(node);
        switch (Kind(node))
        {
            case "DeclRefExpr":
                if (memoryObjects.TryGetValue(Reference(node), out var variable))
                    return variable.Address;
                Fail(node, "memory reference requires a declared local or input");
                break;
            case "ArraySubscriptExpr":
                var element = MemoryTypeOf(node);
                var pointerFirst = MemoryIsPointer(children[0]);
                var pointer = MemoryPointer(children[pointerFirst ? 0 : 1], scope);
                var index = ScalarOperand(children[pointerFirst ? 1 : 0], scope);
                return $".advance ({pointer}) ({index.Text}) {element.Size}";
            case "MemberExpr":
                var owner = node["isArrow"]?.GetValue<bool>() == true
                    ? MemoryPointer(children.Single(), scope) : MemoryLValue(children.Single(), scope);
                var ownerType = MemoryTypeOf(children.Single());
                if (ownerType.Kind == "pointer")
                    ownerType = MemoryTypeName(ownerType.Element, node);
                _ = MemoryLayout(ownerType.Name, node);
                if (!memoryFields.TryGetValue(Text(node, "referencedMemberDecl"), out var field))
                    Fail(node, "struct field layout is unavailable");
                return MemoryOffset(owner, field.Offset);
            case "UnaryOperator" when Text(node, "opcode") == "*":
                return MemoryPointer(children.Single(), scope);
        }
        Fail(node, "unsupported memory lvalue");
        return "";
    }

    private string MemoryPointer(JsonObject node, Scope scope)
    {
        if (callMode && callResults.TryGetValue(Text(node, "id"), out var result))
            return $".read ({result.Address})";
        var children = Kids(node);
        var kind = Kind(node);
        if (kind == "ParenExpr")
            return MemoryPointer(children.Single(), scope);
        if (kind == "ImplicitCastExpr")
        {
            return Text(node, "castKind") switch
            {
                "ArrayToPointerDecay" => MemoryLValue(children.Single(), scope),
                "FunctionToPointerDecay" => FunctionDesignator(children.Single(), scope),
                "NullToPointer" => ".null",
                "LValueToRValue" => $".read ({MemoryLValue(children.Single(), scope)})",
                "NoOp" => MemoryPointer(children.Single(), scope),
                "BitCast" when MemoryTypeOf(node).Kind == "pointer" && IsAllocationCall(children.Single()) =>
                    MemoryPointer(children.Single(), scope),
                _ => UnsupportedPointer(node),
            };
        }
        if (kind == "CStyleCastExpr")
        {
            if (Text(node, "castKind") == "NullToPointer")
                return ".null";
            if (Text(node, "castKind") == "BitCast" && MemoryTypeOf(node).Kind == "pointer" &&
                IsAllocationCall(children.Single()))
                return MemoryPointer(children.Single(), scope);
            if (MemoryTypeOf(node).Name != MemoryTypeOf(children.Single()).Name)
                Fail(node, "cross-type pointer casts are not supported");
            return MemoryPointer(children.Single(), scope);
        }
        if (kind == "ConditionalOperator")
        {
            var condition = ScalarTest(children[0], scope);
            return $".select ({condition.Text}) ({MemoryPointer(children[1], scope)}) " +
                $"({MemoryPointer(children[2], scope)})";
        }
        if (kind is "DeclRefExpr" or "ArraySubscriptExpr" or "MemberExpr" ||
            kind == "UnaryOperator" && Text(node, "opcode") == "*")
            return $".read ({MemoryLValue(node, scope)})";
        if (kind == "UnaryOperator")
        {
            var op = Text(node, "opcode");
            if (op == "&")
                return Kind(Bare(children.Single())) == "DeclRefExpr" &&
                    functionById.ContainsKey(Reference(children.Single()))
                    ? FunctionAddress(children.Single()) : MemoryLValue(children.Single(), scope);
            if (op is "++" or "--")
            {
                var type = MemoryTypeOf(node);
                var stride = MemoryTypeName(type.Element, node).Size * (op == "--" ? -1 : 1);
                return $".increment ({MemoryLValue(children.Single(), scope)}) ({stride}) " +
                    BoolText(node["isPostfix"]?.GetValue<bool>() == true);
            }
        }
        if (kind == "CompoundAssignOperator" && (Text(node, "opcode") is "+=" or "-="))
        {
            var type = MemoryTypeOf(children[0]);
            var stride = MemoryTypeName(type.Element, node).Size *
                (Text(node, "opcode") == "-=" ? -1 : 1);
            var offset = ScalarOperand(children[1], scope);
            return $".modify ({MemoryLValue(children[0], scope)}) ({offset.Text}) ({stride})";
        }
        if (kind == "BinaryOperator")
        {
            var op = Text(node, "opcode");
            if (op == ",")
            {
                var left = MemoryIsPointer(children[0])
                    ? $".afterPointer ({MemoryPointer(children[0], scope)})"
                    : $".afterScalar ({ScalarExpression(children[0], scope).Text})";
                return $"{left} ({MemoryPointer(children[1], scope)})";
            }
            if (op == "=")
            {
                if (callMode)
                    CheckMarkedPointerArgument(MemoryTypeOf(children[0]), children[1]);
                return $".write ({MemoryLValue(children[0], scope)}) ({MemoryPointer(children[1], scope)})";
            }
            if (op is "+" or "-")
            {
                var pointerFirst = MemoryTypeOf(children[0]).Kind == "pointer";
                if (!pointerFirst && op == "-")
                    Fail(node, "unsupported pointer subtraction");
                var pointerNode = children[pointerFirst ? 0 : 1];
                var offsetNode = children[pointerFirst ? 1 : 0];
                var type = MemoryTypeOf(pointerNode);
                var stride = MemoryTypeName(type.Element, pointerNode).Size * (op == "-" ? -1 : 1);
                var value = ScalarOperand(offsetNode, scope);
                return $".advance ({MemoryPointer(pointerNode, scope)}) ({value.Text}) ({stride})";
            }
        }
        return UnsupportedPointer(node);
    }

    private string UnsupportedPointer(JsonObject node)
    {
        Fail(node, $"unsupported pointer expression '{Kind(node)}' ({Text(node, "castKind")})");
        return "";
    }

    private bool MemoryIsPointer(JsonObject node) =>
        MemoryTypeOf(node).Kind is "pointer" or "functionPointer";

    private ScalarValue MemoryScalarRead(JsonObject node, Scope scope)
    {
        var type = MemoryTypeOf(node);
        if (type.Kind != "scalar")
            Fail(node, "a scalar expression cannot read an aggregate");
        return new($".memoryRead ({MemoryLValue(node, scope)})", type.Scalar);
    }

    private ScalarValue MemoryScalarIncrement(JsonObject node, JsonObject target, Scope scope)
    {
        var type = MemoryTypeOf(target);
        if (type.Kind != "scalar")
            Fail(target, "increment requires a scalar memory location");
        var scalar = type.Scalar;
        var decrease = Text(node, "opcode") == "--";
        var post = node["isPostfix"]?.GetValue<bool>() == true;
        var address = MemoryLValue(target, scope);
        if (scalar.Binary64)
            return new($".doubleMemoryModify ({address}) .{(decrease ? "sub" : "add")} .binary64 " +
                $"{BoolText(post)} ({DoubleConstant(1.0)})", scalar);
        return new($".memoryIncrement ({address}) {scalar.Width} " +
            $"{BoolText(scalar.Signed)} {BoolText(scalar.Marked)} {BoolText(decrease)} {BoolText(post)}", scalar);
    }

    private ScalarValue MemoryScalarAssignment(JsonObject node, JsonObject target, JsonObject rhsNode,
        Scope scope, string? compound)
    {
        var type = MemoryTypeOf(target);
        if (type.Kind != "scalar")
            Fail(target, "assignment requires a scalar memory location");
        var scalar = type.Scalar;
        var address = MemoryLValue(target, scope);
        var rhs = scalar.Marked ? ScalarOperand(rhsNode, scope) : ScalarExpression(rhsNode, scope);
        if (compound is null)
            return new(MemoryScalarWrite(address, scalar, rhs), scalar);
        var operation = ScalarOperation(compound[..^1], node);
        var marked = scalar.Marked || rhs.Type.Marked;
        if (marked && operation is "bitAnd" or "bitOr" or "bitXor" or "shiftLeft" or "shiftRight")
            Fail(node, "bitwise operations on marked integers are not specified");
        if (marked)
            rhs = ScalarOperand(rhsNode, scope);
        var compute = node["computeResultType"] as JsonObject;
        var computeType = ScalarTypeName(Text(compute, "desugaredQualType") is { Length: > 0 } canonical
            ? canonical : Text(compute, "qualType"), node);
        if (computeType.Binary64)
        {
            var format = scalar.Binary64 ? ".binary64" :
                $"(.integer {scalar.Width} {BoolText(scalar.Signed)} {BoolText(scalar.Marked)})";
            return new($".doubleMemoryModify ({address}) .{operation} {format} false " +
                $"({ScalarCast(DoubleType, rhs).Text})", scalar);
        }
        return new($".memoryModify ({address}) .{operation} {scalar.Width} {BoolText(scalar.Signed)} " +
            $"{BoolText(scalar.Marked)} {BoolText(marked)} {computeType.Width} " +
            $"{BoolText(computeType.Signed)} ({rhs.Text})", scalar);
    }

    private static string MemoryScalarWrite(string address, ScalarType type, ScalarValue value)
    {
        if (type.Binary64)
            return $".doubleMemoryWrite ({address}) ({ScalarCast(type, value).Text})";
        if (value.Type.Binary64)
            value = ScalarCast(type, value);
        return $".memoryWrite ({address}) {type.Width} {BoolText(type.Signed)} " +
            $"{BoolText(type.Marked)} ({value.Text})";
    }

    private string MemoryDeclare(JsonObject node, Scope scope)
    {
        var type = MemoryTypeOf(node);
        var item = NewMemoryObject(type);
        memoryObjects.Add(Text(node, "id"), item);
        var initial = Kids(node);
        if (initial.Length == 0)
            return type.Count < 0
                ? $".seq (.scalarEval (.memoryRead ({memoryObjects[sizeId].Address}))) " +
                    "(.account [.localWrite] .skip)"
                : ".account [.localWrite] .skip";
        return MemoryInitialize(node, type, item.Address, initial.Single(), scope);
    }

    private string MemoryInitialize(JsonObject site, MemoryType type, string address,
        JsonObject initial, Scope scope)
    {
        if (type.Kind is "array" or "struct")
        {
            if (Kind(initial) != "InitListExpr")
                return type.Kind == "struct"
                    ? MemoryCopy(type, address, MemoryLValue(initial, scope))
                    : throw new FrontendException($"{source}: array initializer must be a list");
            var items = Kids(initial);
            var fields = type.Kind == "struct" ? memoryLayouts[type.Name].Fields :
                Enumerable.Range(0, type.Count).Select(i =>
                {
                    var element = MemoryTypeName(type.Element, site);
                    return (checked(i * element.Size), element);
                }).ToList();
            return Sequence(fields.Select((field, i) => i < items.Length
                ? MemoryInitialize(site, field.Item2, MemoryOffset(address, field.Item1), items[i], scope)
                : MemoryZero(field.Item2, MemoryOffset(address, field.Item1), scope)));
        }
        if (Kind(initial) == "ImplicitValueInitExpr")
            return MemoryZero(type, address, scope);
        if (type.Kind is "pointer" or "functionPointer")
        {
            if (callMode)
                CheckMarkedPointerArgument(type, initial);
            return $".pointerEval (.write ({address}) ({MemoryPointer(initial, scope)}))";
        }
        var value = type.Scalar.Marked ? ScalarOperand(initial, scope) : ScalarExpression(initial, scope);
        return $".scalarEval ({MemoryScalarWrite(address, type.Scalar, value)})";
    }

    private string MemoryZero(MemoryType type, string address, Scope scope)
    {
        if (type.Kind is "pointer" or "functionPointer")
            return $".pointerEval (.write ({address}) .null)";
        if (type.Kind == "scalar")
            return $".scalarEval ({MemoryScalarWrite(address, type.Scalar, type.Scalar.Binary64
                ? new(DoubleConstant(0.0), DoubleType) : new(".const 0", type.Scalar))})";
        var commands = MemoryOffsets(type).Select(offset =>
            MemoryZeroAt(type, address, offset, scope));
        return Sequence(commands);
    }

    private string MemoryZeroAt(MemoryType type, string address, int offset, Scope scope)
    {
        if (type.Kind == "struct")
        {
            var field = memoryLayouts[type.Name].Fields.Last(f => f.Offset <= offset);
            return MemoryZeroAt(field.Type, MemoryOffset(address, field.Offset), offset - field.Offset, scope);
        }
        if (type.Kind == "array")
        {
            var element = MemoryTypeName(type.Element, report);
            var index = offset / element.Size;
            return MemoryZeroAt(element, MemoryOffset(address, index * element.Size),
                offset % element.Size, scope);
        }
        return MemoryZero(type, address, scope);
    }

    private string MemoryCopy(MemoryType type, string destination, string source) =>
        $".memoryCopy ({destination}) ({source}) [{string.Join(", ", MemoryOffsets(type))}]";

    private string MemoryStatement(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        if (Kind(node) is "NullStmt" or "TypedefDecl")
            return ".skip";
        if (Canonical(node) == "void")
        {
            if (Kind(node) == "CallExpr" || completedVoidExpressions.Contains(Text(node, "id")))
                return ".skip";
            if (Kind(node) is "CStyleCastExpr" or "ParenExpr")
                return MemoryStatement(children.Single(), scope);
            if (Kind(node) == "BinaryOperator" && Text(node, "opcode") == ",")
                return Sequence(children.Select(child => MemoryStatement(child, scope)));
        }
        if (Kind(node) == "VarDecl")
            return MemoryDeclare(node, scope);
        if (Kind(node) == "BinaryOperator" && Text(node, "opcode") == "=" &&
            MemoryTypeOf(node).Kind == "struct")
            return MemoryCopy(MemoryTypeOf(node), MemoryLValue(children[0], scope),
                MemoryLValue(children[1], scope));
        if (MemoryIsPointer(node))
            return $".pointerEval ({MemoryPointer(node, scope)})";
        return $".scalarEval ({ScalarExpression(node, scope).Text})";
    }
}
