using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private sealed class RequiresRecursiveCallsException : Exception;
    private sealed record FunctionInfo(JsonObject Declaration, JsonObject Body,
        MemoryObject[] ParameterObjects, MemoryObject? Result,
        string Address, CType Signature);

    private readonly Dictionary<string, FunctionInfo> functionById = new(StringComparer.Ordinal);
    private readonly Dictionary<string, MemoryObject> callResults = new(StringComparer.Ordinal);
    private readonly HashSet<string> completedVoidExpressions = new(StringComparer.Ordinal);
    private readonly Dictionary<string, string> functionBodies = new(StringComparer.Ordinal);
    private readonly HashSet<string> compilingFunctions = new(StringComparer.Ordinal);
    private readonly List<string> functionDefinitions = [];
    private readonly List<FunctionInfo> recursiveFunctions = [];
    private readonly Dictionary<string, int> recursiveFunctionIds = new(StringComparer.Ordinal);
    private readonly HashSet<FunctionInfo> addressTakenFunctions = [];
    private readonly Dictionary<string, string> runtimeFunctions = new(StringComparer.Ordinal);
    private bool inputMayContainFunctionPointers;
    private FunctionInfo? currentFunction;

    private void RegisterFunctions(JsonObject ast)
    {
        var declarations = Kids(ast).Where(node => Kind(node) == "FunctionDecl").ToArray();
        var byId = Walk(ast).Where(node => Kind(node) == "FunctionDecl")
            .ToDictionary(node => Text(node, "id"), StringComparer.Ordinal);
        string Root(JsonObject node)
        {
            var previous = Text(node, "previousDecl");
            while (previous.Length > 0 && byId.TryGetValue(previous, out var prior))
            {
                node = prior;
                previous = Text(node, "previousDecl");
            }
            return Text(node, "id");
        }

        var definitions = new Dictionary<string, FunctionInfo>(StringComparer.Ordinal);
        foreach (var (id, declaration) in byId)
        {
            var runtime = Text(byId[Root(declaration)], "runtimeFunction");
            if (runtime.Length == 0)
                continue;
            if (Kids(declaration).Any(node => Kind(node) == "CompoundStmt"))
                Fail(declaration, $"the project allocation function '{runtime}' cannot be redefined");
            runtimeFunctions.Add(id, runtime);
        }
        foreach (var declaration in declarations)
        {
            var body = Kids(declaration).SingleOrDefault(node => Kind(node) == "CompoundStmt");
            if (body is null)
                continue;
            var parameters = Kids(declaration).Where(node => Kind(node) == "ParmVarDecl").ToArray();
            var objects = new List<MemoryObject>();
            foreach (var parameter in parameters)
            {
                var id = Text(parameter, "id");
                if (!memoryObjects.TryGetValue(id, out var item))
                {
                    item = NewMemoryObject(MemoryTypeOf(parameter));
                    memoryObjects.Add(id, item);
                }
                objects.Add(item);
            }
            var signature = CallType(Text(declaration["type"] as JsonObject, "qualType"), declaration);
            if (signature.Kind != CTypeKind.Function || signature.Inner is null)
                Fail(declaration, "unsupported function signature");
            MemoryObject? result = signature.Inner is { Kind: CTypeKind.Named, Name: "void" } ? null :
                NewMemoryObject(MemoryTypeName(CallTypeSpelling(signature.Inner), declaration));
            var info = new FunctionInfo(declaration, body, objects.ToArray(), result,
                StaticMemoryAddress(++memoryAllocation), signature);
            definitions.Add(Root(declaration), info);
        }
        foreach (var declaration in declarations)
            if (definitions.TryGetValue(Root(declaration), out var info))
                functionById.Add(Text(declaration, "id"), info);

        var evaluated = WalkEvaluated(ast).ToArray();
        var directReferences = evaluated.Where(node => Kind(node) == "CallExpr")
            .Select(node => Kids(node).FirstOrDefault())
            .Where(node => node is not null && Kind(node) == "ImplicitCastExpr" &&
                Text(node, "castKind") == "FunctionToPointerDecay")
            .Select(node => Bare(Kids(node!).Single()))
            .Where(node => Kind(node) == "DeclRefExpr")
            .Select(node => Text(node, "id")).ToHashSet(StringComparer.Ordinal);
        foreach (var node in evaluated.Where(node => Kind(node) == "DeclRefExpr" &&
            !directReferences.Contains(Text(node, "id"))))
            if (functionById.TryGetValue(Reference(node), out var function))
                addressTakenFunctions.Add(function);

        // Structured input can supply function references not taken in the source.
        var inputPointers = entryParameters.Count > 0
            ? entryParameters.Where(p => p.Role == "pointer").Select(p => p.Object.Type)
            : memoryObjects.TryGetValue(arrayId, out var array) ? [array.Type] : Enumerable.Empty<MemoryType>();
        inputMayContainFunctionPointers = inputPointers.Any(input => input.Kind != "pointer" ||
            MemoryTypeName(input.Element, report).Kind != "scalar");
    }

    private static string DirectCallId(JsonObject target) =>
        Reference(Kind(target) == "ImplicitCastExpr" &&
            Text(target, "castKind") == "FunctionToPointerDecay" ? Kids(target).Single() : target);

    private string FunctionAddress(JsonObject node)
    {
        var id = Reference(node);
        if (runtimeFunctions.TryGetValue(id, out var runtime))
            Fail(node, $"the project allocation function '{runtime}' requires a direct call");
        if (!functionById.TryGetValue(id, out var function))
            Fail(node, "function must have an internal definition");
        return function.Address;
    }

    private string FunctionDesignator(JsonObject node, Scope scope)
    {
        node = Bare(node);
        return Kind(node) == "UnaryOperator" && Text(node, "opcode") == "*"
            ? MemoryPointer(Kids(node).Single(), scope)
            : FunctionAddress(node);
    }

    private string BuildFunction(FunctionInfo function)
    {
        var id = Text(function.Declaration, "id");
        if (functionBodies.TryGetValue(id, out var existing))
            return existing;
        if (id == Text(report, "entryId") || !compilingFunctions.Add(id))
            throw new RequiresRecursiveCallsException();
        var previous = currentFunction;
        currentFunction = function;
        string body;
        try
        {
            body = $".seq ({FlowStatement(function.Body, new([], [Affine.Variable(sizeId)]))}) .returnFlow";
        }
        finally
        {
            currentFunction = previous;
            compilingFunctions.Remove(id);
        }
        var name = $"function_{id}";
        functionBodies.Add(id, name);
        functionDefinitions.Add($"def {name} : Flow :=\n  {body}\n");
        return name;
    }

    private int RecursiveFunctionId(FunctionInfo function)
    {
        var id = Text(function.Declaration, "id");
        if (!recursiveFunctionIds.TryGetValue(id, out var index))
        {
            index = recursiveFunctions.Count;
            recursiveFunctionIds.Add(id, index);
            recursiveFunctions.Add(function);
        }
        return index;
    }

    private void BuildRecursiveFunctions(string entryBody)
    {
        var entries = new List<string>();
        for (var index = 0; index < recursiveFunctions.Count; index++)
        {
            var function = recursiveFunctions[index];
            var id = Text(function.Declaration, "id");
            var name = $"function_{id}";
            currentFunction = function;
            var body = id == Text(report, "entryId") ? entryBody :
                FlowStatement(function.Body, new([], [Affine.Variable(sizeId)]));
            functionDefinitions.Add($"def {name} : Flow :=\n  .seq ({body}) .returnFlow\n");
            entries.Add($"  | {index} => some {name}");
        }
        currentFunction = null;
        functionDefinitions.Add(
            "def functions : Flow.Functions\n" + string.Join("\n", entries) + "\n  | _ => none\n");
    }

    private string CopyObject(MemoryObject destination, MemoryObject source)
    {
        var type = destination.Type;
        if (type.Kind is "struct" or "array")
            return MemoryCopy(type, destination.Address, source.Address);
        if (type.Kind is "pointer" or "functionPointer")
            return $".pointerEval (.write ({destination.Address}) (.read ({source.Address})))";
        return $".scalarEval (.memoryWrite ({destination.Address}) {type.Scalar.Width} " +
            $"{BoolText(type.Scalar.Signed)} {BoolText(type.Scalar.Marked)} " +
            $"(.memoryRead ({source.Address})))";
    }

    private static bool SameCallType(MemoryType? left, MemoryType? right) =>
        left is null || right is null ? left is null && right is null :
        left.Kind == right.Kind && (left.Kind != "scalar" || left.Scalar == right.Scalar) &&
        (left.Kind != "struct" || left.Name == right.Name);

    private bool SameCallAnnotations(MemoryType? left, MemoryType? right, JsonObject site)
    {
        if (left is null || right is null || left.Kind != right.Kind)
            return true;
        if (left.Kind == "scalar")
            return left.Scalar.Marked == right.Scalar.Marked;
        if (left.Kind == "functionPointer")
            return CompatibleCTypes(
                CallType(left.Name, site) with { Qualifiers = Qualifiers.None },
                CallType(right.Name, site) with { Qualifiers = Qualifiers.None }, checkMarking: true);
        if (left.Kind is "pointer" or "array" &&
            left.Element != "void" && right.Element != "void")
            return SameCallAnnotations(MemoryTypeName(left.Element, site),
                MemoryTypeName(right.Element, site), site);
        return true;
    }

    private void CheckMarkedPointerArgument(MemoryType parameter, JsonObject argument)
    {
        while (Kind(argument) == "ParenExpr" || Kind(argument) == "ImplicitCastExpr" &&
            Text(argument, "castKind") is "NoOp" or "LValueToRValue")
            argument = Kids(argument).Single();
        var sourceType = MemoryTypeOf(argument);
        if (parameter.Kind is "pointer" or "functionPointer" &&
            !SameCallAnnotations(parameter, sourceType, argument))
            Fail(argument, "pointer values cannot change marked-value annotations");
    }

    private List<string> PrepareCalls(JsonObject node, Scope scope)
    {
        if (!HasEvaluatedCall(node))
            return [];
        if (Kind(node) == "CallExpr")
            return PrepareCall(node, scope);
        var children = Kids(node);
        if (Kind(node) == "BinaryOperator" && (Text(node, "opcode") is "&&" or "||") &&
            children.Skip(1).Any(HasEvaluatedCall))
            return PrepareLogicalCalls(node, children, scope);
        if (Kind(node) == "ConditionalOperator" &&
            children.Skip(1).Any(HasEvaluatedCall))
            return PrepareConditionalCalls(node, children, scope);
        if (Kind(node) == "BinaryOperator" && Text(node, "opcode") == "," &&
            children.Any(HasEvaluatedCall))
            return PrepareSequenceCalls(node, children, scope);
        return children.SelectMany(child => PrepareCalls(child, scope)).ToList();
    }

    private List<string> PrepareLogicalCalls(JsonObject node, JsonObject[] children, Scope scope)
    {
        var steps = PrepareCalls(children[0], scope);
        var test = ScalarTest(children[0], scope);
        var right = PrepareCalls(children[1], scope);
        var value = ScalarTest(children[1], scope);
        var result = NewMemoryObject(MemoryTypeOf(node));
        right.Add($".atom (.scalarEval (.memoryWrite ({result.Address}) 32 true false " +
            $"(.boolean ({value.Text}))))");
        var skipped = $".atom (.scalarEval (.memoryWrite ({result.Address}) 32 true false " +
            $"(.const {(Text(node, "opcode") == "&&" ? 0 : 1)})))";
        var evaluated = FlowSequence(right);
        steps.Add(Text(node, "opcode") == "&&"
            ? $".branch ({test.Text}) ({evaluated}) ({skipped})"
            : $".branch ({test.Text}) ({skipped}) ({evaluated})");
        callResults.Add(Text(node, "id"), result);
        return steps;
    }

    private List<string> PrepareConditionalCalls(JsonObject node, JsonObject[] children, Scope scope)
    {
        var steps = PrepareCalls(children[0], scope);
        var test = ScalarTest(children[0], scope);
        var yes = PrepareCalls(children[1], scope);
        var no = PrepareCalls(children[2], scope);
        if (Canonical(node) == "void")
        {
            yes.Add($".atom ({MemoryStatement(children[1], scope)})");
            no.Add($".atom ({MemoryStatement(children[2], scope)})");
            steps.Add($".branch ({test.Text}) ({FlowSequence(yes)}) ({FlowSequence(no)})");
            completedVoidExpressions.Add(Text(node, "id"));
            return steps;
        }
        var type = MemoryTypeOf(node);
        if (type.Kind == "scalar" &&
            (ScalarExpression(children[1], scope).Type.Marked ||
             ScalarExpression(children[2], scope).Type.Marked))
            type = new("scalar", "refine_index", 8, 8, MarkedType);
        var result = NewMemoryObject(type);
        yes.Add($".atom ({MemoryInitialize(node, type, result.Address, children[1], scope)})");
        no.Add($".atom ({MemoryInitialize(node, type, result.Address, children[2], scope)})");
        steps.Add($".branch ({test.Text}) ({FlowSequence(yes)}) ({FlowSequence(no)})");
        callResults.Add(Text(node, "id"), result);
        return steps;
    }

    private List<string> PrepareSequenceCalls(JsonObject node, JsonObject[] children, Scope scope)
    {
        var steps = PrepareCalls(children[0], scope);
        if (Kind(children[0]) != "CallExpr")
            steps.Add($".atom ({MemoryStatement(children[0], scope)})");
        steps.AddRange(PrepareCalls(children[1], scope));
        if (Canonical(node) == "void")
        {
            steps.Add($".atom ({MemoryStatement(children[1], scope)})");
            completedVoidExpressions.Add(Text(node, "id"));
            return steps;
        }
        var type = MemoryTypeOf(node);
        var result = NewMemoryObject(type);
        steps.Add($".atom ({MemoryInitialize(node, type, result.Address, children[1], scope)})");
        callResults.Add(Text(node, "id"), result);
        return steps;
    }

    private List<string> PrepareCall(JsonObject node, Scope scope)
    {
        var children = Kids(node);
        if (children.Length == 0)
            Fail(node, "call has no function expression");
        var target = children[0];
        var arguments = children.Skip(1).ToArray();
        var targetType = Text(target["type"] as JsonObject, "qualType");
        var directId = DirectCallId(target);
        if (runtimeFunctions.TryGetValue(directId, out var runtime))
            return PrepareAllocationCall(node, runtime, arguments, scope);
        var directCall = functionById.TryGetValue(directId, out var direct);
        CType? indirectSignature = null;
        FunctionInfo[] candidates;
        if (directCall && direct is not null)
            candidates = [direct];
        else
        {
            var pointer = CallType(targetType, target);
            if (pointer.Kind != CTypeKind.Pointer || pointer.Inner is not { Kind: CTypeKind.Function })
                Fail(node, "call requires a function-pointer type");
            indirectSignature = pointer.Inner;
            candidates = functionById.Values.Distinct()
                .Where(f => CompatibleCTypes(f.Signature, indirectSignature, checkMarking: false)).ToArray();
        }
        if (candidates.Length == 0)
            Fail(node, "call requires a compatible internal function definition");
        if (candidates.Any(f => f.ParameterObjects.Length != arguments.Length))
            Fail(node, "call argument count does not match its function");
        if (!directCall)
        {
            var resultType = Canonical(node) == "void" ? null : MemoryTypeOf(node);
            var argumentTypes = arguments.Select(MemoryTypeOf).ToArray();
            if (!SameCallType(candidates[0].Result?.Type, resultType) ||
                !SameCallAnnotations(candidates[0].Result?.Type, resultType, node) ||
                candidates[0].ParameterObjects.Where((item, index) =>
                    item.Type.Kind == "scalar" &&
                    !SameCallType(item.Type, argumentTypes[index])).Any())
                Fail(node, "indirect call changes marked-value annotations");
        }
        if (candidates.Any(f =>
            !SameCallType(f.Result?.Type, candidates[0].Result?.Type) ||
            !SameCallAnnotations(f.Result?.Type, candidates[0].Result?.Type, node) ||
            f.ParameterObjects.Where((item, index) =>
                !SameCallType(item.Type, candidates[0].ParameterObjects[index].Type) ||
                !SameCallAnnotations(item.Type, candidates[0].ParameterObjects[index].Type, node)).Any()))
            Fail(node, "indirect targets have incompatible marked-value annotations");
        if (indirectSignature is not null &&
            !CompatibleCTypes(candidates[0].Signature, indirectSignature, checkMarking: true))
            Fail(node, "indirect call changes marked-value annotations");
        for (var i = 0; i < arguments.Length; i++)
            CheckMarkedPointerArgument(candidates[0].ParameterObjects[i].Type, arguments[i]);

        var steps = PrepareCalls(target, scope);
        MemoryObject? targetSlot = null;
        if (directCall)
            steps.Add($".atom (.pointerEval ({MemoryPointer(target, scope)}))");
        else
        {
            targetSlot = NewMemoryObject(new("functionPointer", targetType, 4, 4));
            steps.Add($".atom (.pointerEval (.write ({targetSlot.Address}) ({MemoryPointer(target, scope)})))");
        }
        var savedArguments = new List<MemoryObject>();
        for (var i = 0; i < arguments.Length; i++)
        {
            steps.AddRange(PrepareCalls(arguments[i], scope));
            var temporary = NewMemoryObject(candidates[0].ParameterObjects[i].Type);
            savedArguments.Add(temporary);
            steps.Add($".atom ({MemoryInitialize(arguments[i], temporary.Type, temporary.Address, arguments[i], scope)})");
        }

        MemoryObject? savedResult = null;
        if (candidates[0].Result is { } resultObject)
        {
            savedResult = NewMemoryObject(resultObject.Type);
            callResults.Add(Text(node, "id"), savedResult);
        }
        var dispatch = ".call .breakFlow";
        var dispatchTargets = !directCall && !inputMayContainFunctionPointers
            ? candidates.Where(addressTakenFunctions.Contains).ToArray() : candidates;
        if (dispatchTargets.Length == 0)
            Fail(node, "call requires an available internal function reference");
        foreach (var function in dispatchTargets.Reverse())
        {
            string branch;
            if (useRecursiveCalls)
            {
                var binds = savedArguments.Select((argument, i) =>
                    CopyObject(InCalleeFrame(function.ParameterObjects[i]), argument));
                var receive = savedResult is not null && function.Result is not null
                    ? CopyObject(savedResult, InCalleeFrame(function.Result)) : ".skip";
                branch = $".invoke {RecursiveFunctionId(function)} ({Sequence(binds)}) ({receive})";
            }
            else
            {
                var name = BuildFunction(function);
                var invoke = new List<string>();
                for (var i = 0; i < savedArguments.Count; i++)
                    invoke.Add($".atom ({CopyObject(function.ParameterObjects[i], savedArguments[i])})");
                invoke.Add($".call {name}");
                if (savedResult is not null && function.Result is not null)
                    invoke.Add($".atom ({CopyObject(savedResult, function.Result)})");
                branch = FlowSequence(invoke);
            }
            if (directCall)
                dispatch = branch;
            else if (targetSlot is { } savedTarget)
                dispatch = $".branch (.pointerEqual (.read ({savedTarget.Address})) ({function.Address})) " +
                    $"({branch}) ({dispatch})";
        }
        steps.Add(dispatch);
        return steps;
    }

    private static bool HasEvaluatedCall(JsonObject node) =>
        WalkEvaluated(node).Any(item => Kind(item) == "CallExpr");

    private static IEnumerable<JsonObject> WalkEvaluated(JsonObject node)
    {
        yield return node;
        if (Kind(node) == "UnaryExprOrTypeTraitExpr")
            yield break;
        foreach (var child in Kids(node))
            foreach (var descendant in WalkEvaluated(child))
                yield return descendant;
    }

    private bool IsAllocationCall(JsonObject node)
    {
        node = Bare(node);
        return Kind(node) == "CallExpr" && Kids(node).FirstOrDefault() is { } target &&
            runtimeFunctions.TryGetValue(DirectCallId(target), out var runtime) && runtime == "malloc";
    }

    private List<string> PrepareAllocationCall(JsonObject node, string runtime, JsonObject[] arguments,
        Scope scope)
    {
        if (arguments.Length != 1)
            Fail(node, $"'{runtime}' requires exactly one argument");
        var argument = arguments[0];
        var steps = PrepareCalls(argument, scope);
        if (runtime == "malloc")
        {
            var result = NewMemoryObject(MemoryTypeOf(node));
            var size = ScalarExpression(argument, scope);
            steps.Add($".atom (.pointerEval (.write ({result.Address}) (.allocate ({size.Text}))))");
            callResults.Add(Text(node, "id"), result);
        }
        else
        {
            var bare = Bare(argument);
            if (Text(bare, "castKind") == "BitCast" && MemoryTypeOf(bare) is { Kind: "pointer", Element: "void" })
            {
                argument = Kids(bare).Single();
                if (MemoryTypeOf(argument).Kind != "pointer")
                    Fail(argument, "'free' requires a data pointer");
            }
            steps.Add($".atom (.deallocate ({MemoryPointer(argument, scope)}))");
        }
        return steps;
    }
}
