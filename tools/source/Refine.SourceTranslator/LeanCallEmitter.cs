using System.Text.Json.Nodes;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private sealed class RequiresDeferredCallsException : Exception;
    private sealed record FunctionInfo(JsonObject Declaration, JsonObject Body,
        JsonObject[] Parameters, MemoryObject[] ParameterObjects, MemoryObject? Result,
        string Address, CType Signature);

    private readonly Dictionary<string, FunctionInfo> functionById = new(StringComparer.Ordinal);
    private readonly Dictionary<string, MemoryObject> callResults = new(StringComparer.Ordinal);
    private readonly HashSet<string> completedVoidExpressions = new(StringComparer.Ordinal);
    private readonly Dictionary<string, string> functionBodies = new(StringComparer.Ordinal);
    private readonly HashSet<string> compilingFunctions = new(StringComparer.Ordinal);
    private readonly List<string> functionDefinitions = [];
    private readonly List<FunctionInfo> deferredFunctions = [];
    private readonly Dictionary<string, int> deferredFunctionIds = new(StringComparer.Ordinal);
    private readonly Dictionary<string, string> activeFunctionFlags = new(StringComparer.Ordinal);
    private readonly HashSet<FunctionInfo> addressTakenFunctions = [];
    private bool inputMayContainFunctionPointers;
    private bool buildingDeferredFunction;
    private int indirectCallDepth;
    private FunctionInfo? currentFunction;

    private void RegisterFunctions(JsonObject ast)
    {
        var declarations = Kids(ast).Where(node => Kind(node) == "FunctionDecl").ToArray();
        var byId = declarations.ToDictionary(node => Text(node, "id"), StringComparer.Ordinal);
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
                    item = new(MemoryAddress(++memoryAllocation), MemoryTypeOf(parameter));
                    memoryObjects.Add(id, item);
                }
                objects.Add(item);
            }
            var signature = CallType(Text(declaration["type"] as JsonObject, "qualType"), declaration);
            if (signature.Kind != CTypeKind.Function || signature.Inner is null)
                Fail(declaration, "unsupported function signature");
            MemoryObject? result = signature.Inner is { Kind: CTypeKind.Named, Name: "void" } ? null :
                new(MemoryAddress(++memoryAllocation), MemoryTypeName(CallTypeSpelling(signature.Inner), declaration));
            var info = new FunctionInfo(declaration, body, parameters, objects.ToArray(), result,
                MemoryAddress(++memoryAllocation), signature);
            definitions.Add(Root(declaration), info);
        }
        foreach (var declaration in declarations)
            if (definitions.TryGetValue(Root(declaration), out var info))
                functionById.Add(Text(declaration, "id"), info);
        if (useDeferredCalls)
            foreach (var function in functionById.Values.Distinct())
                activeFunctionFlags.Add(Text(function.Declaration, "id"), MemoryAddress(++memoryAllocation));

        var directReferences = Walk(ast).Where(node => Kind(node) == "CallExpr")
            .Select(node => Kids(node).FirstOrDefault())
            .Where(node => node is not null && Kind(node) == "ImplicitCastExpr" &&
                Text(node, "castKind") == "FunctionToPointerDecay")
            .Select(node => Bare(Kids(node!).Single()))
            .Where(node => Kind(node) == "DeclRefExpr")
            .Select(node => Text(node, "id")).ToHashSet(StringComparer.Ordinal);
        foreach (var node in Walk(ast).Where(node => Kind(node) == "DeclRefExpr" &&
            !directReferences.Contains(Text(node, "id"))))
            if (functionById.TryGetValue(Reference(node), out var function))
                addressTakenFunctions.Add(function);

        // Structured input can supply function references not taken in the source.
        var input = memoryObjects[arrayId].Type;
        inputMayContainFunctionPointers = input.Kind != "pointer" ||
            MemoryTypeName(input.Element, report).Kind != "scalar";
    }

    private static string DirectCallId(JsonObject target) =>
        Reference(Kind(target) == "ImplicitCastExpr" &&
            Text(target, "castKind") == "FunctionToPointerDecay" ? Kids(target).Single() : target);

    private string FunctionAddress(JsonObject node)
    {
        var id = Reference(node);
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
        if (useDeferredCalls)
        {
            if (!deferredFunctionIds.TryGetValue(id, out var index))
            {
                index = deferredFunctions.Count;
                deferredFunctionIds.Add(id, index);
                deferredFunctions.Add(function);
            }
            return buildingDeferredFunction
                ? $"deferredFunction depth {index}" : $"function_{id}";
        }
        if (functionBodies.TryGetValue(id, out var existing))
            return existing;
        if (id == Text(report, "entryId") || !compilingFunctions.Add(id))
        {
            if (indirectCallDepth > 0)
                throw new RequiresDeferredCallsException();
            Fail(function.Declaration, "recursive calls are not supported until Step 10");
        }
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

    private void BuildDeferredFunctions()
    {
        var bodies = new List<string>();
        buildingDeferredFunction = true;
        try
        {
            for (var index = 0; index < deferredFunctions.Count; index++)
            {
                var function = deferredFunctions[index];
                currentFunction = function;
                var body = FlowStatement(function.Body, new([], [Affine.Variable(sizeId)]));
                bodies.Add($"    | {index} => .seq ({body}) .returnFlow");
            }
        }
        finally
        {
            currentFunction = null;
            buildingDeferredFunction = false;
        }
        var depth = functionById.Values.Distinct().Count();
        functionDefinitions.Add(
            "def deferredFunction : Nat → Nat → Flow\n" +
            "  | 0, _ => .call .breakFlow\n" +
            "  | depth + 1, index =>\n" +
            "    match index with\n" + string.Join("\n", bodies) +
            "\n    | _ => .call .breakFlow\n");
        foreach (var function in deferredFunctions)
        {
            var id = Text(function.Declaration, "id");
            functionDefinitions.Add($"def function_{id} : Flow := deferredFunction {depth} {deferredFunctionIds[id]}\n");
        }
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
        if (!Walk(node).Any(item => Kind(item) == "CallExpr"))
            return [];
        if (Kind(node) == "CallExpr")
            return PrepareCall(node, scope);
        var children = Kids(node);
        if (Kind(node) == "BinaryOperator" && (Text(node, "opcode") is "&&" or "||") &&
            children.Skip(1).Any(child => Walk(child).Any(item => Kind(item) == "CallExpr")))
            return PrepareLogicalCalls(node, children, scope);
        if (Kind(node) == "ConditionalOperator" &&
            children.Skip(1).Any(child => Walk(child).Any(item => Kind(item) == "CallExpr")))
            return PrepareConditionalCalls(node, children, scope);
        if (Kind(node) == "BinaryOperator" && Text(node, "opcode") == "," &&
            children.Any(child => Walk(child).Any(item => Kind(item) == "CallExpr")))
            return PrepareSequenceCalls(node, children, scope);
        return children.SelectMany(child => PrepareCalls(child, scope)).ToList();
    }

    private List<string> PrepareLogicalCalls(JsonObject node, JsonObject[] children, Scope scope)
    {
        var steps = PrepareCalls(children[0], scope);
        var test = ScalarExpression(children[0], scope);
        var right = PrepareCalls(children[1], scope);
        var value = ScalarExpression(children[1], scope);
        var result = new MemoryObject(MemoryAddress(++memoryAllocation), MemoryTypeOf(node));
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
        var test = ScalarExpression(children[0], scope);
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
        var result = new MemoryObject(MemoryAddress(++memoryAllocation), type);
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
        var result = new MemoryObject(MemoryAddress(++memoryAllocation), type);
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
        if (candidates.Any(f => f.Parameters.Length != arguments.Length))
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
            targetSlot = new MemoryObject(MemoryAddress(++memoryAllocation),
                new("functionPointer", targetType, 4, 4));
            steps.Add($".atom (.pointerEval (.write ({targetSlot.Address}) ({MemoryPointer(target, scope)})))");
        }
        var savedArguments = new List<MemoryObject>();
        for (var i = 0; i < arguments.Length; i++)
        {
            steps.AddRange(PrepareCalls(arguments[i], scope));
            var temporary = new MemoryObject(MemoryAddress(++memoryAllocation),
                candidates[0].ParameterObjects[i].Type);
            savedArguments.Add(temporary);
            steps.Add($".atom ({MemoryInitialize(arguments[i], temporary.Type, temporary.Address, arguments[i], scope)})");
        }

        MemoryObject? savedResult = null;
        if (candidates[0].Result is { } resultObject)
        {
            savedResult = new(MemoryAddress(++memoryAllocation), resultObject.Type);
            callResults.Add(Text(node, "id"), savedResult);
        }
        var dispatch = ".call .breakFlow";
        var dispatchTargets = !directCall && !inputMayContainFunctionPointers
            ? candidates.Where(addressTakenFunctions.Contains).ToArray() : candidates;
        if (dispatchTargets.Length == 0)
            Fail(node, "call requires an available internal function reference");
        foreach (var function in dispatchTargets.Reverse())
        {
            var functionId = Text(function.Declaration, "id");
            if (useDeferredCalls && functionId == Text(report, "entryId"))
            {
                if (directCall)
                    dispatch = ".call .breakFlow";
                else if (targetSlot is { } entryTarget)
                    dispatch = $".branch (.pointerEqual (.read ({entryTarget.Address})) ({function.Address})) " +
                        $"(.call .breakFlow) ({dispatch})";
                continue;
            }
            string name;
            if (!directCall)
                indirectCallDepth++;
            try
            {
                name = BuildFunction(function);
            }
            finally
            {
                if (!directCall)
                    indirectCallDepth--;
            }
            var invoke = new List<string>();
            if (useDeferredCalls)
                invoke.Add($".atom (.scalarEval (.memoryWrite ({activeFunctionFlags[functionId]}) 32 true false (.const 1)))");
            for (var i = 0; i < savedArguments.Count; i++)
                invoke.Add($".atom ({CopyObject(function.ParameterObjects[i], savedArguments[i])})");
            invoke.Add(useDeferredCalls ? $".callLazy (fun _ => {name})" : $".call {name}");
            if (useDeferredCalls)
                invoke.Add($".atom (.scalarEval (.memoryWrite ({activeFunctionFlags[functionId]}) 32 true false (.const 0)))");
            if (savedResult is not null && function.Result is not null)
                invoke.Add($".atom ({CopyObject(savedResult, function.Result)})");
            var branch = FlowSequence(invoke);
            if (useDeferredCalls)
                branch = $".branch (.memoryRead ({activeFunctionFlags[functionId]})) (.call .breakFlow) ({branch})";
            if (directCall)
                dispatch = branch;
            else if (targetSlot is { } savedTarget)
                dispatch = $".branch (.pointerEqual (.read ({savedTarget.Address})) ({function.Address})) " +
                    $"({branch}) ({dispatch})";
        }
        steps.Add(dispatch);
        return steps;
    }
}
