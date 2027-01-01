using System.Text.Json.Nodes;
using System.Text.RegularExpressions;

namespace Refine.SourceTranslator;

internal sealed partial class LeanEmitter
{
    private sealed record FunctionInfo(JsonObject Declaration, JsonObject Body,
        JsonObject[] Parameters, MemoryObject[] ParameterObjects, MemoryObject? Result,
        string Address, string Signature);

    private readonly Dictionary<string, FunctionInfo> functionById = new(StringComparer.Ordinal);
    private readonly Dictionary<string, MemoryObject> callResults = new(StringComparer.Ordinal);
    private readonly HashSet<string> completedVoidExpressions = new(StringComparer.Ordinal);
    private readonly Dictionary<string, string> functionBodies = new(StringComparer.Ordinal);
    private readonly HashSet<string> compilingFunctions = new(StringComparer.Ordinal);
    private readonly List<string> functionDefinitions = [];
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
            var signature = Text(declaration["type"] as JsonObject, "qualType");
            var split = signature.IndexOf('(');
            if (split < 0)
                Fail(declaration, "unsupported function signature");
            var returnName = signature[..split].TrimEnd();
            if (Regex.IsMatch(signature[split..], @"^\(\s*\*"))
            {
                var args = signature.IndexOf('(', split + 1);
                var depth = 0;
                var end = -1;
                for (var i = args; i >= 0 && i < signature.Length; i++)
                {
                    if (signature[i] == '(') depth++;
                    if (signature[i] == ')' && --depth == 0) { end = i; break; }
                }
                if (end < 0 || end + 1 >= signature.Length || signature[end + 1] != ')')
                    Fail(declaration, "unsupported function-pointer return type");
                returnName += " (*)" + signature[(end + 2)..];
            }
            MemoryObject? result = returnName == "void" ? null :
                new(MemoryAddress(++memoryAllocation), MemoryTypeName(returnName, declaration));
            var info = new FunctionInfo(declaration, body, parameters, objects.ToArray(), result,
                MemoryAddress(++memoryAllocation), NormalizeSignature(signature));
            definitions.Add(Root(declaration), info);
        }
        foreach (var declaration in declarations)
            if (definitions.TryGetValue(Root(declaration), out var info))
                functionById.Add(Text(declaration, "id"), info);
    }

    private string NormalizeSignature(string signature)
    {
        for (var pass = 0; pass <= memoryTypedefs.Count; pass++)
        {
            var expanded = Regex.Replace(signature, @"\bstruct\s+[A-Za-z_]\w*|\b[A-Za-z_]\w*\b",
                match => !match.Value.StartsWith("struct ", StringComparison.Ordinal) &&
                    memoryTypedefs.TryGetValue(match.Value, out var alias) &&
                    alias.Underlying != match.Value ? alias.Underlying : match.Value);
            if (expanded == signature)
                break;
            signature = expanded;
        }
        signature = Regex.Replace(signature, @"\bunsigned\s+long\s+long(?:\s+int)?\b", "unsigned long long");
        signature = Regex.Replace(signature, @"\b(?:signed\s+)?long\s+long(?:\s+int)?\b", "long long");
        signature = Regex.Replace(signature, @"\bunsigned\s+long(?:\s+int)?\b", "unsigned long");
        signature = Regex.Replace(signature, @"\b(?:signed\s+)?long(?:\s+int)?\b", "long");
        signature = Regex.Replace(signature, @"\bunsigned\s+short(?:\s+int)?\b", "unsigned short");
        signature = Regex.Replace(signature, @"\b(?:signed\s+)?short(?:\s+int)?\b", "short");
        signature = Regex.Replace(signature, @"\bsigned\s+int\b", "int");
        signature = Regex.Replace(signature, @"\bsigned\b(?!\s+char\b)", "int");
        signature = Regex.Replace(signature, @"\bunsigned\b(?!\s+(?:char|short|long|int)\b)", "unsigned int");
        return Regex.Replace(signature, @"\s+", "");
    }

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
        if (functionBodies.TryGetValue(id, out var existing))
            return existing;
        if (id == Text(report, "entryId") || !compilingFunctions.Add(id))
            Fail(function.Declaration, "recursive calls are not supported until Step 10");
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

    private static bool CompatibleCallShape(MemoryType? left, MemoryType? right) =>
        left is null || right is null ? left is null && right is null :
        left.Kind == right.Kind &&
        (left.Kind != "scalar" ||
         left.Size == right.Size && left.Scalar.Signed == right.Scalar.Signed) &&
        (left.Kind != "struct" || left.Name == right.Name);

    private string MarkedSignature(string signature)
    {
        signature = Regex.Replace(signature, @"\bstruct\s+[A-Za-z_]\w*|\b[A-Za-z_]\w*\b",
            match => !match.Value.StartsWith("struct ", StringComparison.Ordinal) &&
                memoryTypedefs.TryGetValue(match.Value, out var alias) && alias.Marked
                ? "__refine_marked_index" : match.Value);
        return NormalizeSignature(signature);
    }

    private bool SameCallAnnotations(MemoryType? left, MemoryType? right, JsonObject site)
    {
        if (left is null || right is null || left.Kind != right.Kind)
            return true;
        if (left.Kind == "scalar")
            return left.Scalar.Marked == right.Scalar.Marked;
        if (left.Kind == "functionPointer")
            return MarkedSignature(left.Name) == MarkedSignature(right.Name);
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
        var targetType = Canonical(target);
        var signature = NormalizeSignature(Regex.Replace(targetType, @"\(\s*\*\s*\)", ""));
        var directId = Reference(Kind(target) == "ImplicitCastExpr" &&
            Text(target, "castKind") == "FunctionToPointerDecay" ? Kids(target).Single() : target);
        var directCall = functionById.TryGetValue(directId, out var direct);
        FunctionInfo[] candidates;
        if (directCall && direct is not null)
            candidates = [direct];
        else
            candidates = functionById.Values.Distinct().Where(f => f.Signature == signature).ToArray();
        if (candidates.Length == 0)
            Fail(node, "call requires a compatible internal function definition");
        if (!directCall)
        {
            var resultType = Canonical(node) == "void" ? null : MemoryTypeOf(node);
            var argumentTypes = arguments.Select(MemoryTypeOf).ToArray();
            var possible = functionById.Values.Distinct().Where(f =>
                f.ParameterObjects.Length == argumentTypes.Length &&
                CompatibleCallShape(f.Result?.Type, resultType) &&
                f.ParameterObjects.Select((item, index) =>
                    CompatibleCallShape(item.Type, argumentTypes[index])).All(match => match));
            if (possible.Any(function => !candidates.Contains(function)))
                Fail(node, "indirect call has potentially compatible targets with different signatures");
            if (!SameCallType(candidates[0].Result?.Type, resultType) ||
                !SameCallAnnotations(candidates[0].Result?.Type, resultType, node) ||
                candidates[0].ParameterObjects.Where((item, index) =>
                    item.Type.Kind == "scalar" &&
                    !SameCallType(item.Type, argumentTypes[index])).Any())
                Fail(node, "indirect call changes marked-value annotations");
        }
        if (candidates.Any(f => f.Parameters.Length != arguments.Length))
            Fail(node, "call argument count does not match its function");
        if (candidates.Any(f =>
            !SameCallType(f.Result?.Type, candidates[0].Result?.Type) ||
            !SameCallAnnotations(f.Result?.Type, candidates[0].Result?.Type, node) ||
            f.ParameterObjects.Where((item, index) =>
                !SameCallType(item.Type, candidates[0].ParameterObjects[index].Type) ||
                !SameCallAnnotations(item.Type, candidates[0].ParameterObjects[index].Type, node)).Any()))
            Fail(node, "indirect targets have incompatible marked-value annotations");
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
        foreach (var function in candidates.Reverse())
        {
            var name = BuildFunction(function);
            var invoke = new List<string>();
            for (var i = 0; i < savedArguments.Count; i++)
                invoke.Add($".atom ({CopyObject(function.ParameterObjects[i], savedArguments[i])})");
            invoke.Add($".call {name}");
            if (savedResult is not null && function.Result is not null)
                invoke.Add($".atom ({CopyObject(savedResult, function.Result)})");
            var branch = FlowSequence(invoke);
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
