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
    private readonly HashSet<FunctionInfo> addressTakenFunctions = [];
    private readonly Dictionary<string, JsonObject> knownValueLocals = new(StringComparer.Ordinal);
    private readonly Dictionary<string, string> knownStructAliases = new(StringComparer.Ordinal);
    private readonly Dictionary<string, List<JsonObject>> localAssignments = new(StringComparer.Ordinal);
    private readonly Dictionary<(string Owner, string Field), List<JsonObject>> fieldAssignments = [];
    private readonly Dictionary<string, HashSet<FunctionInfo>> knownParameterTargets = new(StringComparer.Ordinal);
    private readonly Dictionary<(string Owner, string Field), HashSet<FunctionInfo>> knownStructParameterTargets = [];
    private readonly Dictionary<FunctionInfo, HashSet<FunctionInfo>> knownFunctionResults = [];
    private bool inputMayContainFunctionPointers;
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
        FindKnownParameterTargets(ast);
    }

    private static string DirectCallId(JsonObject target) =>
        Reference(Kind(target) == "ImplicitCastExpr" &&
            Text(target, "castKind") == "FunctionToPointerDecay" ? Kids(target).Single() : target);

    private static JsonObject? ReadBaseReference(JsonObject node)
    {
        node = Bare(node);
        while (Kind(node) == "MemberExpr" && node["isArrow"]?.GetValue<bool>() != true)
            node = Bare(Kids(node).Single());
        return Kind(node) == "DeclRefExpr" ? node : null;
    }

    private HashSet<FunctionInfo>? KnownFieldValues(string id, string fieldId, HashSet<string>? visiting)
    {
        if (knownStructParameterTargets.TryGetValue((id, fieldId), out var parameters))
            return new(parameters);
        if (!knownValueLocals.TryGetValue(id, out var ownerDeclaration))
            return null;
        var initializers = Kids(ownerDeclaration);
        if (initializers.Length > 0 && Kind(initializers[0]) != "InitListExpr")
            return null;
        var type = MemoryTypeOf(ownerDeclaration);
        if (type.Kind != "struct" || !memoryRecords.TryGetValue(type.Name, out var record))
            return null;
        var fields = Kids(record).Where(field => Kind(field) == "FieldDecl").ToArray();
        var index = Array.FindIndex(fields, field => Text(field, "id") == fieldId);
        var values = initializers.Length == 0 ? [] : Kids(initializers[0]);
        if (index < 0 || initializers.Length > 0 && index >= values.Length)
            return null;
        visiting ??= new(StringComparer.Ordinal);
        if (!visiting.Add(id))
            return null;
        try
        {
            var result = initializers.Length == 0 ? [] : KnownFunctionValues(values[index], visiting);
            result = result is null ? null : IncludeAssignments(result,
                fieldAssignments.GetValueOrDefault((id, fieldId)), visiting);
            result = result is null ? null : IncludeStructAssignments(result, id, fieldId, visiting);
            return result is { Count: > 0 } ? result : null;
        }
        finally
        {
            visiting.Remove(id);
        }
    }

    private HashSet<FunctionInfo>? KnownFunctionValues(JsonObject node, HashSet<string>? visiting = null)
    {
        if (Kind(node) == "ParenExpr" || Kind(node) == "ImplicitCastExpr" &&
            Text(node, "castKind") is "FunctionToPointerDecay" or "LValueToRValue" or "NoOp")
            return KnownFunctionValues(Kids(node).Single(), visiting);
        if (Kind(node) == "UnaryOperator" && Text(node, "opcode") == "&")
            return functionById.TryGetValue(Reference(Kids(node).Single()), out var addressed)
                ? [addressed] : null;
        if (Kind(node) == "UnaryOperator" && Text(node, "opcode") == "*")
            return KnownFunctionValues(Kids(node).Single(), visiting);
        if (Kind(node) == "DeclRefExpr" && functionById.TryGetValue(Reference(node), out var function))
            return [function];
        if (Kind(node) == "DeclRefExpr" && knownParameterTargets.TryGetValue(Reference(node), out var parameters))
            return new(parameters);
        if (Kind(node) == "CallExpr")
        {
            var target = Kids(node).FirstOrDefault();
            if (target is not null && functionById.TryGetValue(DirectCallId(target), out var callee) &&
                knownFunctionResults.TryGetValue(callee, out var results))
                return new(results);
        }
        if (Kind(node) == "DeclRefExpr" && knownValueLocals.TryGetValue(Reference(node), out var declaration))
        {
            visiting ??= new(StringComparer.Ordinal);
            var id = Reference(node);
            if (!visiting.Add(id))
                return null;
            try
            {
                var initializers = Kids(declaration);
                var result = initializers.Length == 0 ? [] : KnownFunctionValues(initializers.Single(), visiting);
                result = result is null ? null :
                    IncludeAssignments(result, localAssignments.GetValueOrDefault(id), visiting);
                return result is { Count: > 0 } ? result : null;
            }
            finally
            {
                visiting.Remove(id);
            }
        }
        if (Kind(node) == "MemberExpr")
        {
            var owner = Bare(Kids(node).Single());
            var id = Reference(owner);
            if (node["isArrow"]?.GetValue<bool>() == true &&
                !knownStructAliases.TryGetValue(id, out id))
                return null;
            return Kind(owner) == "DeclRefExpr"
                ? KnownFieldValues(id, Text(node, "referencedMemberDecl"), visiting) : null;
        }
        if (Kind(node) == "ConditionalOperator")
        {
            var children = Kids(node);
            var yes = KnownFunctionValues(children[1], visiting);
            var no = KnownFunctionValues(children[2], visiting);
            if (yes is not null && no is not null)
            {
                yes.UnionWith(no);
                return yes;
            }
        }
        return null;
    }

    private HashSet<FunctionInfo>? IncludeAssignments(HashSet<FunctionInfo> targets,
        List<JsonObject>? assignments, HashSet<string>? visiting)
    {
        foreach (var assignment in assignments ?? [])
        {
            var values = KnownFunctionValues(assignment, visiting);
            if (values is null)
                return null;
            targets.UnionWith(values);
        }
        return targets;
    }

    private HashSet<FunctionInfo>? IncludeStructAssignments(HashSet<FunctionInfo> targets,
        string id, string fieldId, HashSet<string>? visiting)
    {
        foreach (var assignment in localAssignments.GetValueOrDefault(id) ?? [])
        {
            var source = Bare(assignment);
            if (Kind(source) != "DeclRefExpr")
                return null;
            var values = KnownFieldValues(Reference(source), fieldId, visiting);
            if (values is null)
                return null;
            targets.UnionWith(values);
        }
        return targets;
    }

    private void FindKnownParameterTargets(JsonObject ast)
    {
        if (inputMayContainFunctionPointers)
            return;
        var arrowReads = Walk(ast).Where(node => Kind(node) == "ImplicitCastExpr" &&
            Text(node, "castKind") == "LValueToRValue")
            .Select(node => Bare(Kids(node).Single()))
            .Where(node => Kind(node) == "MemberExpr" && node["isArrow"]?.GetValue<bool>() == true)
            .Select(node => Bare(Kids(node).Single()))
            .Where(node => Kind(node) == "DeclRefExpr")
            .Select(node => Text(node, "id")).ToHashSet(StringComparer.Ordinal);
        var readReferences = Walk(ast).Where(node => Kind(node) == "ImplicitCastExpr" &&
            Text(node, "castKind") == "LValueToRValue")
            .Select(node => ReadBaseReference(Kids(node).Single()))
            .Where(node => node is not null)
            .Select(node => Text(node, "id")).ToHashSet(StringComparer.Ordinal);
        var aliasWrites = new List<(JsonObject Owner, string Field, JsonObject Value)>();
        foreach (var assignment in Walk(ast).Where(node =>
            Kind(node) == "BinaryOperator" && Text(node, "opcode") == "="))
        {
            var children = Kids(assignment);
            var destination = Bare(children[0]);
            if (Kind(destination) == "DeclRefExpr")
            {
                var id = Reference(destination);
                if (!localAssignments.TryGetValue(id, out var values))
                    localAssignments.Add(id, values = []);
                values.Add(children[1]);
                readReferences.Add(Text(destination, "id"));
            }
            else if (Kind(destination) == "MemberExpr" &&
                destination["isArrow"]?.GetValue<bool>() != true)
            {
                var owner = Bare(Kids(destination).Single());
                if (Kind(owner) != "DeclRefExpr")
                    continue;
                var key = (Reference(owner), Text(destination, "referencedMemberDecl"));
                if (!fieldAssignments.TryGetValue(key, out var values))
                    fieldAssignments.Add(key, values = []);
                values.Add(children[1]);
                readReferences.Add(Text(owner, "id"));
            }
            else if (Kind(destination) == "MemberExpr" &&
                destination["isArrow"]?.GetValue<bool>() == true)
            {
                var owner = Bare(Kids(destination).Single());
                if (Kind(owner) != "DeclRefExpr")
                    continue;
                aliasWrites.Add((owner, Text(destination, "referencedMemberDecl"), children[1]));
                arrowReads.Add(Text(owner, "id"));
            }
        }
        var references = Walk(ast).Where(node => Kind(node) == "DeclRefExpr").ToArray();
        var unsafeAliases = references.Where(reference => !arrowReads.Contains(Text(reference, "id")))
            .Select(Reference).ToHashSet(StringComparer.Ordinal);
        // Only direct member reads and writes keep an alias analyzable.
        foreach (var declaration in Walk(ast).Where(node =>
            Kind(node) == "VarDecl" && Kids(node).Length == 1))
        {
            var initial = Bare(Kids(declaration).Single());
            if (Kind(initial) != "UnaryOperator" || Text(initial, "opcode") != "&")
                continue;
            var owner = Bare(Kids(initial).Single());
            if (Kind(owner) != "DeclRefExpr")
                continue;
            var aliasId = Text(declaration, "id");
            if (unsafeAliases.Contains(aliasId))
                continue;
            knownStructAliases.Add(aliasId, Reference(owner));
            readReferences.Add(Text(owner, "id"));
        }
        foreach (var (alias, field, value) in aliasWrites)
        {
            if (!knownStructAliases.TryGetValue(Reference(alias), out var owner))
                continue;
            var key = (owner, field);
            if (!fieldAssignments.TryGetValue(key, out var values))
                fieldAssignments.Add(key, values = []);
            values.Add(value);
        }
        var nonReadLocals = references.Where(node =>
            !readReferences.Contains(Text(node, "id")))
            .Select(Reference).ToHashSet(StringComparer.Ordinal);
        foreach (var declaration in Walk(ast).Where(node =>
            Kind(node) == "VarDecl" && Kids(node).Length <= 1 &&
            !nonReadLocals.Contains(Text(node, "id"))))
            knownValueLocals.Add(Text(declaration, "id"), declaration);
        var callers = new Dictionary<FunctionInfo, List<JsonObject>>();
        foreach (var call in Walk(ast).Where(node => Kind(node) == "CallExpr"))
        {
            var target = Kids(call).FirstOrDefault();
            if (target is null || !functionById.TryGetValue(DirectCallId(target), out var callee))
                continue;
            if (!callers.TryGetValue(callee, out var sites))
                callers.Add(callee, sites = []);
            sites.Add(call);
        }
        // Unknown callers, writes, and escapes retain the conservative dispatch.
        bool changed;
        do
        {
            changed = false;
            foreach (var function in functionById.Values.Distinct())
            {
                if (function.Result?.Type.Kind == "functionPointer" &&
                    !knownFunctionResults.ContainsKey(function))
                {
                    var returns = Walk(function.Body).Where(node => Kind(node) == "ReturnStmt").ToArray();
                    var results = new HashSet<FunctionInfo>();
                    var knownResults = returns.Length > 0;
                    foreach (var returned in returns)
                    {
                        var children = Kids(returned);
                        var values = children.Length == 1 ? KnownFunctionValues(children[0]) : null;
                        if (values is null)
                        {
                            knownResults = false;
                            break;
                        }
                        results.UnionWith(values);
                    }
                    if (knownResults && results.Count > 0)
                    {
                        knownFunctionResults.Add(function, results);
                        changed = true;
                    }
                }
                if (addressTakenFunctions.Contains(function) ||
                    !callers.TryGetValue(function, out var sites))
                    continue;
                for (var index = 0; index < function.Parameters.Length; index++)
                {
                    var parameterId = Text(function.Parameters[index], "id");
                    if (nonReadLocals.Contains(parameterId))
                        continue;
                    var type = function.ParameterObjects[index].Type;
                    if (type.Kind == "functionPointer" && !knownParameterTargets.ContainsKey(parameterId))
                    {
                        var targets = new HashSet<FunctionInfo>();
                        var known = true;
                        foreach (var call in sites)
                        {
                            var children = Kids(call);
                            var values = index + 1 < children.Length ? KnownFunctionValues(children[index + 1]) : null;
                            if (values is null)
                            {
                                known = false;
                                break;
                            }
                            targets.UnionWith(values);
                        }
                        var assigned = known
                            ? IncludeAssignments(targets, localAssignments.GetValueOrDefault(parameterId), null)
                            : null;
                        if (assigned is not null && assigned.Count > 0)
                        {
                            knownParameterTargets.Add(parameterId, assigned);
                            changed = true;
                        }
                    }
                    if (type.Kind != "struct" || !memoryRecords.TryGetValue(type.Name, out var record))
                        continue;
                    foreach (var field in Kids(record).Where(field =>
                        Kind(field) == "FieldDecl" && MemoryTypeOf(field).Kind == "functionPointer"))
                    {
                        var fieldId = Text(field, "id");
                        if (knownStructParameterTargets.ContainsKey((parameterId, fieldId)))
                            continue;
                        var targets = new HashSet<FunctionInfo>();
                        var known = true;
                        foreach (var call in sites)
                        {
                            var children = Kids(call);
                            var argument = index + 1 < children.Length ? Bare(children[index + 1]) : null;
                            var values = argument is not null && Kind(argument) == "DeclRefExpr"
                                ? KnownFieldValues(Reference(argument), fieldId, null) : null;
                            if (values is null)
                            {
                                known = false;
                                break;
                            }
                            targets.UnionWith(values);
                        }
                        var assigned = known
                            ? IncludeAssignments(targets, fieldAssignments.GetValueOrDefault((parameterId, fieldId)), null)
                            : null;
                        assigned = assigned is null ? null : IncludeStructAssignments(
                            assigned, parameterId, fieldId, new(StringComparer.Ordinal) { parameterId });
                        if (assigned is not null && assigned.Count > 0)
                        {
                            knownStructParameterTargets.Add((parameterId, fieldId), assigned);
                            changed = true;
                        }
                    }
                }
            }
        }
        while (changed);
    }

    private string NormalizeSignature(string signature)
    {
        signature = Regex.Replace(signature,
            @"(?<=[(,])\s*const\s+([A-Za-z_]\w*)\s*(?=[,)])",
            match => memoryTypedefs.TryGetValue(match.Groups[1].Value, out var alias) &&
                alias.Underlying.TrimEnd().EndsWith('*') ? match.Groups[1].Value : match.Value);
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
        signature = Regex.Replace(signature,
            @"(?<=[(,])\s*const\s+((?:unsigned\s+)?(?:char|short|int|long(?:\s+long)?)|signed\s+char|_Bool)\s*(?=[,)])",
            "$1");
        signature = Regex.Replace(signature, @"(?<=\*)\s*(?:const|restrict)\s*(?=[,)])", "");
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

    private bool DefinitelyDistinctCallTypes(MemoryType? left, MemoryType? right, JsonObject site)
    {
        if (left?.Kind == "pointer" && right?.Kind == "pointer" &&
            left.Element != "void" && right.Element != "void")
            return DefinitelyDistinctCallTypes(MemoryTypeName(left.Element, site),
                MemoryTypeName(right.Element, site), site);
        if (left?.Kind != "scalar" || right?.Kind != "scalar")
            return false;
        var leftName = NormalizeSignature(left.Name);
        var rightName = NormalizeSignature(right.Name);
        return IsFundamentalInteger(leftName) && IsFundamentalInteger(rightName) &&
            leftName != rightName;
    }

    private static bool IsFundamentalInteger(string name) => name is
        "_Bool" or "char" or "signedchar" or "unsignedchar" or
        "short" or "unsignedshort" or "int" or "unsignedint" or
        "long" or "unsignedlong" or "longlong" or "unsignedlonglong";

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
        var directId = DirectCallId(target);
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
                !DefinitelyDistinctCallTypes(f.Result?.Type, resultType, node) &&
                f.ParameterObjects.Select((item, index) =>
                    CompatibleCallShape(item.Type, argumentTypes[index]) &&
                    !DefinitelyDistinctCallTypes(item.Type, argumentTypes[index], node)).All(match => match));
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
        var dispatchTargets = !directCall && !inputMayContainFunctionPointers
            ? candidates.Where(addressTakenFunctions.Contains).ToArray() : candidates;
        var knownTargets = !directCall && !inputMayContainFunctionPointers
            ? KnownFunctionValues(target) : null;
        if (knownTargets is not null)
            dispatchTargets = dispatchTargets.Where(knownTargets.Contains).ToArray();
        if (dispatchTargets.Length == 0)
            Fail(node, "call requires an available internal function reference");
        foreach (var function in dispatchTargets.Reverse())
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
