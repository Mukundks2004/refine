using System.Numerics;

namespace Refine.Translator;

internal sealed class BodyTranslator(
    int functionIndex, byte[] data, FunctionType signature, IReadOnlyList<FunctionType> signatures,
    IReadOnlyList<FunctionType> types, IReadOnlyList<FunctionType> tags, bool hasTable,
    IReadOnlySet<uint> declaredFunctions, IReadOnlyList<WasmGlobal> globals,
    IReadOnlyList<WasmDataSegment> dataSegments, bool hasDataCount,
    IReadOnlyList<WasmElementSegment> elementSegments, uint maximumTableSize,
    bool hasMemory, uint maximumPages, bool assumeInBounds)
{
    private const byte I32 = 0x7f;
    private const byte I64 = 0x7e;
    private const byte FuncRef = 0x70;
    private const byte Unknown = 0xff;
    private const string Mask = "4294967295";
    private readonly WasmReader body = new(data);
    private readonly List<byte> localTypes = [.. signature.Parameters];
    private readonly List<string> fragments = [];
    private int nextLocal;
    private int localsCount;

    private static readonly Dictionary<byte, string> IntegerOps = new()
    {
        [0x46] = "eq",
        [0x47] = "ne",
        [0x48] = "ltS",
        [0x49] = "ltU",
        [0x4a] = "gtS",
        [0x4b] = "gtU",
        [0x4c] = "leS",
        [0x4d] = "leU",
        [0x4e] = "geS",
        [0x4f] = "geU",
        [0x51] = "eq",
        [0x52] = "ne",
        [0x53] = "ltS",
        [0x54] = "ltU",
        [0x55] = "gtS",
        [0x56] = "gtU",
        [0x57] = "leS",
        [0x58] = "leU",
        [0x59] = "geS",
        [0x5a] = "geU",
        [0x6a] = "add",
        [0x6b] = "sub",
        [0x6c] = "mul",
        [0x6d] = "divS",
        [0x6e] = "divU",
        [0x6f] = "remS",
        [0x70] = "remU",
        [0x71] = "and",
        [0x72] = "or",
        [0x73] = "xor",
        [0x74] = "shl",
        [0x75] = "shrS",
        [0x76] = "shrU",
        [0x7c] = "add",
        [0x7d] = "sub",
        [0x7e] = "mul",
        [0x7f] = "divS",
        [0x80] = "divU",
        [0x81] = "remS",
        [0x82] = "remU",
        [0x83] = "and",
        [0x84] = "or",
        [0x85] = "xor",
        [0x86] = "shl",
        [0x87] = "shrS",
        [0x88] = "shrU"
    };

    private static readonly Dictionary<byte, (byte Type, int Size, bool Signed)> Loads = new()
    {
        [0x28] = (I32, 4, false),
        [0x29] = (I64, 8, false),
        [0x2c] = (I32, 1, true),
        [0x2d] = (I32, 1, false),
        [0x2e] = (I32, 2, true),
        [0x2f] = (I32, 2, false),
        [0x30] = (I64, 1, true),
        [0x31] = (I64, 1, false),
        [0x32] = (I64, 2, true),
        [0x33] = (I64, 2, false),
        [0x34] = (I64, 4, true),
        [0x35] = (I64, 4, false)
    };

    private static readonly Dictionary<byte, (byte Type, int Size)> Stores = new()
    {
        [0x36] = (I32, 4),
        [0x37] = (I64, 8),
        [0x3a] = (I32, 1),
        [0x3b] = (I32, 2),
        [0x3c] = (I64, 1),
        [0x3d] = (I64, 2),
        [0x3e] = (I64, 4)
    };

    private readonly record struct Value(int Local, byte Type);
    private readonly record struct Label(
        byte[] Types, int[] ResultLocals, bool IsFunction = false, bool IsCatch = false);
    private sealed record Parsed(List<string> Statements, byte Ending, bool Terminated);

    public (string Statement, int Locals, IReadOnlyList<string> Fragments) Translate()
    {
        uint groups = body.ReadU32();
        for (uint i = 0; i < groups; i++)
        {
            uint count = body.ReadU32();
            byte type = body.ReadByte();
            if (type is not (I32 or I64 or FuncRef))
                throw new TranslationException("only integer and function reference locals are supported");
            if (count > int.MaxValue - localTypes.Count)
                throw new TranslationException("too many locals");
            for (uint j = 0; j < count; j++) localTypes.Add(type);
        }
        localsCount = localTypes.Count;
        nextLocal = localsCount;
        var prologue = new List<string>();
        for (int i = 0; i < signature.Parameters.Length; i++)
            if (signature.Parameters[i] == I32)
                prologue.Add($".set {i} (.bin .and (.get {i}) (.const (BitVec.ofNat 64 {Mask})))");
        for (int i = signature.Parameters.Length; i < localsCount; i++)
            prologue.Add($".set {i} (.const 0)");

        var stack = new List<Value>();
        Parsed parsed = ParseSequence(stack, [new(signature.Results, [], true)], 0, false);
        body.Finish();
        prologue.AddRange(parsed.Statements);
        string tail = ".skip";
        if (parsed.Terminated)
        {
            if (stack.Count > signature.Results.Length ||
                !stack.Select(value => value.Type).Zip(
                    signature.Results.Skip(signature.Results.Length - stack.Count),
                    (actual, expected) => actual == Unknown || actual == expected).All(matches => matches))
                throw new TranslationException("function result type or stack mismatch");
        }
        else
        {
            if (stack.Count != signature.Results.Length ||
                !stack.Select(value => value.Type).SequenceEqual(signature.Results))
                throw new TranslationException("function must leave results of the declared types");
            tail = ReturnValues(stack);
        }
        return (Sequence(prologue, tail), nextLocal - signature.Parameters.Length, fragments);
    }

    private string ReturnValues(IReadOnlyList<Value> values)
    {
        if (values.Count == 0) return ".ret none";
        var stores = new List<string>();
        for (int i = 1; i < values.Count; i++)
            stores.Add($".store (.const {WasmTranslator.ResultAddress(globals.Count, i - 1)}) (.get {values[i].Local})");
        return Sequence(stores, $".ret (some (.get {values[0].Local}))");
    }

    private static string Sequence(List<string> statements, string tail = ".skip")
    {
        string Build(int start, int end)
        {
            if (end - start == 1) return start == statements.Count ? tail : statements[start];
            int middle = start + (end - start) / 2;
            return $".seq ({Build(start, middle)}) ({Build(middle, end)})";
        }
        return Build(0, statements.Count + 1);
    }

    private string AddFragment(string statement)
    {
        string name = $"translatedFragment{functionIndex}_{fragments.Count}";
        fragments.Add($"def {name} : Stmt 64 := {statement}\n\n");
        return name;
    }

    private Parsed ParseSequence(List<Value> stack, List<Label> labels, int floor, bool allowElse,
        bool allowCatch = false)
    {
        var statements = new List<string>();
        bool terminated = false;
        void MarkUnreachable()
        {
            terminated = true;
            stack.RemoveRange(floor, stack.Count - floor);
        }
        Value Pop(byte? expected = null)
        {
            if (stack.Count <= floor)
            {
                if (!terminated) throw new TranslationException("operand stack underflow");
                return new(0, expected ?? Unknown);
            }
            Value value = stack[^1];
            stack.RemoveAt(stack.Count - 1);
            if (expected is not null && expected != Unknown &&
                value.Type != Unknown && value.Type != expected)
                throw new TranslationException("operand type mismatch");
            if (value.Type == Unknown && expected is byte type && type != Unknown)
                return new(value.Local, type);
            return value;
        }
        void Push(string expr, byte type)
        {
            int local = nextLocal++;
            statements.Add($".set {local} ({expr})");
            stack.Add(new(local, type));
        }
        string Branch(uint depth)
        {
            if (depth >= labels.Count) throw new TranslationException("branch target outside supported blocks");
            Label target = labels[(int)depth];
            if (target.Types.Length == 0)
                return target.IsFunction ? ".ret none" : $".br {depth}";
            int present = Math.Min(stack.Count - floor, target.Types.Length);
            if (!terminated && present != target.Types.Length)
                throw new TranslationException("branch result type or stack mismatch");
            var values = new Value[target.Types.Length];
            int missing = values.Length - present;
            for (int i = 0; i < values.Length; i++)
            {
                values[i] = i < missing ? new(0, target.Types[i]) : stack[stack.Count - present + i - missing];
                if (values[i].Type != Unknown && values[i].Type != target.Types[i])
                    throw new TranslationException("branch result type or stack mismatch");
            }
            if (target.IsFunction)
                return ReturnValues(values);
            var assignments = new List<string>();
            var snapshots = new int[values.Length];
            for (int i = 0; i < values.Length; i++)
            {
                snapshots[i] = nextLocal++;
                assignments.Add($".set {snapshots[i]} (.get {values[i].Local})");
            }
            for (int i = 0; i < values.Length; i++)
                assignments.Add($".set {target.ResultLocals[i]} (.get {snapshots[i]})");
            return Sequence(assignments, $".br {depth}");
        }
        string OutOfBounds(string start, string length) =>
            $".bin .gtU (.bin .add ({start}) ({length})) " +
            $"(.bin .shl (.load (.const {WasmTranslator.GlobalAddress(globals.Count)})) (.const 16))";

        while (true)
        {
            byte op = body.ReadByte();
            if (op is 0x0b or 0x05 or 0x07 or 0x18 or 0x19)
            {
                if (op == 0x05 && !allowElse) throw new TranslationException("unexpected else");
                if (op is 0x07 or 0x18 or 0x19 && !allowCatch)
                    throw new TranslationException("unexpected exception handler");
                return new(statements, op, terminated);
            }
            if (op == 0x00)
            {
                statements.Add(".trap");
                MarkUnreachable();
            }
            else if (op == 0x01) continue;
            else if (op is 0x02 or 0x03 or 0x04 or 0x06)
            {
                BigInteger blockType = body.ReadSigned(33);
                FunctionType blockSignature;
                if (blockType == -64) blockSignature = new([], []);
                else if (blockType == -1) blockSignature = new([], [I32]);
                else if (blockType == -2) blockSignature = new([], [I64]);
                else if (blockType == -16) blockSignature = new([], [FuncRef]);
                else if (blockType >= 0 && blockType < types.Count)
                    blockSignature = types[(int)blockType];
                else throw new TranslationException("invalid block type");
                Value? condition = op == 0x04 ? Pop(I32) : null;
                var parameters = new Value[blockSignature.Parameters.Length];
                for (int i = parameters.Length - 1; i >= 0; i--)
                    parameters[i] = Pop(blockSignature.Parameters[i]);
                int[] parameterLocals = new int[parameters.Length];
                for (int i = 0; i < parameters.Length; i++)
                {
                    parameterLocals[i] = nextLocal++;
                    statements.Add($".set {parameterLocals[i]} (.get {parameters[i].Local})");
                }
                int[] resultLocals = new int[blockSignature.Results.Length];
                for (int i = 0; i < resultLocals.Length; i++) resultLocals[i] = nextLocal++;
                Label label = op == 0x03
                    ? new(blockSignature.Parameters, parameterLocals)
                    : new(blockSignature.Results, resultLocals);
                var innerLabels = new List<Label> { label };
                innerLabels.AddRange(labels);
                var innerStack = new List<Value>(stack);
                for (int i = 0; i < parameters.Length; i++)
                    innerStack.Add(new(parameterLocals[i], blockSignature.Parameters[i]));
                Parsed inner = ParseSequence(innerStack, innerLabels, stack.Count, op == 0x04, op == 0x06);
                void FinishArm(Parsed arm, List<Value> armStack)
                {
                    if (arm.Terminated)
                    {
                        int extra = armStack.Count - stack.Count;
                        if (extra > blockSignature.Results.Length ||
                            !armStack.Skip(stack.Count).Select(value => value.Type).Zip(
                                blockSignature.Results.Skip(blockSignature.Results.Length - extra),
                                (actual, expected) => actual == Unknown || actual == expected).All(matches => matches))
                            throw new TranslationException("block result type or stack mismatch");
                        return;
                    }
                    int expectedCount = stack.Count + blockSignature.Results.Length;
                    if (armStack.Count != expectedCount ||
                        !armStack.Take(stack.Count).SequenceEqual(stack) ||
                        !armStack.Skip(stack.Count).Select(value => value.Type).SequenceEqual(blockSignature.Results))
                        throw new TranslationException("block result type or stack mismatch");
                    for (int i = 0; i < resultLocals.Length; i++)
                        arm.Statements.Add($".set {resultLocals[i]} (.get {armStack[stack.Count + i].Local})");
                }
                FinishArm(inner, innerStack);
                if (op == 0x04)
                {
                    var other = new List<string>();
                    if (inner.Ending == 0x05)
                    {
                        var otherStack = new List<Value>(stack);
                        for (int i = 0; i < parameters.Length; i++)
                            otherStack.Add(new(parameterLocals[i], blockSignature.Parameters[i]));
                        Parsed parsedElse = ParseSequence(otherStack, innerLabels, stack.Count, false);
                        FinishArm(parsedElse, otherStack);
                        other = parsedElse.Statements;
                    }
                    else
                    {
                        if (!blockSignature.Parameters.SequenceEqual(blockSignature.Results))
                            throw new TranslationException("if without else requires matching parameter and result types");
                        for (int i = 0; i < resultLocals.Length; i++)
                            other.Add($".set {resultLocals[i]} (.get {parameterLocals[i]})");
                    }
                    statements.Add($".block (.ite (.get {condition!.Value.Local}) " +
                        $"({Sequence(inner.Statements)}) ({Sequence(other)}))");
                }
                else if (op == 0x06 && inner.Ending == 0x18)
                {
                    uint depth = body.ReadU32();
                    if (depth >= labels.Count) throw new TranslationException("delegate target out of bounds");
                    statements.Add($".block (.tryDelegate {depth} ({Sequence(inner.Statements)}))");
                }
                else if (op == 0x06)
                {
                    var handlers = new List<string>();
                    var handlerLabels = new List<Label>(innerLabels);
                    handlerLabels[0] = handlerLabels[0] with { IsCatch = true };
                    byte ending = inner.Ending;
                    while (ending == 0x07)
                    {
                        uint tag = body.ReadU32();
                        if (tag >= tags.Count) throw new TranslationException("catch tag index out of bounds");
                        var handlerStack = new List<Value>(stack);
                        var targets = new List<int>();
                        foreach (byte type in tags[(int)tag].Parameters)
                        {
                            int local = nextLocal++;
                            targets.Add(local);
                            handlerStack.Add(new(local, type));
                        }
                        Parsed handler = ParseSequence(handlerStack, handlerLabels, stack.Count, false, true);
                        FinishArm(handler, handlerStack);
                        handlers.Add($"({tag}, [{string.Join(", ", targets)}], {Sequence(handler.Statements)})");
                        ending = handler.Ending;
                    }
                    string catchAll = "none";
                    if (ending == 0x19)
                    {
                        var handlerStack = new List<Value>(stack);
                        Parsed handler = ParseSequence(handlerStack, handlerLabels, stack.Count, false);
                        FinishArm(handler, handlerStack);
                        catchAll = $"some ({Sequence(handler.Statements)})";
                        ending = handler.Ending;
                    }
                    if (ending != 0x0b || (handlers.Count == 0 && catchAll == "none"))
                        throw new TranslationException("try requires a catch");
                    statements.Add($".block (.tryCatch ({Sequence(inner.Statements)}) " +
                        $"[{string.Join(", ", handlers)}] ({catchAll}))");
                }
                else statements.Add($".{(op == 0x02 ? "block" : "loop")} ({Sequence(inner.Statements)})");
                for (int i = 0; i < resultLocals.Length; i++)
                    stack.Add(new(resultLocals[i], blockSignature.Results[i]));
            }
            else if (op is 0x0c or 0x0d)
            {
                uint depth = body.ReadU32();
                if (depth >= labels.Count) throw new TranslationException("branch target outside supported blocks");
                Value? condition = op == 0x0d ? Pop(I32) : null;
                Label target = labels[(int)depth];
                string branch = Branch(depth);
                if (op == 0x0d)
                    statements.Add(target.Types.Length == 0 && !target.IsFunction
                        ? $".brIf (.get {condition!.Value.Local}) {depth}"
                        : $".ite (.get {condition!.Value.Local}) ({branch}) (.skip)");
                else
                {
                    statements.Add(branch);
                    MarkUnreachable();
                }
            }
            else if (op == 0x0e)
            {
                uint count = body.ReadU32();
                if ((ulong)count + 1 > (ulong)body.Remaining)
                    throw new TranslationException("invalid branch table length");
                var depths = new List<uint>();
                for (uint i = 0; i < count; i++) depths.Add(body.ReadU32());
                uint defaultDepth = body.ReadU32();
                Value selector = Pop(I32);
                if (defaultDepth >= labels.Count || depths.Any(d => d >= labels.Count))
                    throw new TranslationException("branch target outside supported blocks");
                byte[] resultTypes = labels[(int)defaultDepth].Types;
                if (depths.Any(d => !labels[(int)d].Types.SequenceEqual(resultTypes)))
                    throw new TranslationException("branch table target type mismatch");
                string Dispatch(int start, int end)
                {
                    if (end - start == 1) return Branch(depths[start]);
                    int middle = start + (end - start) / 2;
                    string expression = $".ite (.bin .ltU (.get {selector.Local}) (.const {middle})) " +
                        $"({Dispatch(start, middle)}) ({Dispatch(middle, end)})";
                    return end - start < 16 ? expression : AddFragment(expression);
                }
                string fallback = Branch(defaultDepth);
                statements.Add(depths.Count == 0 ? fallback :
                    $".ite (.bin .ltU (.get {selector.Local}) (.const {depths.Count})) " +
                    $"({Dispatch(0, depths.Count)}) ({fallback})");
                MarkUnreachable();
            }
            else if (op == 0x0f)
            {
                var values = new Value[signature.Results.Length];
                for (int i = values.Length - 1; i >= 0; i--) values[i] = Pop(signature.Results[i]);
                statements.Add(ReturnValues(values));
                MarkUnreachable();
            }
            else if (op == 0x08)
            {
                uint tag = body.ReadU32();
                if (tag >= tags.Count) throw new TranslationException("throw tag index out of bounds");
                byte[] parameters = tags[(int)tag].Parameters;
                var args = new List<Value>();
                for (int i = parameters.Length - 1; i >= 0; i--) args.Add(Pop(parameters[i]));
                args.Reverse();
                statements.Add($".throw {tag} [{string.Join(", ", args.Select(v => $".get {v.Local}"))}]");
                MarkUnreachable();
            }
            else if (op == 0x09)
            {
                uint depth = body.ReadU32();
                if (depth >= labels.Count || !labels[(int)depth].IsCatch)
                    throw new TranslationException("rethrow target is not a catch label");
                int caughtDepth = labels.Take((int)depth).Count(label => label.IsCatch);
                statements.Add($".rethrow {caughtDepth}");
                MarkUnreachable();
            }
            else if (op == 0x10)
            {
                uint function = body.ReadU32();
                if (function >= signatures.Count) throw new TranslationException("call function index out of bounds");
                FunctionType called = signatures[(int)function];
                var args = new List<Value>();
                for (int i = called.Parameters.Length - 1; i >= 0; i--) args.Add(Pop(called.Parameters[i]));
                args.Reverse();
                string arguments = string.Join(", ", args.Select(v => $".get {v.Local}"));
                if (called.Results.Length > 0)
                {
                    int target = nextLocal++;
                    statements.Add($".callAssign {target} {function} [{arguments}]");
                    stack.Add(new(target, called.Results[0]));
                    for (int i = 1; i < called.Results.Length; i++)
                        Push($".load (.const {WasmTranslator.ResultAddress(globals.Count, i - 1)})", called.Results[i]);
                }
                else statements.Add($".call {function} [{arguments}]");
            }
            else if (op == 0x11)
            {
                uint typeIndex = body.ReadU32();
                if (typeIndex >= types.Count) throw new TranslationException("indirect call type index out of bounds");
                uint tableIndex = body.ReadU32();
                if (!hasTable || tableIndex != 0) throw new TranslationException("indirect call table index out of bounds");
                FunctionType called = types[(int)typeIndex];
                Value index = Pop(I32);
                var args = new List<Value>();
                for (int i = called.Parameters.Length - 1; i >= 0; i--) args.Add(Pop(called.Parameters[i]));
                args.Reverse();
                string arguments = string.Join(", ", args.Select(v => $".get {v.Local}"));
                int? target = called.Results.Length == 0 ? null : nextLocal++;
                int reference = nextLocal++;
                statements.Add($".ite (.bin .geU (.get {index.Local}) (.load (.const {WasmTranslator.TableSizeAddress}))) " +
                    $"(.trap) (.set {reference} (.load (.bin .add (.const {WasmTranslator.TableAddress}) (.get {index.Local}))))");
                var candidates = new List<int>();
                for (int function = 0; function < signatures.Count; function++)
                {
                    FunctionType candidate = signatures[function];
                    if (!candidate.Results.SequenceEqual(called.Results) ||
                        !candidate.Parameters.SequenceEqual(called.Parameters)) continue;
                    candidates.Add(function);
                }
                string Dispatch(int start, int end)
                {
                    if (start == end) return ".trap";
                    if (end - start == 1)
                    {
                        int function = candidates[start];
                        string call = target is int dst
                            ? $".callAssign {dst} {function} [{arguments}]"
                            : $".call {function} [{arguments}]";
                        return $".ite (.bin .eq (.get {reference}) (.const {(ulong)function + 1})) ({call}) (.trap)";
                    }
                    int middle = start + (end - start) / 2;
                    string expression = $".ite (.bin .ltU (.get {reference}) (.const {(ulong)candidates[middle] + 1})) " +
                        $"({Dispatch(start, middle)}) ({Dispatch(middle, end)})";
                    return end - start < 16 ? expression : AddFragment(expression);
                }
                statements.Add(Dispatch(0, candidates.Count));
                if (target is int result)
                {
                    stack.Add(new(result, called.Results[0]));
                    for (int i = 1; i < called.Results.Length; i++)
                        Push($".load (.const {WasmTranslator.ResultAddress(globals.Count, i - 1)})", called.Results[i]);
                }
            }
            else if (op == 0x1a) _ = Pop();
            else if (op is 0x1b or 0x1c)
            {
                byte? declaredType = null;
                if (op == 0x1c)
                {
                    if (body.ReadU32() != 1) throw new TranslationException("typed select requires one result type");
                    declaredType = body.ReadByte();
                    if (declaredType is not (I32 or I64 or FuncRef))
                        throw new TranslationException("unsupported typed select type");
                }
                Value condition = Pop(I32), other = Pop(declaredType), first = Pop(other.Type);
                if (op == 0x1b && (first.Type == FuncRef || other.Type == FuncRef))
                    throw new TranslationException("reference select requires a type");
                int target = nextLocal++;
                statements.Add($".ite (.get {condition.Local}) (.set {target} (.get {first.Local})) " +
                    $"(.set {target} (.get {other.Local}))");
                stack.Add(new(target, first.Type == Unknown ? other.Type : first.Type));
            }
            else if (op is 0x20 or 0x21 or 0x22)
            {
                uint local = body.ReadU32();
                if (local >= localsCount) throw new TranslationException("local index out of bounds");
                byte type = localTypes[(int)local];
                if (op == 0x20) Push($".get {local}", type);
                else
                {
                    Value value = Pop(type);
                    statements.Add($".set {local} (.get {value.Local})");
                    if (op == 0x22) stack.Add(value);
                }
            }
            else if (op is 0x23 or 0x24)
            {
                uint index = body.ReadU32();
                if (index >= globals.Count) throw new TranslationException("global index out of bounds");
                WasmGlobal global = globals[(int)index];
                ulong address = WasmTranslator.GlobalAddress((int)index);
                if (op == 0x23) Push($".load (.const {address})", global.Type);
                else
                {
                    if (!global.Mutable) throw new TranslationException("cannot set an immutable global");
                    Value value = Pop(global.Type);
                    statements.Add($".store (.const {address}) (.get {value.Local})");
                }
            }
            else if (op is 0x25 or 0x26)
            {
                uint tableIndex = body.ReadU32();
                if (!hasTable || tableIndex != 0) throw new TranslationException("table index out of bounds");
                Value? value = op == 0x26 ? Pop(FuncRef) : null;
                Value index = Pop(I32);
                statements.Add($".ite (.bin .geU (.get {index.Local}) (.load (.const {WasmTranslator.TableSizeAddress}))) " +
                    "(.trap) (.skip)");
                string address = $".bin .add (.const {WasmTranslator.TableAddress}) (.get {index.Local})";
                if (value is Value reference) statements.Add($".store ({address}) (.get {reference.Local})");
                else Push($".load ({address})", FuncRef);
            }
            else if (op is 0x41 or 0x42)
            {
                int bits = op == 0x41 ? 32 : 64;
                BigInteger value = body.ReadSigned(bits);
                if (value.Sign < 0) value += BigInteger.One << bits;
                Push($".const (BitVec.ofNat 64 {value})", op == 0x41 ? I32 : I64);
            }
            else if (op == 0xd0)
            {
                if (body.ReadSigned(33) != -16) throw new TranslationException("only null function references are supported");
                Push(".const 0", FuncRef);
            }
            else if (op == 0xd1)
                Push($".bin .eq (.get {Pop(FuncRef).Local}) (.const 0)", I32);
            else if (op == 0xd2)
            {
                uint function = body.ReadU32();
                if (function >= signatures.Count || !declaredFunctions.Contains(function))
                    throw new TranslationException("undeclared function reference");
                Push($".const {(ulong)function + 1}", FuncRef);
            }
            else if (op is 0x45 or 0x50)
                Push($".bin .eq (.get {Pop(op == 0x45 ? I32 : I64).Local}) (.const 0)", I32);
            else if (op is 0xa7 or 0xac or 0xad)
            {
                Value value = Pop(op == 0xa7 ? I64 : I32);
                string expression = op switch
                {
                    0xa7 => $".bin .and (.get {value.Local}) (.const (BitVec.ofNat 64 {Mask}))",
                    0xac => $".bin .shrS (.bin .shl (.get {value.Local}) (.const 32)) (.const 32)",
                    _ => $".get {value.Local}"
                };
                Push(expression, op == 0xa7 ? I32 : I64);
            }
            else if (op is >= 0xc0 and <= 0xc4)
            {
                byte type = op <= 0xc1 ? I32 : I64;
                int sourceBits = op switch { 0xc0 or 0xc2 => 8, 0xc1 or 0xc3 => 16, _ => 32 };
                Value value = Pop(type);
                int shift = 64 - sourceBits;
                string expr = $".bin .shrS (.bin .shl (.get {value.Local}) (.const {shift})) (.const {shift})";
                if (type == I32) expr = $".bin .and ({expr}) (.const (BitVec.ofNat 64 {Mask}))";
                Push(expr, type);
            }
            else if (op is >= 0x67 and <= 0x69 or >= 0x79 and <= 0x7b)
            {
                bool is32 = op <= 0x69;
                byte type = is32 ? I32 : I64;
                int width = is32 ? 32 : 64;
                int kind = is32 ? op - 0x67 : op - 0x79;
                Value value = Pop(type);
                int result = nextLocal++, counter = nextLocal++;
                int? leading = kind == 2 ? null : nextLocal++;
                statements.Add($".set {result} (.const 0)");
                statements.Add($".set {counter} (.const 0)");
                if (leading is not null) statements.Add($".set {leading} (.const 1)");
                string index = kind == 0
                    ? $".bin .sub (.const {width - 1}) (.get {counter})"
                    : $".get {counter}";
                string bit = $".bin .and (.bin .shrU (.get {value.Local}) ({index})) (.const 1)";
                var loopBody = new List<string>();
                if (leading is not null)
                {
                    loopBody.Add($".set {leading} (.bin .and (.get {leading}) (.bin .eq ({bit}) (.const 0)))");
                    bit = $".get {leading}";
                }
                loopBody.Add($".set {result} (.bin .add (.get {result}) ({bit}))");
                loopBody.Add($".set {counter} (.bin .add (.get {counter}) (.const 1))");
                loopBody.Add(".br 0");
                statements.Add($".block (.loop (.ite (.bin .ltU (.get {counter}) (.const {width})) " +
                    $"({Sequence(loopBody)}) (.br 1)))");
                stack.Add(new(result, type));
            }
            else if (op is 0x77 or 0x78 or 0x89 or 0x8a)
            {
                bool is32 = op is 0x77 or 0x78;
                bool rotateLeft = op is 0x77 or 0x89;
                byte type = is32 ? I32 : I64;
                Value amount = Pop(type), value = Pop(type);
                int width = is32 ? 32 : 64;
                string shift = $".bin .and (.get {amount.Local}) (.const {width - 1})";
                string inverse = $".bin .and (.bin .sub (.const {width}) ({shift})) (.const {width - 1})";
                string left = $".bin .shl (.get {value.Local}) ({(rotateLeft ? shift : inverse)})";
                string right = $".bin .shrU (.get {value.Local}) ({(rotateLeft ? inverse : shift)})";
                string expr = $".bin .or ({left}) ({right})";
                if (is32) expr = $".bin .and ({expr}) (.const (BitVec.ofNat 64 {Mask}))";
                Push(expr, type);
            }
            else if (IntegerOps.TryGetValue(op, out string? name))
            {
                bool is32 = op <= 0x4f || op is >= 0x6a and <= 0x76;
                byte type = is32 ? I32 : I64;
                Value right = Pop(type), left = Pop(type);
                string a = $".get {left.Local}", b = $".get {right.Local}";
                if (is32 && name is "ltS" or "leS" or "gtS" or "geS" or "shrS" or "divS" or "remS")
                {
                    a = $".bin .shrS (.bin .shl ({a}) (.const 32)) (.const 32)";
                    if (name != "shrS") b = $".bin .shrS (.bin .shl ({b}) (.const 32)) (.const 32)";
                }
                if (is32 && name is "shl" or "shrS" or "shrU")
                    b = $".bin .and ({b}) (.const 31)";
                string expr = $".bin .{name} ({a}) ({b})";
                bool comparison = op <= 0x5a;
                if (is32 && !comparison)
                    expr = $".bin .and ({expr}) (.const (BitVec.ofNat 64 {Mask}))";
                if (name is "divS" or "divU" or "remS" or "remU")
                {
                    int target = nextLocal++;
                    string operation = $".set {target} ({expr})";
                    if (name == "divS")
                    {
                        int bits = is32 ? 32 : 64;
                        string overflow =
                            $".bin .and (.bin .eq (.get {left.Local}) (.const (BitVec.ofNat 64 {BigInteger.One << (bits - 1)}))) " +
                            $"(.bin .eq (.get {right.Local}) (.const (BitVec.ofNat 64 {(BigInteger.One << bits) - 1})))";
                        operation = $".ite ({overflow}) (.trap) ({operation})";
                    }
                    statements.Add($".ite (.bin .eq (.get {right.Local}) (.const 0)) (.trap) ({operation})");
                    stack.Add(new(target, type));
                }
                else Push(expr, comparison || is32 ? I32 : I64);
            }
            else if (Loads.ContainsKey(op) || Stores.ContainsKey(op))
            {
                if (!hasMemory) throw new TranslationException("memory instruction without memory");
                bool load = Loads.TryGetValue(op, out var loadInfo);
                var (type, size) = load ? (loadInfo.Type, loadInfo.Size) : Stores[op];
                uint align = body.ReadU32(), offset = body.ReadU32();
                if (align > BitOperations.Log2((uint)size)) throw new TranslationException("invalid memory alignment");
                Value? value = load ? null : Pop(type);
                Value address = Pop(I32);
                string Addr(int i) => $".bin .add (.get {address.Local}) (.const {(ulong)offset + (uint)i})";
                if (!assumeInBounds)
                    statements.Add($".ite ({OutOfBounds(Addr(0), $".const {size}")}) (.trap) (.skip)");
                if (load)
                {
                    string expr = ".const 0";
                    for (int i = 0; i < size; i++)
                    {
                        string b = $".bin .and (.load ({Addr(i)})) (.const 255)";
                        expr = $".bin .or ({expr}) (.bin .shl ({b}) (.const {8 * i}))";
                    }
                    if (loadInfo.Signed)
                    {
                        int shift = 64 - 8 * size;
                        expr = $".bin .shrS (.bin .shl ({expr}) (.const {shift})) (.const {shift})";
                        if (type == I32) expr = $".bin .and ({expr}) (.const (BitVec.ofNat 64 {Mask}))";
                    }
                    Push(expr, type);
                }
                else
                {
                    for (int i = 0; i < size; i++)
                    {
                        string b = $".bin .and (.bin .shrU (.get {value!.Value.Local}) (.const {8 * i})) (.const 255)";
                        statements.Add($".store ({Addr(i)}) ({b})");
                    }
                }
            }
            else if (op == 0x3f)
            {
                if (!hasMemory) throw new TranslationException("memory instruction without memory");
                if (body.ReadU32() != 0) throw new TranslationException("memory index out of bounds");
                Push($".load (.const {WasmTranslator.GlobalAddress(globals.Count)})", I32);
            }
            else if (op == 0x40)
            {
                if (!hasMemory) throw new TranslationException("memory instruction without memory");
                if (body.ReadU32() != 0) throw new TranslationException("memory index out of bounds");
                Value delta = Pop(I32);
                int previous = nextLocal++, result = nextLocal++, available = nextLocal++;
                ulong pageAddress = WasmTranslator.GlobalAddress(globals.Count);
                statements.Add($".set {previous} (.load (.const {pageAddress}))");
                string grown = $".bin .add (.get {previous}) (.get {delta.Local})";
                string failure = $".set {result} (.const (BitVec.ofNat 64 {Mask}))";
                string success = $".seq (.store (.const {pageAddress}) ({grown})) (.set {result} (.get {previous}))";
                statements.Add($".ite (.bin .gtU ({grown}) (.const {maximumPages})) " +
                    $"({failure}) (.seq (.resourceDecision {available}) " +
                    $"(.ite (.get {available}) ({success}) ({failure})))");
                stack.Add(new(result, I32));
            }
            else if (op == 0xfc)
            {
                uint subopcode = body.ReadU32();
                if (subopcode is >= 12 and <= 17)
                {
                    WasmElementSegment? element = null;
                    if (subopcode is 12 or 13)
                    {
                        uint elementIndex = body.ReadU32();
                        if (elementIndex >= elementSegments.Count)
                            throw new TranslationException("element index out of bounds");
                        element = elementSegments[(int)elementIndex];
                        if (subopcode == 13)
                        {
                            statements.Add($".store (.const {element.FlagAddress}) (.const 0)");
                            continue;
                        }
                    }
                    if (!hasTable) throw new TranslationException("table instruction without table");
                    if (body.ReadU32() != 0 || (subopcode == 14 && body.ReadU32() != 0))
                        throw new TranslationException("table index out of bounds");
                    string tableSize = $".load (.const {WasmTranslator.TableSizeAddress})";
                    string RangeInvalid(string start, string length) =>
                        $".bin .gtU (.bin .add ({start}) ({length})) ({tableSize})";
                    string TableLoop(int counter, string length, string destination, string value, bool reverse)
                    {
                        string offset = reverse
                            ? $".bin .sub (.bin .sub ({length}) (.const 1)) (.get {counter})"
                            : $".get {counter}";
                        string address = $".bin .add (.const {WasmTranslator.TableAddress}) " +
                            $"(.bin .add ({destination}) ({offset}))";
                        string actualValue = value.Replace("$offset", $"({offset})", StringComparison.Ordinal);
                        var loopBody = new List<string>
                        {
                            $".store ({address}) ({actualValue})",
                            $".set {counter} (.bin .add (.get {counter}) (.const 1))",
                            ".br 0"
                        };
                        return $".block (.loop (.ite (.bin .ltU (.get {counter}) ({length})) " +
                            $"({Sequence(loopBody)}) (.br 1)))";
                    }
                    if (subopcode == 16)
                    {
                        Push(tableSize, I32);
                        continue;
                    }
                    if (subopcode == 15)
                    {
                        Value delta = Pop(I32), fill = Pop(FuncRef);
                        int previous = nextLocal++, result = nextLocal++, counter = nextLocal++, available = nextLocal++;
                        statements.Add($".set {previous} ({tableSize})");
                        string grown = $".bin .add (.get {previous}) (.get {delta.Local})";
                        var success = new List<string>
                        {
                            $".set {result} (.get {previous})",
                            $".set {counter} (.const 0)",
                            TableLoop(counter, $".get {delta.Local}", $".get {previous}", $".get {fill.Local}", false),
                            $".store (.const {WasmTranslator.TableSizeAddress}) ({grown})"
                        };
                        string failure = $".set {result} (.const (BitVec.ofNat 64 {Mask}))";
                        statements.Add($".ite (.bin .gtU ({grown}) (.const {maximumTableSize})) " +
                            $"({failure}) (.seq (.resourceDecision {available}) " +
                            $"(.ite (.get {available}) ({Sequence(success)}) ({failure})))");
                        stack.Add(new(result, I32));
                        continue;
                    }
                    Value length = Pop(I32);
                    Value source = subopcode == 17 ? Pop(FuncRef) : Pop(I32);
                    Value destination = Pop(I32);
                    string invalid = RangeInvalid($".get {destination.Local}", $".get {length.Local}");
                    if (subopcode == 14)
                        invalid = $".bin .or ({invalid}) " +
                            $"({RangeInvalid($".get {source.Local}", $".get {length.Local}")})";
                    else if (subopcode == 12)
                    {
                        string sourceInvalid = $".bin .gtU (.bin .add (.get {source.Local}) (.get {length.Local})) " +
                            $"(.bin .mul (.load (.const {element!.FlagAddress})) (.const {element.References.Length}))";
                        invalid = $".bin .or ({invalid}) ({sourceInvalid})";
                    }
                    statements.Add($".ite ({invalid}) (.trap) (.skip)");
                    int loopCounter = nextLocal++;
                    statements.Add($".set {loopCounter} (.const 0)");
                    string value = subopcode switch
                    {
                        12 => $".load (.bin .sub (.const {element!.BaseAddress}) " +
                            $"(.bin .add (.get {source.Local}) $offset))",
                        14 => $".load (.bin .add (.const {WasmTranslator.TableAddress}) " +
                            $"(.bin .add (.get {source.Local}) $offset))",
                        _ => $".get {source.Local}"
                    };
                    string forward = TableLoop(loopCounter, $".get {length.Local}", $".get {destination.Local}", value, false);
                    if (subopcode == 14)
                    {
                        string backward = TableLoop(loopCounter, $".get {length.Local}", $".get {destination.Local}", value, true);
                        statements.Add($".ite (.bin .ltU (.get {destination.Local}) (.get {source.Local})) " +
                            $"({forward}) ({backward})");
                    }
                    else statements.Add(forward);
                    continue;
                }
                else
                {
                    if (subopcode is not (8 or 9 or 10 or 11))
                        throw new TranslationException($"unsupported extended instruction {subopcode}");
                    WasmDataSegment? segment = null;
                    if (subopcode is 8 or 9)
                    {
                        if (!hasDataCount) throw new TranslationException("data count section is required");
                        uint dataIndex = body.ReadU32();
                        if (dataIndex >= dataSegments.Count) throw new TranslationException("data index out of bounds");
                        segment = dataSegments[(int)dataIndex];
                        if (subopcode == 9)
                        {
                            statements.Add($".store (.const {segment.FlagAddress}) (.const 0)");
                            continue;
                        }
                    }
                    if (!hasMemory) throw new TranslationException("memory instruction without memory");
                    if (body.ReadU32() != 0 || (subopcode == 10 && body.ReadU32() != 0))
                        throw new TranslationException("memory index out of bounds");
                    Value length = Pop(I32), source = Pop(I32), destination = Pop(I32);
                    string? invalid = null;
                    if (!assumeInBounds)
                    {
                        invalid = OutOfBounds($".get {destination.Local}", $".get {length.Local}");
                        if (subopcode == 10)
                            invalid = $".bin .or ({invalid}) " +
                                $"({OutOfBounds($".get {source.Local}", $".get {length.Local}")})";
                    }
                    if (segment is not null)
                    {
                        string sourceInvalid = $".bin .gtU (.bin .add (.get {source.Local}) (.get {length.Local})) " +
                            $"(.bin .mul (.load (.const {segment.FlagAddress})) (.const {segment.Contents.Length}))";
                        invalid = invalid is null ? sourceInvalid : $".bin .or ({invalid}) ({sourceInvalid})";
                    }
                    if (invalid is not null)
                        statements.Add($".ite ({invalid}) (.trap) (.skip)");
                    int counter = nextLocal++;
                    statements.Add($".set {counter} (.const 0)");
                    string BuildLoop(bool reverse)
                    {
                        string offset = reverse
                            ? $".bin .sub (.bin .sub (.get {length.Local}) (.const 1)) (.get {counter})"
                            : $".get {counter}";
                        string target = $".bin .add (.get {destination.Local}) ({offset})";
                        string value = subopcode switch
                        {
                            8 => $".bin .and (.load (.bin .sub (.const {segment!.BaseAddress}) " +
                                $"(.bin .add (.get {source.Local}) ({offset})))) (.const 255)",
                            10 => $".bin .and (.load (.bin .add (.get {source.Local}) ({offset}))) (.const 255)",
                            _ => $".bin .and (.get {source.Local}) (.const 255)"
                        };
                        var loopBody = new List<string>
                    {
                        $".store ({target}) ({value})",
                        $".set {counter} (.bin .add (.get {counter}) (.const 1))",
                        ".br 0"
                    };
                        return $".block (.loop (.ite (.bin .ltU (.get {counter}) (.get {length.Local})) " +
                            $"({Sequence(loopBody)}) (.br 1)))";
                    }
                    statements.Add(subopcode == 10
                        ? $".ite (.bin .ltU (.get {destination.Local}) (.get {source.Local})) ({BuildLoop(false)}) ({BuildLoop(true)})"
                        : BuildLoop(false));
                }
            }
            else throw new TranslationException($"unsupported instruction 0x{op:x2}");
        }
    }

}
