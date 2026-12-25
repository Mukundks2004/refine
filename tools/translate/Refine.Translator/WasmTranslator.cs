using System.Text;
using System.Numerics;

namespace Refine.Translator;

internal sealed record FunctionType(byte[] Parameters, byte[] Results);
internal sealed record WasmGlobal(byte Type, bool Mutable, BigInteger InitialValue);
internal sealed record WasmDataSegment(bool Passive, byte[] Contents, ulong FlagAddress, ulong BaseAddress);
internal sealed record WasmElementSegment(bool Passive, ulong[] References, ulong FlagAddress, ulong BaseAddress);

internal static class WasmTranslator
{
    private const byte I32 = 0x7f;
    private const byte I64 = 0x7e;
    private const byte FuncRef = 0x70;

    public static string Translate(byte[] input, bool assumeInBounds, string? selectedExport,
        bool initializeReactor = false)
    {
        var reader = new WasmReader(input);
        if (!reader.ReadBytes(8).SequenceEqual(new byte[] { 0, 0x61, 0x73, 0x6d, 1, 0, 0, 0 }))
            throw new TranslationException("expected a WebAssembly 1.0 binary");

        var sections = new Dictionary<byte, byte[]>();
        int previous = 0;
        while (!reader.AtEnd)
        {
            byte id = reader.ReadByte();
            byte[] data = reader.ReadBytes(reader.ReadU32());
            if (id == 0) { _ = new WasmReader(data).ReadName(); continue; }
            if (id is not (1 or 2 or 3 or 4 or 5 or 6 or 7 or 8 or 9 or 10 or 11 or 12 or 13))
                throw new TranslationException($"unsupported section {id}");
            int order = id switch { 13 => 6, 12 => 11, >= 10 => id + 2, >= 6 => id + 1, _ => id };
            if (order <= previous) throw new TranslationException("duplicate or out-of-order section");
            previous = order;
            sections.Add(id, data);
        }
        if (!new byte[] { 1, 3, 7, 10 }.All(sections.ContainsKey))
            throw new TranslationException("expected type, function, export and code sections");

        if (sections.TryGetValue(2, out byte[]? importSection))
        {
            var imports = new WasmReader(importSection);
            if (imports.ReadU32() != 0)
                throw new TranslationException("imported functions, tables, memory and globals are unsupported");
            imports.Finish();
        }

        var types = new WasmReader(sections[1]);
        uint typeCount = types.ReadU32();
        if (typeCount > types.Remaining / 3) throw new TranslationException("invalid function type count");
        var signaturesByType = new List<FunctionType>();
        for (uint i = 0; i < typeCount; i++)
        {
            if (types.ReadByte() != 0x60) throw new TranslationException("expected function type");
            uint count = types.ReadU32();
            byte[] parameters = types.ReadBytes(count);
            if (parameters.Any(t => t is not (I32 or I64 or FuncRef)))
                throw new TranslationException("only integer and function reference parameters are supported");
            uint resultCount = types.ReadU32();
            byte[] results = types.ReadBytes(resultCount);
            if (results.Any(t => t is not (I32 or I64 or FuncRef)))
                throw new TranslationException("only integer and function reference results are supported");
            signaturesByType.Add(new(parameters, results));
        }
        types.Finish();

        var funcs = new WasmReader(sections[3]);
        uint functionCount = funcs.ReadU32();
        if (functionCount == 0 || functionCount > funcs.Remaining)
            throw new TranslationException("invalid function count");
        var signatures = new List<FunctionType>();
        for (uint i = 0; i < functionCount; i++)
        {
            uint index = funcs.ReadU32();
            if (index >= signaturesByType.Count) throw new TranslationException("function type index out of bounds");
            signatures.Add(signaturesByType[(int)index]);
        }
        funcs.Finish();

        uint tableCount = 0;
        uint tableSize = 0;
        uint maximumTableSize = 0;
        if (sections.TryGetValue(4, out byte[]? tableSection))
        {
            var table = new WasmReader(tableSection);
            tableCount = table.ReadU32();
            if (tableCount > 1) throw new TranslationException("multiple tables are unsupported");
            if (tableCount != 0)
            {
                if (table.ReadByte() != 0x70)
                    throw new TranslationException("only function reference tables are supported");
                uint flags = table.ReadU32();
                if (flags > 1) throw new TranslationException("unsupported table limits");
                tableSize = table.ReadU32();
                maximumTableSize = flags == 1 ? table.ReadU32() : uint.MaxValue;
                if (tableSize > maximumTableSize)
                    throw new TranslationException("invalid table limits");
            }
            table.Finish();
        }

        uint memories = 0;
        uint initialPages = 0;
        uint maximumPages = 0;
        if (sections.TryGetValue(5, out byte[]? memorySection))
        {
            var memory = new WasmReader(memorySection);
            memories = memory.ReadU32();
            if (memories > 1) throw new TranslationException("multiple memories are unsupported");
            if (memories != 0)
            {
                uint flags = memory.ReadU32();
                if (flags > 1) throw new TranslationException("unsupported memory limits");
                uint minimum = memory.ReadU32();
                uint maximum = flags == 1 ? memory.ReadU32() : 65536;
                if (minimum > maximum || maximum > 65536)
                    throw new TranslationException("invalid memory limits");
                initialPages = minimum;
                maximumPages = maximum;
            }
            memory.Finish();
        }

        var tags = new List<FunctionType>();
        if (sections.TryGetValue(13, out byte[]? tagSection))
        {
            var tagReader = new WasmReader(tagSection);
            uint tagCount = tagReader.ReadU32();
            if (tagCount > tagReader.Remaining / 2) throw new TranslationException("invalid tag count");
            for (uint i = 0; i < tagCount; i++)
            {
                if (tagReader.ReadByte() != 0) throw new TranslationException("unsupported tag attribute");
                uint index = tagReader.ReadU32();
                if (index >= signaturesByType.Count || signaturesByType[(int)index].Results.Length != 0)
                    throw new TranslationException("invalid tag type");
                tags.Add(signaturesByType[(int)index]);
            }
            tagReader.Finish();
        }

        var globalDefinitions = new List<WasmGlobal>();
        var globalFunctionReferences = new HashSet<uint>();
        if (sections.TryGetValue(6, out byte[]? globalSection))
        {
            var globals = new WasmReader(globalSection);
            uint globalsCount = globals.ReadU32();
            if (globalsCount > globals.Remaining / 4) throw new TranslationException("invalid global count");
            for (uint i = 0; i < globalsCount; i++)
            {
                byte type = globals.ReadByte();
                byte mutable = globals.ReadByte();
                if (type is not (I32 or I64 or FuncRef) || mutable > 1)
                    throw new TranslationException("unsupported global type");
                byte opcode = globals.ReadByte();
                BigInteger value;
                if (type == FuncRef && opcode == 0xd0)
                {
                    if (globals.ReadSigned(33) != -16)
                        throw new TranslationException("unsupported global reference type");
                    value = 0;
                }
                else if (type == FuncRef && opcode == 0xd2)
                {
                    uint function = globals.ReadU32();
                    if (function >= functionCount)
                        throw new TranslationException("global function index out of bounds");
                    globalFunctionReferences.Add(function);
                    value = (ulong)function + 1;
                }
                else
                {
                    if (type == FuncRef || opcode != (type == I32 ? 0x41 : 0x42))
                        throw new TranslationException("unsupported global initializer");
                    int bits = type == I32 ? 32 : 64;
                    value = globals.ReadSigned(bits);
                    if (value.Sign < 0) value += BigInteger.One << bits;
                }
                globalDefinitions.Add(new(type, mutable == 1, value));
                if (globals.ReadByte() != 0x0b) throw new TranslationException("invalid global initializer");
            }
            globals.Finish();
        }

        var exports = new WasmReader(sections[7]);
        var functionExports = new Dictionary<string, uint>();
        var names = new HashSet<string>();
        uint exportCount = exports.ReadU32();
        for (uint i = 0; i < exportCount; i++)
        {
            string name = exports.ReadName();
            byte kind = exports.ReadByte();
            uint index = exports.ReadU32();
            if (!names.Add(name)) throw new TranslationException("duplicate export name");
            if (kind == 0 && index < functionCount) functionExports.Add(name, index);
            else if (!(kind == 1 && index < tableCount) &&
                     !(kind == 2 && index < memories) && !(kind == 3 && index < globalDefinitions.Count) &&
                     !(kind == 4 && index < tags.Count))
                throw new TranslationException("unsupported export");
        }
        exports.Finish();
        if (selectedExport is null)
        {
            if (functionExports.Count != 1)
                throw new TranslationException("select one exported function using --export");
            selectedExport = functionExports.Keys.Single();
        }
        if (!functionExports.TryGetValue(selectedExport, out uint entry))
            throw new TranslationException($"unknown function export: {selectedExport}");
        var initializers = new List<uint>();
        if (sections.TryGetValue(8, out byte[]? startSection))
        {
            var start = new WasmReader(startSection);
            uint function = start.ReadU32();
            start.Finish();
            if (function >= signatures.Count)
                throw new TranslationException("start function index out of bounds");
            FunctionType startType = signatures[(int)function];
            if (startType.Parameters.Length != 0 || startType.Results.Length != 0)
                throw new TranslationException("start function must have type () -> ()");
            initializers.Add(function);
        }
        if (initializeReactor)
        {
            if (!functionExports.TryGetValue("_initialize", out uint function))
                throw new TranslationException("C reactor is missing its initializer");
            FunctionType initializerType = signatures[(int)function];
            if (initializerType.Parameters.Length != 0 || initializerType.Results.Length != 0)
                throw new TranslationException("C reactor initializer must have type () -> ()");
            if (function == entry)
                throw new TranslationException("the reactor initializer cannot be the selected C function");
            initializers.Add(function);
        }

        var tableElements = new SortedDictionary<uint, uint>();
        var declaredFunctions = new HashSet<uint>(functionExports.Values);
        var elementDefinitions = new List<(bool Passive, ulong[] References)>();
        if (sections.TryGetValue(9, out byte[]? elementSection))
        {
            var elements = new WasmReader(elementSection);
            uint segmentCount = elements.ReadU32();
            if (segmentCount > elements.Remaining / 2) throw new TranslationException("invalid element segment count");
            for (uint i = 0; i < segmentCount; i++)
            {
                uint flags = elements.ReadU32();
                if (flags > 7) throw new TranslationException("unsupported element segment flags");
                bool active = flags is 0 or 2 or 4 or 6;
                bool passive = flags is 1 or 5;
                bool expressions = flags >= 4;
                if (flags is 2 or 6 && elements.ReadU32() != 0)
                    throw new TranslationException("table index out of bounds");
                uint offset = 0;
                if (active)
                {
                    if (tableCount == 0) throw new TranslationException("element segment without table");
                    if (elements.ReadByte() != 0x41)
                        throw new TranslationException("unsupported element segment offset");
                    BigInteger signedOffset = elements.ReadSigned(32);
                    if (elements.ReadByte() != 0x0b)
                        throw new TranslationException("invalid element segment offset");
                    offset = (uint)(signedOffset.Sign < 0
                        ? signedOffset + (BigInteger.One << 32) : signedOffset);
                }
                if (flags is 1 or 2 or 3 && elements.ReadByte() != 0)
                    throw new TranslationException("unsupported element kind");
                if (flags is 5 or 6 or 7 && elements.ReadByte() != FuncRef)
                    throw new TranslationException("unsupported element reference type");
                uint count = elements.ReadU32();
                if (active && (ulong)offset + count > tableSize)
                    throw new TranslationException("element segment exceeds initial table");
                if (count > elements.Remaining) throw new TranslationException("invalid element count");
                var references = new ulong[count];
                for (uint j = 0; j < count; j++)
                {
                    uint? function;
                    if (!expressions) function = elements.ReadU32();
                    else
                    {
                        byte opcode = elements.ReadByte();
                        if (opcode == 0xd0)
                        {
                            if (elements.ReadSigned(33) != -16)
                                throw new TranslationException("unsupported null element reference");
                            function = null;
                        }
                        else if (opcode == 0xd2) function = elements.ReadU32();
                        else throw new TranslationException("unsupported element expression");
                        if (elements.ReadByte() != 0x0b)
                            throw new TranslationException("invalid element expression");
                    }
                    if (function is uint functionIndex)
                    {
                        if (functionIndex >= functionCount)
                            throw new TranslationException("element function index out of bounds");
                        declaredFunctions.Add(functionIndex);
                        references[j] = (ulong)functionIndex + 1;
                        if (active) tableElements[offset + j] = functionIndex;
                    }
                    else if (active) tableElements.Remove(offset + j);
                }
                elementDefinitions.Add((passive, passive ? references : []));
            }
            elements.Finish();
        }
        if (globalFunctionReferences.Any(function => !declaredFunctions.Contains(function)))
            throw new TranslationException("undeclared global function reference");

        uint? declaredDataCount = null;
        if (sections.TryGetValue(12, out byte[]? dataCountSection))
        {
            var dataCount = new WasmReader(dataCountSection);
            declaredDataCount = dataCount.ReadU32();
            dataCount.Finish();
        }
        var initializedBytes = new SortedDictionary<uint, byte>();
        var dataSegments = new List<WasmDataSegment>();
        int nextReserved = globalDefinitions.Count + 2 + signatures.Max(s => Math.Max(0, s.Results.Length - 1));
        if (sections.TryGetValue(11, out byte[]? dataSection))
        {
            var data = new WasmReader(dataSection);
            uint segmentCount = data.ReadU32();
            if (segmentCount > data.Remaining / 2) throw new TranslationException("invalid data segment count");
            for (uint i = 0; i < segmentCount; i++)
            {
                uint flags = data.ReadU32();
                if (flags is not (0 or 1 or 2))
                    throw new TranslationException("unsupported data segment flags");
                if (flags == 2 && data.ReadU32() != 0)
                    throw new TranslationException("data segment memory index out of bounds");
                uint offset = 0;
                if (flags != 1)
                {
                    if (memories == 0) throw new TranslationException("data segment without memory");
                    if (data.ReadByte() != 0x41)
                        throw new TranslationException("unsupported data segment offset");
                    var signedOffset = data.ReadSigned(32);
                    if (data.ReadByte() != 0x0b)
                        throw new TranslationException("invalid data segment offset");
                    offset = (uint)(signedOffset.Sign < 0
                        ? signedOffset + (BigInteger.One << 32) : signedOffset);
                }
                byte[] contents = data.ReadBytes(data.ReadU32());
                if (flags != 1)
                {
                    if ((ulong)offset + (uint)contents.Length > (ulong)initialPages * 65536)
                        throw new TranslationException("data segment exceeds initial memory");
                    for (int j = 0; j < contents.Length; j++) initializedBytes[offset + (uint)j] = contents[j];
                }
                ulong flagAddress = GlobalAddress(nextReserved++);
                ulong baseAddress = GlobalAddress(nextReserved);
                byte[] passiveContents = flags == 1 ? contents : [];
                if (passiveContents.Length > int.MaxValue - nextReserved)
                    throw new TranslationException("data exceeds reserved address capacity");
                nextReserved += passiveContents.Length;
                dataSegments.Add(new(flags == 1, passiveContents, flagAddress, baseAddress));
            }
            data.Finish();
        }
        if (declaredDataCount is uint declaredCount && declaredCount != dataSegments.Count)
            throw new TranslationException("data count does not match data segments");
        var elementSegments = new List<WasmElementSegment>();
        foreach (var (passive, references) in elementDefinitions)
        {
            ulong flagAddress = GlobalAddress(nextReserved++);
            ulong baseAddress = GlobalAddress(nextReserved);
            if (references.Length > int.MaxValue - nextReserved)
                throw new TranslationException("element data exceeds reserved address capacity");
            nextReserved += references.Length;
            elementSegments.Add(new(passive, references, flagAddress, baseAddress));
        }

        var activeRuns = new List<(uint Start, List<ulong> Contents)>();
        foreach (var (address, value) in initializedBytes)
        {
            if (activeRuns.Count == 0 ||
                (ulong)activeRuns[^1].Start + (uint)activeRuns[^1].Contents.Count != address)
                activeRuns.Add((address, []));
            activeRuns[^1].Contents.Add(value);
        }
        var code = new WasmReader(sections[10]);
        if (code.ReadU32() != functionCount)
            throw new TranslationException("function and body counts differ");
        var output = new StringBuilder("import Refine.Core.Semantics\n\nnamespace Refine.Generated\n\n");
        for (int i = 0; i < activeRuns.Count; i++)
            AppendConstantArray(output, $"activeData{i}", activeRuns[i].Contents);
        for (int i = 0; i < dataSegments.Count; i++)
            if (dataSegments[i].Contents.Length != 0)
                AppendConstantArray(output, $"passiveData{i}",
                    dataSegments[i].Contents.Select(value => (ulong)value).ToArray());
        for (int i = 0; i < elementSegments.Count; i++)
            if (elementSegments[i].References.Length != 0)
                AppendConstantArray(output, $"passiveElements{i}", elementSegments[i].References);
        for (int i = 0; i < functionCount; i++)
        {
            byte[] body = code.ReadBytes(code.ReadU32());
            var (statement, localCount, fragments) = new BodyTranslator(
                i, body, signatures[i], signatures, signaturesByType, tags, tableCount != 0,
                declaredFunctions, globalDefinitions, dataSegments, declaredDataCount is not null,
                elementSegments, maximumTableSize, memories != 0, maximumPages, assumeInBounds).Translate();
            foreach (string fragment in fragments) output.Append(fragment);
            output.Append($"def translatedFunction{i} : Func 64 := {{\n")
                .Append($"  params := {signatures[i].Parameters.Length}\n")
                .Append($"  locals := {localCount}\n  body := .block ({statement})\n}}\n\n");
        }
        code.Finish();
        if (initializers.Count != 0)
        {
            FunctionType entryType = signatures[(int)entry];
            int parameters = entryType.Parameters.Length;
            string arguments = string.Join(", ", Enumerable.Range(0, parameters).Select(i => $".get {i}"));
            ulong initializedAddress = GlobalAddress(globalDefinitions.Count + 1);
            string invokeInitializers = $".store (.const {initializedAddress}) (.const 1)";
            for (int i = initializers.Count - 1; i >= 0; i--)
                invokeInitializers = $".seq (.call {initializers[i]} []) ({invokeInitializers})";
            string initialize = $".ite (.bin .eq (.load (.const {initializedAddress})) (.const 0)) " +
                $"({invokeInitializers}) (.skip)";
            output.Append($"def initializeModule : Stmt 64 := {initialize}\n\n");
            string invoke = entryType.Results.Length == 0
                ? $".seq (.call {entry} [{arguments}]) (.ret none)"
                : $".seq (.callAssign {parameters} {entry} [{arguments}]) (.ret (some (.get {parameters})))";
            output.Append($"def translatedFunction : Func 64 := {{\n  params := {parameters}\n")
                .Append($"  locals := {(entryType.Results.Length == 0 ? 0 : 1)}\n")
                .Append($"  body := .seq (initializeModule) ({invoke})\n}}\n\n");
        }
        else output.Append("def initializeModule : Stmt 64 := .skip\n\n")
            .Append($"def translatedFunction : Func 64 := translatedFunction{entry}\n\n");
        output.Append("def translatedFunctions : Array (Func 64) := #[");
        for (int i = 0; i < functionCount; i++)
        {
            if (i != 0) output.Append(", ");
            output.Append($"translatedFunction{i}");
        }
        output.Append("]\n\n")
            .Append("def translatedProgram : Program 64 := {\n  funcs := fun index => translatedFunctions[index]?\n}\n\n")
            .Append("def initialMemory (base : BitVec 64 → BitVec 64) : BitVec 64 → BitVec 64 :=\n  fun addr => ");
        for (int i = 0; i < activeRuns.Count; i++)
        {
            var (start, contents) = activeRuns[i];
            output.Append($"if {start} ≤ addr.toNat ∧ addr.toNat < {(ulong)start + (uint)contents.Count} " +
                $"then (activeData{i}[addr.toNat - {start}]?).getD 0 else ");
        }
        for (int i = 0; i < globalDefinitions.Count; i++)
            output.Append($"if addr = {GlobalAddress(i)} then {globalDefinitions[i].InitialValue} else ");
        for (int i = 0; i < dataSegments.Count; i++)
        {
            WasmDataSegment segment = dataSegments[i];
            output.Append($"if addr = {segment.FlagAddress} then {(segment.Passive ? 1 : 0)} else ");
            if (segment.Contents.Length != 0)
                output.Append($"if addr.toNat ≤ {segment.BaseAddress} ∧ " +
                    $"{segment.BaseAddress} - addr.toNat < {segment.Contents.Length} " +
                    $"then (passiveData{i}[{segment.BaseAddress} - addr.toNat]?).getD 0 else ");
        }
        for (int i = 0; i < elementSegments.Count; i++)
        {
            WasmElementSegment segment = elementSegments[i];
            output.Append($"if addr = {segment.FlagAddress} then {(segment.Passive ? 1 : 0)} else ");
            if (segment.References.Length != 0)
                output.Append($"if addr.toNat ≤ {segment.BaseAddress} ∧ " +
                    $"{segment.BaseAddress} - addr.toNat < {segment.References.Length} " +
                    $"then (passiveElements{i}[{segment.BaseAddress} - addr.toNat]?).getD 0 else ");
        }
        if (tableCount != 0)
        {
            output.Append($"if addr = {TableSizeAddress} then {tableSize} else ");
            foreach (var (slot, function) in tableElements)
                output.Append($"if addr = {TableAddress + slot} then {(ulong)function + 1} else ");
            output.Append($"if addr.toNat ≥ {TableAddress} ∧ addr.toNat < {TableSizeAddress} then 0 else ");
        }
        if (initializers.Count != 0)
            output.Append($"if addr = {GlobalAddress(globalDefinitions.Count + 1)} then 0 else ");
        if (memories != 0)
        {
            output.Append($"if addr = {GlobalAddress(globalDefinitions.Count)} then {initialPages} else ");
            output.Append($"if addr.toNat ≥ {(ulong)initialPages * 65536} ∧ " +
                "addr.toNat < 4294967296 then 0 else ");
        }
        output.Append("base addr\n\n");
        if (tableCount != 0)
        {
            output.Append($"def functionTableSize (state : State 64) : Nat := (state.mem {TableSizeAddress}).toNat\n\n")
                .Append("def functionTableGet (state : State 64) (index : Nat) : Option (Option Nat) :=\n")
                .Append($"  if index < functionTableSize state then\n" +
                    $"    let value := (state.mem (BitVec.ofNat 64 ({TableAddress} + index))).toNat\n" +
                    $"    if value ≤ {functionCount} then some (if value = 0 then none else some (value - 1)) else none\n" +
                    "  else none\n\n")
                .Append("def functionTableSet (state : State 64) (index : Nat) " +
                    "(reference : Option Nat) : Option (State 64) :=\n")
                .Append("  let value := (reference.map (fun function => function + 1)).getD 0\n")
                .Append($"  if index < functionTableSize state ∧ value ≤ {functionCount} then\n")
                .Append($"    some {{ state with mem := fun addr => if addr = BitVec.ofNat 64 ({TableAddress} + index) " +
                    "then BitVec.ofNat 64 value else state.mem addr }\n")
                .Append("  else none\n\n");
        }
        output.Append($"def translatedResultCount : Nat := {signatures[(int)entry].Results.Length}\n\n")
            .Append("def translatedResultTail (state : State 64) : List (BitVec 64) := [");
        for (int i = 1; i < signatures[(int)entry].Results.Length; i++)
        {
            if (i > 1) output.Append(", ");
            output.Append($"state.mem {ResultAddress(globalDefinitions.Count, i - 1)}");
        }
        output.Append("]\n\n").Append(ProofTemplate).Append("\nend Refine.Generated\n");
        return output.ToString();
    }

    internal static ulong GlobalAddress(int index) => ulong.MaxValue - (ulong)index;
    internal static ulong ResultAddress(int globalCount, int index) => GlobalAddress(globalCount + 2 + index);
    internal const ulong TableAddress = 1UL << 63;
    internal const ulong TableSizeAddress = TableAddress + (1UL << 32);

    private static void AppendConstantArray(StringBuilder output, string name, IReadOnlyList<ulong> values)
    {
        output.Append($"def {name} : Array (BitVec 64) := ");
        if (values.All(value => value == values[0]))
            output.Append($"Array.replicate {values.Count} {values[0]}");
        else
            output.Append("#[").Append(string.Join(", ", values)).Append(']');
        output.Append("\n\n");
    }

    private const string ProofTemplate = """
        -- Proof template (unfinished):
        -- 1. Add `import Mathlib.Analysis.Asymptotics.Basic` at the top of this file.
        -- 2. Remove the `/-` and `-/` lines surrounding the template.
        -- 3. Replace each `sorry` with your own definition or proof.
        -- `n` is an input-size measure you choose; it is not inferred automatically.
        -- `sorry` admits an unfinished definition or proof, even if Lean accepts it.
        /-
        -- Describe which initial states are valid inputs of size n.
        def inputValid (n : Nat) (initial : State 64) : Prop := by
          sorry

        -- Describe what result and final state are correct for the initial input.
        def outputCorrect (n : Nat) (initial : State 64)
            (result : Option (BitVec 64)) (final : State 64) : Prop := by
          sorry

        -- Give a proposed upper bound for the modeled cost.
        def costBound (n : Nat) : Nat := by
          sorry

        -- Choose the growth function to compare against, such as n or n * log n.
        def complexity (n : Nat) : ℝ := by
          sorry

        theorem translated_terminates (n : Nat) (initial : State 64)
            (hInput : inputValid n initial) :
            ∃ result final cost,
              Exec (baseModel 64) translatedProgram translatedFunction.body initial
                (.returned result final) cost := by
          sorry

        theorem translated_correct (n : Nat) (initial final : State 64)
            (result : Option (BitVec 64)) (cost : Nat)
            (hInput : inputValid n initial)
            (hExec : Exec (baseModel 64) translatedProgram translatedFunction.body initial
              (.returned result final) cost) :
            outputCorrect n initial result final := by
          sorry

        theorem translated_cost_bound (n : Nat) (initial final : State 64)
            (result : Option (BitVec 64)) (cost : Nat)
            (hInput : inputValid n initial)
            (hExec : Exec (baseModel 64) translatedProgram translatedFunction.body initial
              (.returned result final) cost) :
            cost ≤ costBound n := by
          sorry

        theorem translated_bigO :
            Asymptotics.IsBigO Filter.atTop
              (fun n : Nat => (costBound n : ℝ)) complexity := by
          sorry
        -/
        """;
}
