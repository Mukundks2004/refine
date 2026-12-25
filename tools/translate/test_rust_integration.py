import shutil
import subprocess
import tempfile
import unittest
import os
import json
import sys
from pathlib import Path

from test_translate import (TRANSLATOR, TranslationError, module, module_with_indirect_calls, section,
                            module_with_large_data,
                            module_with_initializers, module_with_multi_results,
                            module_with_mutable_table, module_with_passive_data, module_with_start,
                            module_with_reference_global, module_with_table_bulk,
                            module_with_typed_blocks, translate, u32)


ROOT = Path(__file__).resolve().parents[2]
EXAMPLES = Path(__file__).parent / "examples"


class RustIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not all(shutil.which(tool) for tool in ("lake", "lean")):
            raise unittest.SkipTest("Lean toolchain is required")
        command = (
            "import json, os; "
            "print(json.dumps({k: os.environ[k] for k in "
            "('LEAN_PATH', 'LEAN_SRC_PATH', 'PATH', 'LD_LIBRARY_PATH', "
            "'DYLD_LIBRARY_PATH') if k in os.environ}))"
        )
        result = subprocess.run(
            ["lake", "env", sys.executable, "-c", command], cwd=ROOT,
            capture_output=True, text=True, timeout=180, check=True,
        )
        cls.lean_env = os.environ.copy()
        cls.lean_env.update(json.loads(result.stdout))

    def check_lean_file(self, lean):
        result = subprocess.run(
            ["lean", str(lean)], cwd=ROOT, env=self.lean_env,
            capture_output=True, text=True, timeout=180, check=False,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def check_lean(self, wasm, lean, a, b, expected):
        generated = translate(wasm.read_bytes())
        lean.write_text(
            "import Refine.Core.Semantics\n" + generated + f"""
open Refine

def input : State 64 :=
  {{ locals := fun i => if i = 0 then {a} else if i = 1 then {b} else 0
    mem := Generated.initialMemory (fun _ => 0) }}

def observed : Option Nat :=
  match run (baseModel 64) Generated.translatedProgram 50
      Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observed == some {expected}
""",
            encoding="utf-8",
        )
        self.check_lean_file(lean)

    def check_rust_wasm(self, example, a, b, expected):
        if not all(shutil.which(tool) for tool in ("rustc", "rustup", "lake")):
            self.skipTest("Rust and Lean toolchains are required")
        installed = subprocess.run(
            ["rustup", "target", "list", "--installed"],
            capture_output=True, text=True, check=True,
        )
        if "wasm32-unknown-unknown" not in installed.stdout.splitlines():
            self.skipTest("Rust wasm32-unknown-unknown target is not installed")
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "add.wasm"
            lean = Path(directory) / "Generated.lean"
            subprocess.run(
                ["rustc", "--target", "wasm32-unknown-unknown", "--edition", "2021",
                 "--crate-type", "cdylib", "-C", "opt-level=1", "-C", "panic=abort",
                 str(EXAMPLES / example), "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            self.check_lean(wasm, lean, a, b, expected)

    def test_rust_i64_add(self):
        self.check_rust_wasm("add.rs", 5, 7, 12)

    def test_many_functions(self):
        count = 1100
        body = b"\x00\x41\x07\x0b"
        wasm = (
            b"\0asm\x01\0\0\0"
            + section(1, b"\x01\x60\x00\x01\x7f")
            + section(3, u32(count) + b"\x00" * count)
            + section(7, b"\x01\x03run\x00" + u32(count - 1))
            + section(10, u32(count) + (u32(len(body)) + body) * count)
        )
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "ManyFunctions.lean"
            lean.write_text(translate(wasm) + """
open Refine

#guard (Generated.translatedProgram.funcs 1099).isSome
#guard (Generated.translatedProgram.funcs 1100).isNone

#guard (match run (baseModel 64) Generated.translatedProgram 50
    Generated.translatedFunction.body
    { locals := fun _ => 0, mem := Generated.initialMemory (fun _ => 0) } with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 7
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_many_indirect_call_targets(self):
        count = 600
        main = b"\x00\x41\x00\x11\x00\x00\x0b"
        callee = b"\x00\x41\x07\x0b"
        source = (
            b"\0asm\x01\0\0\0"
            + section(1, b"\x01\x60\x00\x01\x7f")
            + section(3, u32(count) + b"\x00" * count)
            + section(4, b"\x01\x70\x00\x01")
            + section(7, b"\x01\x03run\x00\x00")
            + section(9, b"\x01\x00\x41\x00\x0b\x01" + u32(count - 1))
            + section(10, u32(count) + u32(len(main)) + main
                      + (u32(len(callee)) + callee) * (count - 1))
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "indirect.wasm"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                script = ("const fs=require('fs'); const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                          "console.log(new WebAssembly.Instance(m).exports.run());")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(result.stdout.strip(), "7")
            lean = Path(directory) / "Indirect.lean"
            lean.write_text(translate(source) + """
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 100
    Generated.translatedFunction.body
    { locals := fun _ => 0, mem := Generated.initialMemory (fun _ => 0) } with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 7
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_long_straight_line_function(self):
        body = b"\x00" + b"\x41\x01\x1a" * 1300 + b"\x41\x07\x0b"
        wasm = (
            b"\0asm\x01\0\0\0"
            + section(1, b"\x01\x60\x00\x01\x7f")
            + section(3, b"\x01\x00")
            + section(7, b"\x01\x03run\x00\x00")
            + section(10, b"\x01" + u32(len(body)) + body)
        )
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "LongFunction.lean"
            lean.write_text(translate(wasm) + """
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 50
    Generated.translatedFunction.body
    { locals := fun _ => 0, mem := Generated.initialMemory (fun _ => 0) } with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 7
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_scalar_integer_opcode_matrix(self):
        node = shutil.which("node")
        if not node:
            self.skipTest("Node is required for Wasm differential testing")
        i32, i64 = 0x7f, 0x7e
        instructions = (
            [(op, i32, 1, i32) for op in (0x45, 0x67, 0x68, 0x69)]
            + [(op, i64, 1, i32 if op == 0x50 else i64) for op in (0x50, 0x79, 0x7a, 0x7b)]
            + [(op, i32, 2, i32) for op in (*range(0x46, 0x50), *range(0x6a, 0x79))]
            + [(op, i64, 2, i32 if op < 0x5b else i64)
               for op in (*range(0x51, 0x5b), *range(0x7c, 0x8b))]
            + [(0xa7, i64, 1, i32), (0xac, i32, 1, i64), (0xad, i32, 1, i64)]
            + [(op, i32 if op < 0xc2 else i64, 1, i32 if op < 0xc2 else i64)
               for op in range(0xc0, 0xc5)]
        )
        script = """
const fs = require('fs');
const specs = JSON.parse(process.argv[2]);
const m = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
const exports = new WebAssembly.Instance(m).exports;
const results = specs.map(({name, bits, cases}) => cases.map(args => {
  const values = args.map(value => bits === 64
    ? BigInt.asIntN(64, BigInt(value)) : Number(value) | 0);
  try {
    const result = exports[name](...values);
    return typeof result === 'bigint'
      ? BigInt.asUintN(64, result).toString() : String(result >>> 0);
  } catch (error) {
    if (error instanceof WebAssembly.RuntimeError) return 'trap';
    throw error;
  }
}));
console.log(JSON.stringify(results));
"""
        with tempfile.TemporaryDirectory() as directory:
            for start in range(0, len(instructions), 16):
                group = instructions[start:start + 16]
                types = []
                type_indices = []
                bodies = []
                specs = []
                exports = bytearray(u32(len(group)))
                for index, (opcode, value_type, arity, result_type) in enumerate(group):
                    signature = (value_type, arity, result_type)
                    if signature not in types:
                        types.append(signature)
                    type_indices.append(types.index(signature))
                    body = b"\x00" + b"".join(bytes((0x20, arg)) for arg in range(arity))
                    bodies.append(body + bytes((opcode, 0x0b)))
                    name = f"f{index}"
                    exports += u32(len(name)) + name.encode("ascii") + b"\x00" + u32(index)
                    bits = 32 if value_type == i32 else 64
                    maximum = (1 << bits) - 1
                    minimum_signed = 1 << (bits - 1)
                    cases = ([["0"], [str(minimum_signed)], [str(maximum)]] if arity == 1
                             else [["0", "0"], [str(minimum_signed), str(maximum)],
                                   [str(maximum), "3"], ["1", "0"]])
                    specs.append({"name": name, "bits": bits, "cases": cases})
                type_section = u32(len(types)) + b"".join(
                    b"\x60" + u32(arity) + bytes([value_type] * arity) + b"\x01" + bytes([result_type])
                    for value_type, arity, result_type in types)
                source = (
                    b"\0asm\x01\0\0\0" + section(1, type_section)
                    + section(3, u32(len(group)) + b"".join(u32(i) for i in type_indices))
                    + section(7, bytes(exports))
                    + section(10, u32(len(group)) + b"".join(u32(len(body)) + body for body in bodies))
                )
                wasm = Path(directory) / f"ops{start}.wasm"
                wasm.write_bytes(source)
                result = subprocess.run([node, "-e", script, str(wasm), json.dumps(specs)], cwd=ROOT,
                                        capture_output=True, text=True, check=True, timeout=60)
                expected = json.loads(result.stdout)
                lean = Path(directory) / f"Ops{start}.lean"
                checks = []
                for index, (spec, results) in enumerate(zip(specs, expected)):
                    for args, result in zip(spec["cases"], results):
                        a = args[0]
                        b = args[1] if len(args) == 2 else "0"
                        value = "some none" if result == "trap" else f"some (some {result})"
                        checks.append(f"#guard observe {index} {a} {b} == {value}")
                lean.write_text(translate(source, export="f0") + """
open Refine

def observe (index : Nat) (a b : BitVec 64) : Option (Option Nat) :=
  let input : State 64 :=
    { locals := fun i => if i = 0 then a else b, mem := fun _ => 0 }
  match Generated.translatedProgram.funcs index with
  | none => none
  | some f =>
    match run (baseModel 64) Generated.translatedProgram 1000 f.body input with
    | some (.returned (some v) _, _) => some (some v.toNat)
    | some (.trapped _, _) => some none
    | _ => none

""" + "\n".join(checks) + "\n", encoding="utf-8")
                self.check_lean_file(lean)

    def test_integer_memory_opcode_matrix(self):
        node = shutil.which("node")
        if not node:
            self.skipTest("Node is required for Wasm differential testing")
        i32, i64 = 0x7f, 0x7e
        loads = [(0x28, i32), (0x29, i64), (0x2c, i32), (0x2d, i32),
                 (0x2e, i32), (0x2f, i32), (0x30, i64), (0x31, i64),
                 (0x32, i64), (0x33, i64), (0x34, i64), (0x35, i64)]
        stores = [(0x36, i32), (0x37, i64), (0x3a, i32), (0x3b, i32),
                  (0x3c, i64), (0x3d, i64), (0x3e, i64)]
        instructions = [(op, typ, False) for op, typ in loads] + [(op, typ, True) for op, typ in stores]
        types = []
        type_indices = []
        bodies = []
        exports = bytearray(u32(len(instructions) + 1))
        specs = []
        for index, (opcode, value_type, store) in enumerate(instructions):
            signature = ((i32, value_type) if store else (i32,), i32 if store else value_type)
            if signature not in types:
                types.append(signature)
            type_indices.append(types.index(signature))
            body = b"\x00\x20\x00" + (b"\x20\x01" if store else b"")
            body += bytes((opcode, 0, 3)) + (b"\x41\x00" if store else b"") + b"\x0b"
            bodies.append(body)
            name = f"f{index}"
            exports += u32(len(name)) + name.encode("ascii") + b"\x00" + u32(index)
            specs.append({"name": name, "bits": 32 if value_type == i32 else 64, "store": store})
        exports += b"\x06memory\x02\x00"
        type_section = u32(len(types)) + b"".join(
            b"\x60" + u32(len(params)) + bytes(params) + b"\x01" + bytes([result])
            for params, result in types)
        source = (
            b"\0asm\x01\0\0\0" + section(1, type_section)
            + section(3, u32(len(instructions)) + b"".join(u32(i) for i in type_indices))
            + section(5, b"\x01\x00\x01") + section(7, bytes(exports))
            + section(10, u32(len(bodies)) + b"".join(u32(len(body)) + body for body in bodies))
        )
        script = """
const fs = require('fs');
const specs = JSON.parse(process.argv[2]);
const m = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
const bytes = [128, 254, 1, 128, 255, 17, 200, 254];
const results = specs.map(({name, bits, store}) => [100, 65535].map(ptr => {
  const instance = new WebAssembly.Instance(m);
  const memory = new Uint8Array(instance.exports.memory.buffer);
  memory.set(bytes, 103);
  const value = bits === 64 ? BigInt.asIntN(64, 0xfedcba9876543210n) : 0x76543210;
  try {
    const result = store ? instance.exports[name](ptr, value) : instance.exports[name](ptr);
    const integer = typeof result === 'bigint'
      ? BigInt.asUintN(64, result).toString() : String(result >>> 0);
    return [integer, Array.from(memory.slice(103, 111))];
  } catch (error) {
    if (error instanceof WebAssembly.RuntimeError) return 'trap';
    throw error;
  }
}));
console.log(JSON.stringify(results));
"""
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "memory-ops.wasm"
            wasm.write_bytes(source)
            result = subprocess.run([node, "-e", script, str(wasm), json.dumps(specs)], cwd=ROOT,
                                    capture_output=True, text=True, timeout=60, check=True)
            expected = json.loads(result.stdout)
            checks = []
            for index, results in enumerate(expected):
                for ptr, result in zip((100, 65535), results):
                    if result == "trap":
                        value = "some none"
                    else:
                        integer, memory = result
                        value = f"some (some ({integer}, [{', '.join(map(str, memory))}]))"
                    checks.append(f"#guard observe {index} {ptr} == {value}")
            lean = Path(directory) / "MemoryOps.lean"
            lean.write_text(translate(source, export="f0") + """
open Refine

def observe (index : Nat) (ptr : BitVec 64) : Option (Option (Nat × List Nat)) :=
  let bytes : Array (BitVec 64) := #[128, 254, 1, 128, 255, 17, 200, 254]
  let input : State 64 :=
    { locals := fun i => if i = 0 then ptr else 18364758544493064720
      mem := Generated.initialMemory (fun addr =>
        if 103 ≤ addr.toNat ∧ addr.toNat < 111 then (bytes[addr.toNat - 103]?).getD 0 else 0) }
  match Generated.translatedProgram.funcs index with
  | none => none
  | some f =>
    match run (baseModel 64) Generated.translatedProgram 200 f.body input with
    | some (.returned (some v) state, _) =>
        some (some (v.toNat, (List.range 8).map fun i => (state.mem (BitVec.ofNat 64 (103 + i))).toNat))
    | some (.trapped _, _) => some none
    | _ => none

""" + "\n".join(checks) + "\n", encoding="utf-8")
            self.check_lean_file(lean)

    def test_large_nonuniform_static_data(self):
        contents = bytes(range(256)) * 20
        body = b"\x00\x20\x00\x2d\x00\x00\x0b"
        source = (
            b"\0asm\x01\0\0\0"
            + section(1, b"\x01\x60\x01\x7f\x01\x7f")
            + section(3, b"\x01\x00")
            + section(5, b"\x01\x00\x01")
            + section(7, b"\x01\x03run\x00\x00")
            + section(10, b"\x01" + u32(len(body)) + body)
            + section(11, b"\x01\x00\x41\x00\x0b" + u32(len(contents)) + contents)
        )
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "LargeData.lean"
            lean.write_text(translate(source) + """
open Refine

def observe (index : BitVec 64) : Option Nat :=
  let input : State 64 :=
    { locals := fun _ => index, mem := Generated.initialMemory (fun _ => 0) }
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe 0 == some 0
#guard observe 255 == some 255
#guard observe 4095 == some 255
#guard observe 5119 == some 255
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_direct_rust_cli(self):
        if not all(shutil.which(tool) for tool in ("rustc", "rustup")):
            self.skipTest("Rust toolchain is required")
        installed = subprocess.run(["rustup", "target", "list", "--installed"],
                                   capture_output=True, text=True, check=True)
        if "wasm32-unknown-unknown" not in installed.stdout.splitlines():
            self.skipTest("Rust wasm32-unknown-unknown target is not installed")
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Generated.lean"
            subprocess.run(
                ["dotnet", str(TRANSLATOR), "--rust", "--export", "add",
                 str(EXAMPLES / "add.rs"), str(lean)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = lean.read_text(encoding="utf-8")
            lean.write_text(generated + """
open Refine

def input : State 64 :=
  { locals := fun i => if i = 0 then 5 else 7
    mem := Generated.initialMemory (fun _ => 0) }

#guard (match run (baseModel 64) Generated.translatedProgram 50
    Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 12
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_rust_i32_wraparound(self):
        self.check_rust_wasm("add_i32.rs", 4294967295, 1, 0)

    def test_rust_i32_signed_comparison(self):
        self.check_rust_wasm("less_i32.rs", 4294967295, 1, 1)

    def test_c_i32_wraparound(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig or not shutil.which("lake"):
            self.skipTest("set REFINE_ZIG to a Zig compiler and install Lean")
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "add.wasm"
            lean = Path(directory) / "Generated.lean"
            subprocess.run(
                [zig, "cc", "-target", "wasm32-freestanding", "-O1", "-nostdlib",
                 "-Wl,--no-entry", "-Wl,--export=add", str(EXAMPLES / "add.c"),
                 "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            self.check_lean(wasm, lean, 4294967295, 1, 0)

    def test_c_function_call(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig or not shutil.which("lake"):
            self.skipTest("set REFINE_ZIG to a Zig compiler and install Lean")
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "call.wasm"
            lean = Path(directory) / "Generated.lean"
            subprocess.run(
                [zig, "cc", "-target", "wasm32-freestanding", "-Oz", "-nostdlib",
                 "-Wl,--no-entry", "-Wl,--export=add_double", str(EXAMPLES / "call.c"),
                 "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            self.check_lean(wasm, lean, 5, 7, 17)

    def test_c_multiple_source_files(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            main = Path(directory) / "main.c"
            helper = Path(directory) / "helper.c"
            lean = Path(directory) / "Linked.lean"
            main.write_text("extern int twice(int); int run(int x) { return twice(x) + 1; }\n",
                            encoding="utf-8")
            helper.write_text("int twice(int x) { return x * 2; }\n", encoding="utf-8")
            result = subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--export", "run", "--zig", zig,
                 str(main), str(helper), str(lean)],
                cwd=ROOT, capture_output=True, text=True, timeout=120, check=False,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            lean.write_text(lean.read_text(encoding="utf-8") + """
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction.body
    { locals := fun _ => 7, mem := Generated.initialMemory (fun _ => 0) } with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 15
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_setjmp_longjmp(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "setjmp.c"
            lean = Path(directory) / "Setjmp.lean"
            source.write_text("""
#include <setjmp.h>

static jmp_buf state;

__attribute__((noinline)) static void jump(int value) {
    longjmp(state, value);
}

int run(int value) {
    int result = setjmp(state);
    if (!result)
        jump(value);
    return result + 40;
}
""", encoding="utf-8")
            result = subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--export", "run", "--zig", zig,
                 str(source), str(lean)],
                cwd=ROOT, capture_output=True, text=True, timeout=120, check=False,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            node = shutil.which("node")
            if node:
                tag = Path(directory) / "tag.s"
                wasm = Path(directory) / "setjmp.wasm"
                tag.write_text(".globl __c_longjmp\n.tagtype __c_longjmp i32\n__c_longjmp:\n",
                               encoding="ascii")
                subprocess.run(
                    [zig, "cc", "-target", "wasm32-wasi", "-mexec-model=reactor", "-Oz",
                     "-mexception-handling", "-mllvm", "-wasm-enable-sjlj", "-Wl,--export=run",
                     str(source), str(tag), "-lc", "-o", str(wasm)],
                    cwd=ROOT, capture_output=True, text=True, timeout=120, check=True,
                )
                script = ("const fs=require('fs'); const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                          "console.log(JSON.stringify([0,2].map(n=>{const i=new WebAssembly.Instance(m);"
                          "i.exports._initialize(); return i.exports.run(n);})));")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(json.loads(result.stdout), [41, 42])
            lean.write_text(lean.read_text(encoding="utf-8") + """
open Refine

def observe (n : BitVec 64) : Option Nat :=
  let input : State 64 :=
    { locals := fun _ => n, mem := Generated.initialMemory (fun _ => 0) }
  match run (baseModel 64) Generated.translatedProgram 2000
      Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe 0 == some 41
#guard observe 2 == some 42
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_wasm_exception_handlers(self):
        body = (b"\x00\x06\x7f"
                b"\x20\x00\x45\x04\x40\x41\x05\x08\x00\x0b"
                b"\x20\x00\x41\x01\x46\x04\x40\x41\x09\x08\x01\x0b"
                b"\x41\x07\x08\x02"
                b"\x07\x00\x41\x01\x6a"
                b"\x07\x01\x41\x02\x6a"
                b"\x07\x01\x41\x03\x6a"
                b"\x19\x41\xe3\x00\x0b\x0b")
        source = (
            b"\0asm\x01\0\0\0"
            + section(1, b"\x02\x60\x01\x7f\x01\x7f\x60\x01\x7f\x00")
            + section(3, b"\x01\x00")
            + section(13, b"\x03\x00\x01\x00\x01\x00\x01")
            + section(7, b"\x01\x03run\x00\x00")
            + section(10, b"\x01" + u32(len(body)) + body)
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "exception.wasm"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                script = ("const fs=require('fs'); const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                          "const f=new WebAssembly.Instance(m).exports.run;"
                          "console.log(JSON.stringify([f(0),f(1),f(2)]));")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(json.loads(result.stdout), [6, 11, 99])
            lean = Path(directory) / "Exception.lean"
            lean.write_text(translate(source) + """
open Refine

def observe (n : BitVec 64) : Option Nat :=
  let input : State 64 := { locals := fun _ => n, mem := fun _ => 0 }
  match run (baseModel 64) Generated.translatedProgram 200
      Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe 0 == some 6
#guard observe 1 == some 11
#guard observe 2 == some 99
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_wasm_rethrow_from_nested_catch(self):
        source = bytes.fromhex(
            "0061736d0100000001090260017f006000017f030201010d03010000"
            "0707010372756e00000a1b011900067f067f4105080019024009010b"
            "41000b070041016a0b0b"
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "rethrow.wasm"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                script = ("const fs=require('fs'); const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                          "console.log(new WebAssembly.Instance(m).exports.run());")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(result.stdout.strip(), "6")
            lean = Path(directory) / "Rethrow.lean"
            lean.write_text(translate(source) + """
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction.body
    { locals := fun _ => 0, mem := fun _ => 0 } with
  | some (.returned (some v) state, _) => some (v.toNat, state.caughtExceptions.length)
  | _ => none) == some (6, 0)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_wasm_exception_delegation(self):
        source = bytes.fromhex(
            "0061736d0100000001090260017f006000017f030201010d03010000"
            "0707010372756e00000a1d011b00067f067f067f4105080018010700"
            "1a41e3000b070041016a0b0b"
        )
        with tempfile.TemporaryDirectory() as directory:
            for depth, expected in ((0, 99), (1, 6)):
                wasm_bytes = source.replace(b"\x18\x01\x07", bytes((0x18, depth, 0x07)))
                wasm = Path(directory) / f"delegate{depth}.wasm"
                wasm.write_bytes(wasm_bytes)
                node = shutil.which("node")
                if node:
                    script = ("const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                              "console.log(new WebAssembly.Instance(m).exports.run());")
                    result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                            capture_output=True, text=True, check=True)
                    self.assertEqual(int(result.stdout), expected)
                lean = Path(directory) / f"Delegate{depth}.lean"
                lean.write_text(translate(wasm_bytes) + f"""
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction.body
    {{ locals := fun _ => 0, mem := fun _ => 0 }} with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some {expected}
""", encoding="utf-8")
                self.check_lean_file(lean)

    def test_wasm_rethrow_outer_catch(self):
        source = bytes.fromhex(
            "0061736d0100000001090260017f006000017f030201010d050200000000"
            "0707010372756e00000a22012000067f067f4105080007001a067f41090801"
            "07011a09010b0b070041016a0b0b"
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "outer-rethrow.wasm"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                script = ("const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                          "console.log(new WebAssembly.Instance(m).exports.run());")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(result.stdout.strip(), "6")
            lean = Path(directory) / "OuterRethrow.lean"
            lean.write_text(translate(source) + """
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction.body
    { locals := fun _ => 0, mem := fun _ => 0 } with
  | some (.returned (some v) state, _) => some (v.toNat, state.caughtExceptions.length)
  | _ => none) == some (6, 0)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_wasm_delegation_crosses_function_boundary(self):
        source = bytes.fromhex(
            "0061736d0100000001090260017f006000017f03030201010d03010000"
            "0707010372756e00010a19020a00067f4105080018000b0c00067f"
            "1000070041016a0b0b"
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "delegate-call.wasm"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                script = ("const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                          "console.log(new WebAssembly.Instance(m).exports.run());")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(result.stdout.strip(), "6")
            lean = Path(directory) / "DelegateCall.lean"
            lean.write_text(translate(source) + """
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction.body
    { locals := fun _ => 0, mem := fun _ => 0 } with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 6
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_ref_func_for_exported_function(self):
        source = bytes.fromhex(
            "0061736d01000000010802600000600001700303020001070b"
            "02016600000367657400010a090202000b0400d2000b"
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "reference.wasm"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                script = ("const fs=require('fs');const i=new WebAssembly.Instance("
                          "new WebAssembly.Module(fs.readFileSync(process.argv[1])));"
                          "console.log(i.exports.get()===i.exports.f);")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(result.stdout.strip(), "true")
            lean = Path(directory) / "Reference.lean"
            lean.write_text(translate(source, export="get") + """
open Refine

#guard (match run (baseModel 64) Generated.translatedProgram 50
    Generated.translatedFunction.body
    { locals := fun _ => 0, mem := fun _ => 0 } with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 1
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_libc_allocator(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "allocate.c"
            wasm = Path(directory) / "allocate.wasm"
            lean = Path(directory) / "Allocate.lean"
            source.write_text("""
#include <stdlib.h>
static void *volatile saved;
unsigned allocate(unsigned n) {
    unsigned *p = malloc(n * sizeof(*p));
    if (!p) return 0;
    saved = p;
    p[0] = n;
    unsigned result = p[0];
    free(p);
    return result;
}
""", encoding="utf-8")
            subprocess.run(
                [zig, "cc", "-target", "wasm32-wasi", "-mexec-model=reactor", "-Oz",
                 str(source), "-Wl,--export=allocate", "-lc", "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  instance.exports._initialize();
  console.log(instance.exports.allocate(4) >>> 0);
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.strip(), "4")
            subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--zig", zig, "--export",
                 "allocate", str(source), str(lean)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = lean.read_text(encoding="utf-8")
            lean.write_text(generated + """
open Refine
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def input : State 64 :=
  { locals := fun i => if i = 0 then 4 else 0
    mem := Generated.initialMemory (fun _ => 0) }
#guard (match run (baseModel 64) Generated.translatedProgram 5000
    Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 4
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_reactor_initializes_once(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "initializer.c"
            lean = Path(directory) / "Initializer.lean"
            source.write_text("""
static unsigned count;
__attribute__((constructor)) static void initialize(void) { count += 10; }
unsigned next(void) { return ++count; }
""", encoding="utf-8")
            subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--zig", zig, "--export",
                 "next", str(source), str(lean)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = lean.read_text(encoding="utf-8")
            lean.write_text(generated + """
open Refine
def input : State 64 :=
  { locals := fun _ => 0, mem := Generated.initialMemory (fun _ => 0) }
def observed : Option (Nat × Nat) := do
  let (.returned (some first) state, _) ←
    run (baseModel 64) Generated.translatedProgram 500
      Generated.translatedFunction.body input | none
  let (.returned (some second) _, _) ←
    run (baseModel 64) Generated.translatedProgram 500
      Generated.translatedFunction.body state | none
  return (first.toNat, second.toNat)
#guard observed == some (11, 12)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_calloc_and_realloc(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "resize.c"
            lean = Path(directory) / "Resize.lean"
            source.write_text("""
#include <stdlib.h>
static void *volatile saved;
unsigned resize(unsigned value) {
    unsigned *p = calloc(4, sizeof(*p));
    if (!p) return 1;
    saved = p;
    if (p[3] != 0) return 2;
    p[0] = value;
    unsigned *q = realloc(p, 8 * sizeof(*p));
    if (!q) { free(p); return 3; }
    saved = q;
    unsigned result = q[0] + q[3];
    free(q);
    return result;
}
""", encoding="utf-8")
            subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--zig", zig, "--export",
                 "resize", str(source), str(lean)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = lean.read_text(encoding="utf-8")
            lean.write_text(generated + """
open Refine
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def input : State 64 :=
  { locals := fun i => if i = 0 then 42 else 0
    mem := Generated.initialMemory (fun _ => 0) }
#guard (match run (baseModel 64) Generated.translatedProgram 10000
    Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 42
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_wide_integer_runtime_helper(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "wide.c"
            wasm = Path(directory) / "wide.wasm"
            lean = Path(directory) / "Wide.lean"
            source.write_text("""
unsigned long long divide(unsigned long long hi, unsigned long long lo,
                          unsigned long long divisor) {
    unsigned __int128 value = ((unsigned __int128)hi << 64) | lo;
    return (unsigned long long)(value / divisor);
}
""", encoding="utf-8")
            subprocess.run(
                [zig, "cc", "-target", "wasm32-wasi", "-mexec-model=reactor", "-Oz",
                 str(source), "-Wl,--export=divide", "-lc", "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  instance.exports._initialize();
  console.log(String(instance.exports.divide(0n, 100n, 7n)));
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.strip(), "14")
            subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--zig", zig, "--export",
                 "divide", str(source), str(lean)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = lean.read_text(encoding="utf-8")
            lean.write_text(generated + """
open Refine
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def input : State 64 :=
  { locals := fun i => if i = 0 then 0 else if i = 1 then 100 else 7
    mem := Generated.initialMemory (fun _ => 0) }
#guard (match run (baseModel 64) Generated.translatedProgram 10000
    Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 14
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_indirect_calls_and_traps(self):
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "indirect.wasm"
            lean = Path(directory) / "Generated.lean"
            wasm.write_bytes(module_with_indirect_calls())
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  for (const index of [1, 2, 0, 3, 5, 4294967295]) {
    try { console.log(instance.exports.main(7, index) >>> 0); }
    catch (error) {
      if (!(error instanceof WebAssembly.RuntimeError)) throw error;
      console.log('trap');
    }
  }
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["8", "14", "trap", "trap", "trap", "trap"])
            lean.write_text(translate(wasm.read_bytes()) + """
open Refine

def input (index : BitVec 64) : State 64 :=
  { locals := fun i => if i = 0 then 7 else if i = 1 then index else 0
    mem := Generated.initialMemory (fun _ => 0) }

def observed (index : BitVec 64) : Option Nat :=
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body (input index) with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observed 1 == some 8
#guard observed 2 == some 14
#guard observed 0 == none
#guard observed 3 == none
#guard observed 5 == none
#guard observed 4294967295 == none
#guard (match run (baseModel 64) Generated.translatedProgram 100
    Generated.translatedFunction.body (input 3) with
  | some (.trapped _, _) => true
  | _ => false)
#guard (run (baseModel 64) Generated.translatedProgram 0
    Generated.translatedFunction.body (input 3)).isNone
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_typed_blocks_and_loop_parameters(self):
        examples = {
            "Block": module_with_typed_blocks(
                b"\x00\x20\x00\x20\x01\x02\x01\x0c\x00\x0b\x6b\x0b"),
            "Loop": module_with_typed_blocks(
                b"\x01\x02\x7f\x02\x02\x20\x00\x20\x01\x03\x01"
                b"\x20\x02\x45\x0d\x01\x21\x03\x21\x04\x20\x03\x20\x04"
                b"\x20\x02\x41\x01\x6b\x21\x02\x0c\x00\x0b\x0b\x6b\x0b"),
            "If": module_with_typed_blocks(
                b"\x00\x20\x00\x20\x01\x04\x03\x41\x01\x6a\x0b\x0b"),
        }
        with tempfile.TemporaryDirectory() as directory:
            paths = []
            declarations = []
            for name, source in examples.items():
                wasm = Path(directory) / f"{name}.wasm"
                wasm.write_bytes(source)
                paths.append(str(wasm))
                generated = translate(source)
                generated = generated.replace("namespace Refine.Generated", f"namespace Refine.{name}")
                generated = generated.replace("end Refine.Generated", f"end Refine.{name}")
                if declarations:
                    generated = generated.replace("import Refine.Core.Semantics\n\n", "", 1)
                declarations.append(generated)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const [block, loop, iff] = process.argv.slice(1).map(path =>
  new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports.run);
console.log(block(9,4,0) >>> 0);
console.log(loop(9,4,0) >>> 0, loop(9,4,1) >>> 0, loop(9,4,2) >>> 0);
console.log(iff(9,0,0) >>> 0, iff(9,1,0) >>> 0);
"""
                result = subprocess.run(
                    [node, "-e", javascript, *paths], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["5", "5 4294967291 5", "9 10"])
            lean = Path(directory) / "TypedBlocks.lean"
            lean.write_text("\n".join(declarations) + """
open Refine
def observe (p : Program 64) (f : Func 64) (a b c : BitVec 64) : Option Nat :=
  let state : State 64 :=
    { locals := fun i => if i = 0 then a else if i = 1 then b else c
      mem := fun _ => 0 }
  match run (baseModel 64) p 500 f.body state with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none
#guard observe Block.translatedProgram Block.translatedFunction 9 4 0 == some 5
#guard observe Loop.translatedProgram Loop.translatedFunction 9 4 0 == some 5
#guard observe Loop.translatedProgram Loop.translatedFunction 9 4 1 == some 4294967291
#guard observe Loop.translatedProgram Loop.translatedFunction 9 4 2 == some 5
#guard observe If.translatedProgram If.translatedFunction 9 0 0 == some 9
#guard observe If.translatedProgram If.translatedFunction 9 1 0 == some 10
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_unreachable_stack_polymorphism(self):
        source = module(
            b"\x00\x20\x00\x0f\x6a\x1a\x1b\x1a\x42\x02\x1a\x41\x2a\x0b",
            params=1, value_type=0x7f,
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "dead.wasm"
            lean = Path(directory) / "Dead.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const m = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
console.log(new WebAssembly.Instance(m).exports.add(7));
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.strip(), "7")
            self.check_lean(wasm, lean, 7, 0, 7)

    def test_multi_result_calls_and_exports(self):
        examples = {"Direct": module_with_multi_results(),
                    "Indirect": module_with_multi_results(indirect=True),
                    "Multi": module_with_multi_results()}
        with tempfile.TemporaryDirectory() as directory:
            paths = []
            declarations = []
            for name, source in examples.items():
                wasm = Path(directory) / f"{name}.wasm"
                wasm.write_bytes(source)
                paths.append(str(wasm))
                generated = translate(source, export="multi" if name == "Multi" else "main")
                generated = generated.replace("namespace Refine.Generated", f"namespace Refine.{name}")
                generated = generated.replace("end Refine.Generated", f"end Refine.{name}")
                if declarations:
                    generated = generated.replace("import Refine.Core.Semantics\n\n", "", 1)
                declarations.append(generated)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
for (const path of process.argv.slice(1)) {
  const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports;
  const values = e.multi(7);
  console.log(e.main(7), values[0], String(values[1]));
}
"""
                result = subprocess.run(
                    [node, "-e", javascript, *paths], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["18 7 2"] * 3)
            lean = Path(directory) / "MultiResult.lean"
            lean.write_text("\n".join(declarations) + """
open Refine
def input (mem : BitVec 64 → BitVec 64) : State 64 := { locals := fun _ => 7, mem := mem }
def observed (p : Program 64) (f : Func 64) (mem : BitVec 64 → BitVec 64) : Option Nat :=
  match run (baseModel 64) p 500 f.body (input mem) with
  | some (.returned (some value) _, _) => some value.toNat
  | _ => none
#guard observed Direct.translatedProgram Direct.translatedFunction (Direct.initialMemory (fun _ => 0)) == some 18
#guard observed Indirect.translatedProgram Indirect.translatedFunction (Indirect.initialMemory (fun _ => 0)) == some 18
#guard (match run (baseModel 64) Multi.translatedProgram 500
    Multi.translatedFunction.body (input (Multi.initialMemory (fun _ => 0))) with
  | some (.returned (some value) state, _) =>
      some (value.toNat, Multi.translatedResultTail state |>.map BitVec.toNat)
  | _ => none) == some (7, [2])
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_module_start_executes_once(self):
        source = module_with_start()
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "start.wasm"
            lean = Path(directory) / "Start.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
console.log(e.run(), e.run());
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.strip(), "6 6")
            lean.write_text(translate(source) + """
open Refine
def input : State 64 :=
  { locals := fun _ => 0, mem := Generated.initialMemory (fun _ => 0) }
def observed : Option (Nat × Nat) := do
  let (.returned (some first) state, _) ←
    run (baseModel 64) Generated.translatedProgram 200
      Generated.translatedFunction.body input | none
  let (.returned (some second) _, _) ←
    run (baseModel 64) Generated.translatedProgram 200
      Generated.translatedFunction.body state | none
  return (first.toNat, second.toNat)
#guard observed == some (6, 6)
#guard (match run (baseModel 64) Generated.translatedProgram 100
    Generated.initializeModule input with
  | some (.normal state, _) => some (state.mem 18446744073709551615).toNat
  | _ => none) == some 6
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_passive_data_init_and_drop(self):
        source = module_with_passive_data()
        init = translate(source, export="init").replace("namespace Refine.Generated", "namespace Refine.Init")
        init = init.replace("end Refine.Generated", "end Refine.Init")
        drop = translate(source, export="drop").replace("namespace Refine.Generated", "namespace Refine.Drop")
        drop = drop.replace("end Refine.Generated", "end Refine.Drop")
        drop = drop.replace("import Refine.Core.Semantics\n\n", "", 1)
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "data.wasm"
            lean = Path(directory) / "Data.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
function run(dest, src, len) {
  try { return String(e.init(dest, src, len)); }
  catch (error) {
    if (!(error instanceof WebAssembly.RuntimeError)) throw error;
    return 'trap';
  }
}
console.log(run(100, 1, 2), new Uint8Array(e.memory.buffer)[100], new Uint8Array(e.memory.buffer)[101]);
console.log(run(100, 2, 2), run(65535, 0, 2), run(65536, 3, 0));
e.drop();
console.log(run(100, 0, 1), run(65536, 0, 0), run(0, 1, 0));
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["1 66 67", "trap trap 1", "trap 1 trap"])
            lean.write_text(init + "\n" + drop + """
open Refine
def input (dest src len : BitVec 64) : State 64 :=
  { locals := fun i => if i = 0 then dest else if i = 1 then src else len
    mem := Init.initialMemory (fun _ => 0) }
def observed (dest src len : BitVec 64) : Option (Nat × Nat × Nat) :=
  match run (baseModel 64) Init.translatedProgram 500
      Init.translatedFunction.body (input dest src len) with
  | some (.returned (some value) state, _) =>
      some (value.toNat, (state.mem 100).toNat, (state.mem 101).toNat)
  | _ => none
#guard observed 100 1 2 == some (1, 66, 67)
#guard (observed 100 2 2).isNone
#guard (observed 65535 0 2).isNone
#guard observed 65536 3 0 == some (1, 0, 0)
def afterDrop (dest src len : BitVec 64) : Option Nat := do
  let (.returned _ state, _) ← run (baseModel 64) Init.translatedProgram 500
    Drop.translatedFunction.body (input 0 0 0) | none
  let state := { state with locals := fun i => if i = 0 then dest else if i = 1 then src else len }
  let (.returned (some value) _, _) ← run (baseModel 64) Init.translatedProgram 500
    Init.translatedFunction.body state | none
  return value.toNat
#guard (afterDrop 100 0 1).isNone
#guard afterDrop 65536 0 0 == some 1
#guard (afterDrop 0 1 0).isNone
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_mutable_function_table(self):
        source = module_with_mutable_table()
        declarations = []
        for name, export in (("Main", "main"), ("Set", "set"),
                             ("Clear", "clear"), ("IsNull", "isNull")):
            generated = translate(source, export=export)
            generated = generated.replace("namespace Refine.Generated", f"namespace Refine.{name}")
            generated = generated.replace("end Refine.Generated", f"end Refine.{name}")
            if declarations:
                generated = generated.replace("import Refine.Core.Semantics\n\n", "", 1)
            declarations.append(generated)
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "table.wasm"
            lean = Path(directory) / "Table.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
console.log(e.main(0), e.isNull(0), e.isNull(1));
e.set(0);
console.log(e.main(0));
e.clear(0);
console.log(e.isNull(0));
for (const invoke of [() => e.main(0), () => e.set(2)]) {
  try { invoke(); console.log('unexpected'); }
  catch (error) {
    if (!(error instanceof WebAssembly.RuntimeError)) throw error;
    console.log('trap');
  }
}
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["8 0 1", "14", "1", "trap", "trap"])
            lean.write_text("\n".join(declarations) + """
open Refine
def input : State 64 :=
  { locals := fun _ => 0, mem := Main.initialMemory (fun _ => 0) }
def observed : Option (Nat × Nat × Nat) := do
  let (.returned (some first) s1, _) ←
    run (baseModel 64) Main.translatedProgram 500 Main.translatedFunction.body input | none
  let (.returned _ s2, _) ←
    run (baseModel 64) Main.translatedProgram 500 Set.translatedFunction.body s1 | none
  let (.returned (some second) s3, _) ←
    run (baseModel 64) Main.translatedProgram 500 Main.translatedFunction.body s2 | none
  let (.returned _ s4, _) ←
    run (baseModel 64) Main.translatedProgram 500 Clear.translatedFunction.body s3 | none
  let (.returned (some isNull) _, _) ←
    run (baseModel 64) Main.translatedProgram 500 IsNull.translatedFunction.body s4 | none
  return (first.toNat, second.toNat, isNull.toNat)
#guard observed == some (8, 14, 1)
#guard (match run (baseModel 64) Main.translatedProgram 500
    Set.translatedFunction.body { input with locals := fun _ => 2 } with
  | some (.trapped _, _) => true
  | _ => false)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_bulk_table_operations(self):
        source = module_with_table_bulk()
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "table-bulk.wasm"
            lean = Path(directory) / "TableBulk.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
e.init();
console.log(e.call(0), e.call(1), e.size());
e.copy(1,0,1);
console.log(e.call(1), e.grow(2), e.size(), e.call(3));
console.log(e.grow(1) >>> 0, e.size());
e.fill(1,2);
console.log(e.null(1), e.null(2));
e.drop();
for (const invoke of [() => e.call(1), () => e.init(), () => e.copy(5,0,0)]) {
  try { invoke(); console.log('unexpected'); }
  catch (error) {
    if (!(error instanceof WebAssembly.RuntimeError)) throw error;
    console.log('trap');
  }
}
console.log(e.copy(4,4,0));
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(),
                                 ["11 22 2", "11 2 4 22", "4294967295 4",
                                  "1 1", "trap", "trap", "trap", "0"])
            lean.write_text(translate(source, export="call") + """
open Refine
def input : State 64 :=
  { locals := fun _ => 0, mem := Generated.initialMemory (fun _ => 0) }
def args (state : State 64) (a b c : BitVec 64) : State 64 :=
  { state with locals := fun i => if i = 0 then a else if i = 1 then b else c }
def observed : Option (List Nat) := do
  let (.returned _ s1, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction3.body input | none
  let (.returned (some a) s2, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction0.body (args s1 0 0 0) | none
  let (.returned (some b) s3, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction0.body (args s2 1 0 0) | none
  let (.returned _ s4, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction7.body (args s3 1 0 1) | none
  let (.returned (some c) s5, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction0.body (args s4 1 0 0) | none
  let (.returned (some old) s6, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction5.body (args s5 2 0 0) | none
  let (.returned (some size) s7, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction6.body s6 | none
  let (.returned (some last) s8, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction0.body (args s7 3 0 0) | none
  let (.returned (some failed) s9, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction5.body (args s8 1 0 0) | none
  let (.returned _ s10, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction8.body (args s9 1 2 0) | none
  let (.returned (some empty) s11, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction9.body (args s10 1 0 0) | none
  let (.returned _ s12, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction4.body s11 | none
  let (result, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction3.body s12
  let trapped := match result with | .trapped _ => 1 | _ => 0
  return [a.toNat, b.toNat, c.toNat, old.toNat, size.toNat,
    last.toNat, failed.toNat, empty.toNat, trapped]
#guard observed == some [11, 22, 11, 2, 4, 22, 4294967295, 1, 1]
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_function_reference_global(self):
        source = module_with_reference_global()
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "global.wasm"
            lean = Path(directory) / "GlobalRef.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
console.log(e.check(), e.clear(), e.check());
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.strip(), "0 0 1")
            lean.write_text(translate(source, export="check") + """
open Refine
def input : State 64 :=
  { locals := fun _ => 0, mem := Generated.initialMemory (fun _ => 0) }
def observed : Option (Nat × Nat) := do
  let (.returned (some first) s1, _) ← run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction0.body input | none
  let (.returned _ s2, _) ← run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction2.body s1 | none
  let (.returned (some second) _, _) ← run (baseModel 64) Generated.translatedProgram 200
    Generated.translatedFunction0.body s2 | none
  return (first.toNat, second.toNat)
#guard observed == some (0, 1)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_exported_function_table(self):
        source = module_with_mutable_table(export_table=True)
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "export-table.wasm"
            lean = Path(directory) / "ExportTable.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
e.table.set(1, e.twice);
console.log(e.main(1), e.table.length);
e.table.set(1, null);
console.log(e.isNull(1));
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["14 2", "1"])
            lean.write_text(translate(source, export="main") + """
open Refine
def input : State 64 :=
  { locals := fun _ => 1, mem := Generated.initialMemory (fun _ => 0) }
def observed : Option (Nat × Nat × Nat) := do
  let state ← Generated.functionTableSet input 1 (some 2)
  let some reference ← Generated.functionTableGet state 1 | none
  let (.returned (some value) state, _) ← run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction.body state | none
  let state ← Generated.functionTableSet state 1 none
  let nullValue ← Generated.functionTableGet state 1
  return (value.toNat, reference, if nullValue.isNone then 1 else 0)
#guard observed == some (14, 2, 1)
#guard (Generated.functionTableSet input 2 (some 2)).isNone
#guard (Generated.functionTableSet input 1 (some 6)).isNone
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_large_static_data_initialization(self):
        source = module_with_large_data()
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "LargeData.lean"
            lean.write_text(translate(source) + """
open Refine
set_option maxHeartbeats 0
def memory := Generated.initialMemory (fun _ => 0)
#guard (memory 0).toNat == 120
#guard (memory 100000).toNat == 120
#guard (memory 100001).toNat == 0
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_function_pointer(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "indirect.c"
            lean = Path(directory) / "Generated.lean"
            source.write_text("""
__attribute__((noinline)) static unsigned add_one(unsigned x) { return x + 1; }
__attribute__((noinline)) static unsigned twice(unsigned x) { return x * 2; }
unsigned apply(unsigned x, unsigned choose) {
    unsigned (*f)(unsigned) = choose ? twice : add_one;
    return f(x);
}
""", encoding="utf-8")
            subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--zig", zig, "--export",
                 "apply", str(source), str(lean)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = lean.read_text(encoding="utf-8")
            self.assertIn(".callAssign", generated)
            lean.write_text(generated + """
open Refine
def input (choice : BitVec 64) : State 64 :=
  { locals := fun i => if i = 0 then 7 else if i = 1 then choice else 0
    mem := Generated.initialMemory (fun _ => 0) }
def observed (choice : BitVec 64) : Option Nat :=
  match run (baseModel 64) Generated.translatedProgram 200
      Generated.translatedFunction.body (input choice) with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none
#guard observed 0 == some 8
#guard observed 1 == some 14
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_struct_array_and_stack(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig or not shutil.which("lake"):
            self.skipTest("set REFINE_ZIG to a Zig compiler and install Lean")
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Generated.lean"
            subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--zig", zig, "--export",
                 "struct_array",
                 str(EXAMPLES / "struct_array.c"), str(lean)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = lean.read_text(encoding="utf-8")
            lean.write_text(generated + """
open Refine

def input (index : BitVec 64) : State 64 :=
  { locals := fun i => if i = 0 then index else 0
    mem := Generated.initialMemory (fun _ => 0) }

def observed (index : BitVec 64) : Option Nat :=
  match run (baseModel 64) Generated.translatedProgram 500
      Generated.translatedFunction.body (input index) with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observed 0 == some 9
#guard observed 1 == some 17
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_dijkstra(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig or not shutil.which("lake"):
            self.skipTest("set REFINE_ZIG to a Zig compiler and install Lean")
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "dijkstra.wasm"
            lean = Path(directory) / "Generated.lean"
            subprocess.run(
                [zig, "cc", "-target", "wasm32-freestanding", "-Oz",
                 "-fno-unroll-loops", "-nostdlib", "-Wl,--no-entry",
                 "-Wl,--export=shortest_path", str(EXAMPLES / "dijkstra.c"),
                 "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  const e = instance.exports;
  const mem = new DataView(e.memory.buffer);
  for (const [address, value] of [[68, 4], [72, 10], [84, 3]])
    mem.setUint32(address, value, true);
  for (const [source, target] of [[0, 2], [2, 0], [1, 1]])
    console.log(e.shortest_path(64, 3, source, target, 128, 160) >>> 0);
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                actual = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(actual.stdout.splitlines(), ["7", "4294967295", "0"])
            generated = translate(wasm.read_bytes())
            lean.write_text(
                generated + """
open Refine

def input (source target : BitVec 64) : State 64 :=
  { locals := fun i =>
      if i = 0 then 64 else if i = 1 then 3 else if i = 2 then source
      else if i = 3 then target else if i = 4 then 128 else if i = 5 then 160 else 0
    mem := Generated.initialMemory (fun a =>
      if a = 68 then 4 else if a = 72 then 10 else if a = 84 then 3 else 0) }

def observed (source target : BitVec 64) : Option Nat :=
  match run (baseModel 64) Generated.translatedProgram 2000
      Generated.translatedFunction.body (input source target) with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observed 0 2 == some 7
#guard observed 2 0 == some 4294967295
#guard observed 1 1 == some 0
""",
                encoding="utf-8",
            )
            self.check_lean_file(lean)

    def test_c_array_sum(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig or not shutil.which("lake"):
            self.skipTest("set REFINE_ZIG to a Zig compiler and install Lean")
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "sum.wasm"
            lean = Path(directory) / "Generated.lean"
            subprocess.run(
                [zig, "cc", "-target", "wasm32-freestanding", "-Oz", "-nostdlib",
                 "-Wl,--no-entry", "-Wl,--export=array_sum",
                 str(ROOT / "examples" / "c" / "sum.c"), "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            generated = translate(wasm.read_bytes())
            lean.write_text(
                "import Refine.Core.Semantics\n" + generated + """
open Refine

def input (n : BitVec 64) : State 64 :=
  { locals := fun i => if i = 0 then 16 else if i = 1 then n else 123
    mem := Generated.initialMemory (fun a =>
      if a = 16 then 3 else if a = 20 then 5 else if a = 24 then 9 else 0) }

def observed (n : BitVec 64) : Option Nat :=
  match run (baseModel 64) Generated.translatedProgram 500
      Generated.translatedFunction.body (input n) with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observed 0 == some 0
#guard observed 1 == some 3
#guard observed 3 == some 17
""",
                encoding="utf-8",
            )
            self.check_lean_file(lean)

    def test_memory_store_and_load(self):
        if not shutil.which("lake"):
            self.skipTest("Lean toolchain is required")
        source = module(
            b"\x00\x20\x00\x20\x01\x36\x02\x01\x20\x00\x28\x02\x01\x0b",
            value_type=0x7f, memory=True,
        )
        generated = translate(source, assume_in_bounds=True)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Generated.lean"
            lean.write_text(
                "import Refine.Core.Semantics\n" + generated + """
open Refine

def input : State 64 :=
  { locals := fun i => if i = 0 then 100 else 305419896
    mem := fun _ => 99 }

def observed : Option (Nat × List Nat) :=
  match run (baseModel 64) Generated.translatedProgram 200
      Generated.translatedFunction.body input with
  | some (.returned (some v) s, _) =>
      some (v.toNat, [(s.mem 100).toNat, (s.mem 101).toNat,
        (s.mem 102).toNat, (s.mem 103).toNat, (s.mem 104).toNat,
        (s.mem 105).toNat])
  | _ => none

#guard observed == some (305419896, [99, 120, 86, 52, 18, 99])
""",
                encoding="utf-8",
            )
            self.check_lean_file(lean)

    def test_checked_memory_bounds_match_wasm(self):
        source = module(b"\x00\x20\x00\x28\x02\x01\x0b",
                        params=1, value_type=0x7f, memory=True)
        source = source.replace(section(7, b"\x01\x03add\x00\x00"),
                                section(7, b"\x02\x03add\x00\x00\x06memory\x02\x00"))
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "bounds.wasm"
            lean = Path(directory) / "Bounds.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  new Uint8Array(instance.exports.memory.buffer)[65535] = 127;
  for (const address of [0, 65531, 65532, 4294967295]) {
    try { console.log(instance.exports.add(address) >>> 0); }
    catch (error) {
      if (!(error instanceof WebAssembly.RuntimeError)) throw error;
      console.log('trap');
    }
  }
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["0", "2130706432", "trap", "trap"])
            lean.write_text(translate(source) + """
open Refine
def input (address : BitVec 64) : State 64 :=
  { locals := fun i => if i = 0 then address else 0
    mem := Generated.initialMemory (fun a => if a = 65535 then 127 else 0) }
def observed (address : BitVec 64) : Option Nat :=
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body (input address) with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none
#guard observed 0 == some 0
#guard observed 65531 == some 2130706432
#guard observed 65532 == none
#guard observed 4294967295 == none
#guard (match run (baseModel 64) Generated.translatedProgram 100
    Generated.translatedFunction.body (input 65532) with
  | some (.trapped _, _) => true
  | _ => false)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_checked_bulk_memory_bounds(self):
        source = module(b"\x00\x20\x00\x20\x01\x20\x02\xfc\x0a\x00\x00"
                        b"\x41\x01\x0b", params=3, value_type=0x7f, memory=True)
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "bulk-bounds.wasm"
            lean = Path(directory) / "BulkBounds.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  for (const args of [[65535,65535,1], [65536,65536,0], [65537,0,0],
                      [65535,0,2], [0,65535,2]]) {
    try { console.log(instance.exports.add(...args)); }
    catch (error) {
      if (!(error instanceof WebAssembly.RuntimeError)) throw error;
      console.log('trap');
    }
  }
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(), ["1", "1", "trap", "trap", "trap"])
            lean.write_text(translate(source) + """
open Refine
def observe (dest source length : BitVec 64) : Option Nat :=
  let input : State 64 :=
    { locals := fun i => if i = 0 then dest else if i = 1 then source else length
      mem := Generated.initialMemory (fun _ => 0) }
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none
#guard observe 65535 65535 1 == some 1
#guard observe 65536 65536 0 == some 1
#guard observe 65537 0 0 == none
#guard observe 65535 0 2 == none
#guard observe 0 65535 2 == none
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_bulk_memory_copy_and_fill(self):
        copy = module(b"\x00\x20\x01\x20\x00\x41\x04\xfc\x0a\x00\x00"
                      b"\x20\x01\x2d\x00\x00\x0b", value_type=0x7f, memory=True)
        fill = module(b"\x00\x20\x00\x20\x01\x41\x03\xfc\x0b\x00"
                      b"\x20\x00\x2d\x00\x00\x0b", value_type=0x7f, memory=True)
        copy_lean = translate(copy, assume_in_bounds=True)
        fill_lean = translate(fill, assume_in_bounds=True)
        copy_lean = copy_lean.replace("namespace Refine.Generated", "namespace Refine.Copy")
        copy_lean = copy_lean.replace("end Refine.Generated", "end Refine.Copy")
        fill_lean = fill_lean.replace("namespace Refine.Generated", "namespace Refine.Fill")
        fill_lean = fill_lean.replace("end Refine.Generated", "end Refine.Fill")
        fill_lean = fill_lean.replace("import Refine.Core.Semantics\n\n", "", 1)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Bulk.lean"
            lean.write_text(copy_lean + "\n" + fill_lean + """
open Refine

def observe (p : Program 64) (f : Func 64) (a b : BitVec 64) : Option (List Nat) :=
  let input : State 64 :=
    { locals := fun i => if i = 0 then a else b
      mem := fun i => if i = 8 then 1 else if i = 9 then 2 else
        if i = 10 then 3 else if i = 11 then 4 else if i = 12 then 5 else 0 }
  match run (baseModel 64) p 200 f.body input with
  | some (.returned (some _) state, _) =>
      some [(state.mem 8).toNat, (state.mem 9).toNat, (state.mem 10).toNat,
        (state.mem 11).toNat, (state.mem 12).toNat]
  | _ => none

#guard observe Copy.translatedProgram Copy.translatedFunction 8 9 == some [1, 1, 2, 3, 4]
#guard observe Copy.translatedProgram Copy.translatedFunction 9 8 == some [2, 3, 4, 5, 5]
#guard observe Fill.translatedProgram Fill.translatedFunction 9 511 == some [1, 255, 255, 255, 5]
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_memory_size(self):
        source = module(b"\x00\x3f\x00\x0b", params=0, value_type=0x7f, memory=True)
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "memory-size.wasm"
            lean = Path(directory) / "Generated.lean"
            wasm.write_bytes(source)
            self.check_lean(wasm, lean, 0, 0, 1)

    def test_memory_growth_and_zero_initialization(self):
        source = module(b"\x00\x20\x00\x40\x00\x0b",
                        params=1, value_type=0x7f, memory=True)
        source = source.replace(section(5, b"\x01\x00\x01"),
                                section(5, b"\x01\x01\x01\x02"))
        source = source.replace(section(7, b"\x01\x03add\x00\x00"),
                                section(7, b"\x02\x03add\x00\x00\x06memory\x02\x00"))
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "grow.wasm"
            lean = Path(directory) / "Grow.lean"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
const bytes = fs.readFileSync(process.argv[1]);
(async () => {
  for (const delta of [0, 1, 2, 4294967295]) {
    const {instance} = await WebAssembly.instantiate(bytes);
    const result = instance.exports.add(delta) >>> 0;
    console.log(result, instance.exports.memory.buffer.byteLength / 65536);
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.splitlines(),
                                 ["1 1", "1 2", "4294967295 1", "4294967295 1"])
            lean.write_text(translate(source) + """
open Refine
def observe (delta : BitVec 64) : Option (Nat × Nat × Nat × Nat) :=
  let input : State 64 :=
    { locals := fun i => if i = 0 then delta else 0
      mem := Generated.initialMemory (fun _ => 99) }
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body input with
  | some (.returned (some v) state, _) =>
      some (v.toNat, (state.mem 18446744073709551615).toNat,
        (state.mem 65535).toNat, (state.mem 65536).toNat)
  | _ => none
#guard observe 0 == some (1, 1, 99, 0)
#guard observe 1 == some (1, 2, 99, 0)
#guard observe 2 == some (4294967295, 1, 99, 0)
#guard observe 4294967295 == some (4294967295, 1, 99, 0)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_growth_resource_failures(self):
        main = b"\x00\x10\x01\x1a\x10\x01\x0b"
        helper = b"\x00\x41\x01\x40\x00\x0b"
        source = (
            b"\0asm\x01\0\0\0"
            + section(1, b"\x01\x60\x00\x01\x7f")
            + section(3, b"\x02\x00\x00")
            + section(5, b"\x01\x01\x01\x03")
            + section(7, b"\x01\x03run\x00\x00")
            + section(10, b"\x02" + u32(len(main)) + main + u32(len(helper)) + helper)
        )
        table = module_with_table_bulk()
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "GrowthFailure.lean"
            first = translate(source).replace("namespace Refine.Generated", "namespace Refine.MemoryGrowth")
            first = first.replace("end Refine.Generated", "end Refine.MemoryGrowth")
            second = translate(table, export="grow").replace("namespace Refine.Generated", "namespace Refine.TableGrowth")
            second = second.replace("end Refine.Generated", "end Refine.TableGrowth")
            second = second.replace("import Refine.Core.Semantics\n\n", "", 1)
            lean.write_text(first + "\n" + second + """
open Refine

def memoryResult : Option (Nat × Nat × Nat) :=
  let input : State 64 :=
    { locals := fun _ => 0
      mem := MemoryGrowth.initialMemory (fun _ => 0)
      resourceAvailable := fun index => index == 1 }
  match run (baseModel 64) MemoryGrowth.translatedProgram 200
      MemoryGrowth.translatedFunction.body input with
  | some (.returned (some v) state, _) =>
      some (v.toNat, (state.mem 18446744073709551615).toNat, state.resourceAttempts)
  | _ => none

def tableResult : Option (Nat × Nat × Nat) :=
  let input : State 64 :=
    { locals := fun _ => 1
      mem := TableGrowth.initialMemory (fun _ => 0)
      resourceAvailable := fun _ => false }
  match run (baseModel 64) TableGrowth.translatedProgram 200
      TableGrowth.translatedFunction.body input with
  | some (.returned (some v) state, _) =>
      some (v.toNat, TableGrowth.functionTableSize state, state.resourceAttempts)
  | _ => none

#guard memoryResult == some (1, 2, 2)
#guard tableResult == some (4294967295, 2, 1)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_growth_enables_access_to_new_page(self):
        source = module(b"\x00\x20\x00\x40\x00\x1a"
                        b"\x41\x80\x80\x04\x2d\x00\x00\x0b",
                        params=1, value_type=0x7f, memory=True)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "GrowAccess.lean"
            lean.write_text(translate(source) + """
open Refine
def observe (delta : BitVec 64) : Option Nat :=
  let input : State 64 :=
    { locals := fun i => if i = 0 then delta else 0
      mem := Generated.initialMemory (fun _ => 99) }
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none
#guard observe 0 == none
#guard observe 1 == some 0
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_c_memory_growth(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig:
            self.skipTest("set REFINE_ZIG to a Zig compiler")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "grow.c"
            wasm = Path(directory) / "grow.wasm"
            lean = Path(directory) / "GrowC.lean"
            source.write_text("""
unsigned grow_and_write(unsigned value) {
    unsigned old_pages = __builtin_wasm_memory_size(0);
    if (__builtin_wasm_memory_grow(0, 1) == (unsigned)-1) return (unsigned)-1;
    volatile unsigned *p = (unsigned *)(old_pages * 65536);
    if (*p != 0) return 123;
    *p = value;
    return *p;
}
""", encoding="utf-8")
            subprocess.run(
                [zig, "cc", "-target", "wasm32-freestanding", "-Oz", "-nostdlib",
                 "-Wl,--no-entry", "-Wl,--export=grow_and_write", str(source),
                 "-o", str(wasm)],
                cwd=ROOT, check=True, capture_output=True, text=True, timeout=120,
            )
            node = shutil.which("node")
            if node:
                javascript = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  console.log(instance.exports.grow_and_write(42) >>> 0);
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                result = subprocess.run(
                    [node, "-e", javascript, str(wasm)], cwd=ROOT,
                    capture_output=True, text=True, timeout=30, check=True,
                )
                self.assertEqual(result.stdout.strip(), "42")
            lean.write_text(translate(wasm.read_bytes(), export="grow_and_write") + """
open Refine
def input : State 64 :=
  { locals := fun i => if i = 0 then 42 else 0
    mem := Generated.initialMemory (fun _ => 99) }
#guard (match run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none) == some 42
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_narrow_signed_load_and_store(self):
        if not shutil.which("lake"):
            self.skipTest("Lean toolchain is required")
        source = module(
            b"\x00\x20\x00\x20\x01\x3a\x00\x00\x20\x00\x2c\x00\x00\x0b",
            value_type=0x7f, memory=True,
        )
        generated = translate(source, assume_in_bounds=True)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Generated.lean"
            lean.write_text(
                generated + """
open Refine

def input : State 64 :=
  { locals := fun i => if i = 0 then 100 else 255
    mem := fun _ => 99 }

def observed : Option (Nat × Nat × Nat) :=
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body input with
  | some (.returned (some v) s, _) =>
      some (v.toNat, (s.mem 100).toNat, (s.mem 101).toNat)
  | _ => none

#guard observed == some (4294967295, 255, 99)
""",
                encoding="utf-8",
            )
            self.check_lean_file(lean)

    def test_integer_division_and_traps(self):
        declarations = []
        for bits, value_type, start in ((32, 0x7f, 0x6d), (64, 0x7e, 0x7f)):
            for index, name in enumerate(("divS", "divU", "remS", "remU")):
                wasm = module(bytes((0, 0x20, 0, 0x20, 1, start + index, 0x0b)),
                              value_type=value_type)
                generated = translate(wasm)
                generated = generated.replace("namespace Refine.Generated",
                                              f"namespace Refine.{name}{bits}")
                generated = generated.replace("end Refine.Generated",
                                              f"end Refine.{name}{bits}")
                if declarations:
                    generated = generated.replace("import Refine.Core.Semantics\n\n", "", 1)
                declarations.append(generated)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Division.lean"
            lean.write_text("\n".join(declarations) + """
open Refine

def observe (p : Program 64) (f : Func 64) (a b : BitVec 64) : Option Nat :=
  let input : State 64 := { locals := fun i => if i = 0 then a else b, mem := fun _ => 0 }
  match run (baseModel 64) p 100 f.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe divS32.translatedProgram divS32.translatedFunction 4294967289 2 == some 4294967293
#guard observe remS32.translatedProgram remS32.translatedFunction 4294967289 2 == some 4294967295
#guard observe divU32.translatedProgram divU32.translatedFunction 4294967295 2 == some 2147483647
#guard observe remU32.translatedProgram remU32.translatedFunction 7 3 == some 1
#guard (observe divS32.translatedProgram divS32.translatedFunction 2147483648 4294967295).isNone
#guard observe remS32.translatedProgram remS32.translatedFunction 2147483648 4294967295 == some 0
#guard (observe divU32.translatedProgram divU32.translatedFunction 5 0).isNone
#guard (observe remS32.translatedProgram remS32.translatedFunction 5 0).isNone
#guard observe divS64.translatedProgram divS64.translatedFunction 18446744073709551609 2 == some 18446744073709551613
#guard observe remS64.translatedProgram remS64.translatedFunction 18446744073709551609 2 == some 18446744073709551615
#guard observe divU64.translatedProgram divU64.translatedFunction 18446744073709551615 2 == some 9223372036854775807
#guard observe remU64.translatedProgram remU64.translatedFunction 7 3 == some 1
#guard (observe divS64.translatedProgram divS64.translatedFunction 9223372036854775808 18446744073709551615).isNone
#guard observe remS64.translatedProgram remS64.translatedFunction 9223372036854775808 18446744073709551615 == some 0
#guard (observe divU64.translatedProgram divU64.translatedFunction 5 0).isNone
#guard (observe remS64.translatedProgram remS64.translatedFunction 5 0).isNone
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_integer_rotations_and_sign_extensions(self):
        declarations = []
        for name, value_type, body in (
            ("rotl32", 0x7f, b"\x00\x20\x00\x20\x01\x77\x0b"),
            ("rotr32", 0x7f, b"\x00\x20\x00\x20\x01\x78\x0b"),
            ("rotl64", 0x7e, b"\x00\x20\x00\x20\x01\x89\x0b"),
            ("rotr64", 0x7e, b"\x00\x20\x00\x20\x01\x8a\x0b"),
            ("extend8", 0x7f, b"\x00\x20\x00\xc0\x0b"),
            ("extend32", 0x7e, b"\x00\x20\x00\xc4\x0b"),
        ):
            generated = translate(module(body, value_type=value_type))
            generated = generated.replace("namespace Refine.Generated", f"namespace Refine.{name}")
            generated = generated.replace("end Refine.Generated", f"end Refine.{name}")
            if declarations:
                generated = generated.replace("import Refine.Core.Semantics\n\n", "", 1)
            declarations.append(generated)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Rotations.lean"
            lean.write_text("\n".join(declarations) + """
open Refine

def observe (p : Program 64) (f : Func 64) (a b : BitVec 64) : Option Nat :=
  let input : State 64 := { locals := fun i => if i = 0 then a else b, mem := fun _ => 0 }
  match run (baseModel 64) p 100 f.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe rotl32.translatedProgram rotl32.translatedFunction 2147483648 1 == some 1
#guard observe rotr32.translatedProgram rotr32.translatedFunction 1 1 == some 2147483648
#guard observe rotl32.translatedProgram rotl32.translatedFunction 17 32 == some 17
#guard observe rotl64.translatedProgram rotl64.translatedFunction 1 63 == some 9223372036854775808
#guard observe rotr64.translatedProgram rotr64.translatedFunction 1 1 == some 9223372036854775808
#guard observe extend8.translatedProgram extend8.translatedFunction 128 0 == some 4294967168
#guard observe extend32.translatedProgram extend32.translatedFunction 2147483648 0 == some 18446744071562067968
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_integer_bit_counts(self):
        declarations = []
        for bits, value_type, start in ((32, 0x7f, 0x67), (64, 0x7e, 0x79)):
            for index, name in enumerate(("clz", "ctz", "popcnt")):
                body = bytes((0, 0x20, 0, start + index, 0x0b))
                generated = translate(module(body, params=1, value_type=value_type))
                generated = generated.replace("namespace Refine.Generated",
                                              f"namespace Refine.{name}{bits}")
                generated = generated.replace("end Refine.Generated",
                                              f"end Refine.{name}{bits}")
                if declarations:
                    generated = generated.replace("import Refine.Core.Semantics\n\n", "", 1)
                declarations.append(generated)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Counts.lean"
            lean.write_text("\n".join(declarations) + """
open Refine

def observe (p : Program 64) (f : Func 64) (a : BitVec 64) : Option Nat :=
  let input : State 64 := { locals := fun _ => a, mem := fun _ => 0 }
  match run (baseModel 64) p 1000 f.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe clz32.translatedProgram clz32.translatedFunction 0 == some 32
#guard observe clz32.translatedProgram clz32.translatedFunction 1 == some 31
#guard observe ctz32.translatedProgram ctz32.translatedFunction 8 == some 3
#guard observe ctz32.translatedProgram ctz32.translatedFunction 0 == some 32
#guard observe popcnt32.translatedProgram popcnt32.translatedFunction 4294967295 == some 32
#guard observe clz64.translatedProgram clz64.translatedFunction 1 == some 63
#guard observe ctz64.translatedProgram ctz64.translatedFunction 9223372036854775808 == some 63
#guard observe popcnt64.translatedProgram popcnt64.translatedFunction 18446744073709551615 == some 64
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_globals_and_initialized_data_persist_across_calls(self):
        wasm = module_with_initializers()
        node = shutil.which("node")
        if node:
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "initialized.wasm"
                path.write_bytes(wasm)
                script = """
const fs = require('fs');
WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance}) => {
  console.log(instance.exports.run());
  console.log(instance.exports.run());
}).catch(error => { console.error(error); process.exitCode = 1; });
"""
                actual = subprocess.run([node, "-e", script, str(path)], cwd=ROOT,
                                        capture_output=True, text=True, timeout=30, check=True)
                self.assertEqual(actual.stdout.splitlines(), ["520", "1035"])
        generated = translate(wasm, assume_in_bounds=True)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Initializers.lean"
            lean.write_text(generated + """
open Refine

def input : State 64 :=
  { locals := fun _ => 0
    mem := Generated.initialMemory (fun _ => 0) }

def twice : Option (Nat × Nat) := do
  let (.returned (some first) state, _) ←
    run (baseModel 64) Generated.translatedProgram 100 Generated.translatedFunction.body input
    | none
  let (.returned (some second) _, _) ←
    run (baseModel 64) Generated.translatedProgram 100 Generated.translatedFunction.body state
    | none
  some (first.toNat, second.toNat)

#guard twice == some (520, 1035)
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_branch_from_if_to_enclosing_block(self):
        if not shutil.which("lake"):
            self.skipTest("Lean toolchain is required")
        source = module(
            b"\x00\x02\x40\x20\x00\x04\x40\x0c\x01\x0b"
            b"\x20\x01\x21\x00\x0b\x20\x00\x0b",
            value_type=0x7f,
        )
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "branch.wasm"
            lean = Path(directory) / "Generated.lean"
            wasm.write_bytes(source)
            self.check_lean(wasm, lean, 1, 7, 1)
            self.check_lean(wasm, lean, 0, 7, 7)

    def test_value_block_conditional_branch(self):
        wasm = module(b"\x00\x02\x7f\x20\x00\x20\x01\x0d\x00\x1a"
                      b"\x41\x05\x0b\x0b", value_type=0x7f)
        generated = translate(wasm)
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "BranchValue.lean"
            lean.write_text(generated + """
open Refine

def observe (a b : BitVec 64) : Option Nat :=
  let input : State 64 := { locals := fun i => if i = 0 then a else b, mem := fun _ => 0 }
  match run (baseModel 64) Generated.translatedProgram 100 Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe 17 1 == some 17
#guard observe 17 0 == some 5
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_if_with_result(self):
        source = module(b"\x00\x20\x00\x04\x7f\x41\x05\x05\x41\x09\x0b\x0b",
                        params=1, value_type=0x7f)
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "if.wasm"
            lean = Path(directory) / "Generated.lean"
            wasm.write_bytes(source)
            self.check_lean(wasm, lean, 1, 0, 5)
            self.check_lean(wasm, lean, 0, 0, 9)

    def test_branch_table_and_function_label(self):
        switch = module(b"\x00\x02\x40\x02\x40\x20\x00\x0e\x01\x00\x01"
                        b"\x0b\x41\x05\x0f\x0b\x41\x09\x0b",
                        params=1, value_type=0x7f)
        function_branch = module(b"\x00\x20\x00\x0c\x00\x0b",
                                 params=1, value_type=0x7f)
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "switch.wasm"
            lean = Path(directory) / "Generated.lean"
            wasm.write_bytes(switch)
            self.check_lean(wasm, lean, 0, 0, 5)
            self.check_lean(wasm, lean, 1, 0, 9)
            wasm.write_bytes(function_branch)
            self.check_lean(wasm, lean, 17, 0, 17)

    def test_large_branch_table(self):
        count = 1300
        body = (b"\x00\x02\x7f\x41\x07\x20\x00\x0e" + u32(count)
                + bytes(i % 2 for i in range(count)) + b"\x01\x0b\x41\x01\x6a\x0b")
        source = (b"\0asm\x01\0\0\0"
                  + section(1, b"\x01\x60\x01\x7f\x01\x7f")
                  + section(3, b"\x01\x00")
                  + section(7, b"\x01\x03run\x00\x00")
                  + section(10, b"\x01" + u32(len(body)) + body))
        with tempfile.TemporaryDirectory() as directory:
            wasm = Path(directory) / "switch.wasm"
            wasm.write_bytes(source)
            node = shutil.which("node")
            if node:
                script = ("const fs=require('fs'); const m=new WebAssembly.Module(fs.readFileSync(process.argv[1]));"
                          "const f=new WebAssembly.Instance(m).exports.run;"
                          "console.log(JSON.stringify([f(0),f(1),f(1298),f(1299),f(1300)]));")
                result = subprocess.run([node, "-e", script, str(wasm)], cwd=ROOT,
                                        capture_output=True, text=True, check=True)
                self.assertEqual(json.loads(result.stdout), [8, 7, 8, 7, 7])
            lean = Path(directory) / "LargeSwitch.lean"
            lean.write_text(translate(source) + """
open Refine

def observe (n : BitVec 64) : Option Nat :=
  let input : State 64 :=
    { locals := fun _ => n, mem := Generated.initialMemory (fun _ => 0) }
  match run (baseModel 64) Generated.translatedProgram 100
      Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard observe 0 == some 8
#guard observe 1 == some 7
#guard observe 1298 == some 8
#guard observe 1299 == some 7
#guard observe 1300 == some 7
""", encoding="utf-8")
            self.check_lean_file(lean)

    def test_execution_proof_templates_typecheck_when_filled(self):
        if not shutil.which("lake"):
            self.skipTest("Lean toolchain is required")
        generated = translate(module(b"\x00\x20\x00\x20\x01\x7c\x0b"))
        start = generated.index("/- Proof template")
        first_theorem = generated.index("theorem translated_terminates", start)
        big_o = generated.index("theorem translated_bigO", first_theorem)
        source = generated[:start] + """
def inputValid (_ : Nat) (_ : State 64) : Prop := True
def outputCorrect (_ : Nat) (_ : State 64) (_ : Option (BitVec 64))
    (_ : State 64) : Prop := True
def costBound (_ : Nat) : Nat := 0

""" + generated[first_theorem:big_o] + "\nend Refine.Generated\n"
        with tempfile.TemporaryDirectory() as directory:
            lean = Path(directory) / "Template.lean"
            lean.write_text(source, encoding="utf-8")
            self.check_lean_file(lean)


if __name__ == "__main__":
    unittest.main()
