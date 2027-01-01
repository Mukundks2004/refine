"""Check the proof experiment and the clean rewrite's C acceptance fixtures."""

import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
LEAN_FILE = ROOT / "Refine" / "Experiments" / "Feasibility.lean"
C_FILE = ROOT / "examples" / "c" / "feasibility.c"
TARGET_FLAGS = [
    "-target", "wasm32-freestanding", "-std=c17", "-fsigned-char",
    "-fno-fast-math", "-ffp-contract=off",
]
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

ABI_CHECK = r"""
#define LAYOUT(T, S, A) _Static_assert(sizeof(T) == S && _Alignof(T) == A, #T)
LAYOUT(_Bool, 1, 1);
LAYOUT(char, 1, 1);
LAYOUT(short, 2, 2);
LAYOUT(int, 4, 4);
LAYOUT(long, 4, 4);
LAYOUT(long long, 8, 8);
LAYOUT(void *, 4, 4);
LAYOUT(double, 8, 8);
_Static_assert(__CHAR_BIT__ == 8 && (char)-1 < 0, "signed eight-bit char");
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little endian");
_Static_assert(__DBL_MANT_DIG__ == 53 && __DBL_MAX_EXP__ == 1024, "binary64");
_Static_assert((signed char)255 == -1 && (int)4294967295ULL == -1,
               "signed narrowing keeps low bits");
_Static_assert((-3 >> 1) == -2 && (-3 / 2) == -1 && (-3 % 2) == -1,
               "signed shift, division, and remainder");
struct LayoutProbe { char a; double b; unsigned c; };
LAYOUT(struct LayoutProbe, 24, 8);
_Static_assert(__builtin_offsetof(struct LayoutProbe, b) == 8 &&
               __builtin_offsetof(struct LayoutProbe, c) == 16, "field padding");
"""

NODE_CHECK = r"""
const fs = require("fs");
const moduleBytes = fs.readFileSync(process.argv[1]);
const module = new WebAssembly.Module(moduleBytes);
if (WebAssembly.Module.imports(module).length !== 0) {
    throw new Error("The C fixture unexpectedly requires host imports");
}
const cases = JSON.parse(fs.readFileSync(0, "utf8"));
for (const test of cases) {
    const exports = new WebAssembly.Instance(module).exports;
    if (test.memory) {
        const types = {i32: Int32Array, u32: Uint32Array, f64: Float64Array};
        const view = region => new types[region.type](
            exports.memory.buffer, region.address, region.input.length);
        for (const region of test.memory) view(region).set(region.input);
        const args = test.wasm_args.map(value => typeof value === "string" ? BigInt(value) : value);
        const returned = exports[test.entry](...args);
        if (Object.hasOwn(test, "returned") &&
            (typeof returned === "bigint" ? String(returned) : returned) !== test.returned)
            throw new Error(JSON.stringify({test, returned: String(returned)}));
        for (const region of test.memory) {
            const actual = Array.from(view(region));
            if (JSON.stringify(actual) !== JSON.stringify(region.output))
                throw new Error(JSON.stringify({test, region, actual}));
        }
        continue;
    }
    const array = test.signed64 ? BigInt64Array : test.binary64 ? BigUint64Array : Uint32Array;
    const wide = test.signed64 || test.binary64;
    const view = () => new array(exports.memory.buffer, 16, test.input.length);
    view().set(wide ? test.input.map(BigInt) : test.input);
    const args = (test.args ?? []).map(value => typeof value === "string" ? BigInt(value) : value);
    const returned = exports[test.entry](16, BigInt(test.input.length), ...args);
    if (Object.hasOwn(test, "returned") &&
        (typeof returned === "bigint" ? String(returned) : returned) !== test.returned) {
        throw new Error(JSON.stringify({test, returned: String(returned)}));
    }
    const actual = wide ? Array.from(view(), String) : Array.from(view());
    if (JSON.stringify(actual) !== JSON.stringify(test.output)) {
        throw new Error(JSON.stringify({test, actual}));
    }
}
console.log(`Matched ${cases.length} C/DSL executions`);
"""


class FeasibilityTests(unittest.TestCase):
    def test_reusable_core_proofs_and_reference_agreement(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Requires Lean and Lake")
        built = subprocess.run(
            [lake, "build", "Refine", "Refine.HighLevel.Examples",
             "Refine.Experiments.Feasibility"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=240,
        )
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        checked = subprocess.run(
            [lake, "env", "lean", "-DrelaxedAutoImplicit=false",
             str(ROOT / "Refine" / "HighLevel" / "Tests.lean")],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=240,
        )
        output = checked.stdout + checked.stderr
        self.assertEqual(checked.returncode, 0, output)
        self.assertNotIn("sorryAx", output)
        self.assertNotIn("declaration uses `sorry`", output)
        theorems = [
            "Index.eval_le_upper", "runRange_cost_le", "run_cost_le_budget",
            "complexity_of_budget", "Examples.bubbleSort_complexity",
            "Examples.prefixSum_complexity",
        ]
        for theorem in theorems:
            name = "'Refine.HighLevel." + theorem + "' "
            line = next((line for line in output.splitlines() if line.startswith(name)), "")
            self.assertTrue(line, output)
            report = re.search(r"depends on axioms: \[([^\]]*)\]", line)
            if report:
                axioms = set(report[1].split(", ")) if report[1] else set()
                self.assertLessEqual(axioms, STANDARD_AXIOMS, output)
            else:
                self.assertIn("does not depend on any axioms", line)
        self.assertIn("Matched 254 reusable/reference executions including costs", output)
        print("Reusable core: both complexity proofs, six axiom audits, "
              "cost/loop checks, and 254 exact reference comparisons passed")

    def test_proofs_and_c_execution_agree(self):
        lean = shutil.which("lean")
        node = shutil.which("node")
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not (lean and node and zig):
            self.skipTest("Requires Lean, Node.js, and Zig (PATH or REFINE_ZIG)")

        checked = subprocess.run(
            [lean, "-DrelaxedAutoImplicit=false", "--run", str(LEAN_FILE)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=180,
        )
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertNotIn("sorryAx", checked.stdout + checked.stderr)
        self.assertNotIn("declaration uses `sorry`", checked.stdout + checked.stderr)

        cases = []
        for line in checked.stdout.splitlines():
            if line.startswith("CASE|"):
                _, name, values, output, cost = line.split("|")
                cases.append(
                    {
                        "name": name,
                        "entry": "feasibility_" + name,
                        "input": json.loads(values),
                        "output": json.loads(output),
                        "cost": int(cost),
                    }
                )
        self.assertTrue(cases, checked.stdout)
        self.assertEqual({case["name"] for case in cases}, {"bubble_sort", "prefix_sum"})

        with tempfile.TemporaryDirectory(prefix="refine-feasibility-") as directory:
            wasm = Path(directory) / "examples.wasm"
            compiled = subprocess.run(
                [
                    zig,
                    "cc",
                    *TARGET_FLAGS,
                    "-O2",
                    "-nostdlib",
                    "-Wl,--no-entry",
                    "-Wl,--export=feasibility_bubble_sort",
                    "-Wl,--export=feasibility_prefix_sum",
                    str(C_FILE),
                    "-o",
                    str(wasm),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=60,
            )
            self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            compared = subprocess.run(
                [node, "-e", NODE_CHECK, str(wasm)],
                input=json.dumps(cases),
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=60,
            )
            self.assertEqual(compared.returncode, 0, compared.stdout + compared.stderr)
            print(compared.stdout.strip())

    def test_acceptance_fixtures_and_target(self):
        node = shutil.which("node")
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not (node and zig):
            self.skipTest("Requires Node.js and Zig (PATH or REFINE_ZIG)")

        version = subprocess.run(
            [zig, "version"], capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(version.returncode, 0, version.stderr)
        self.assertEqual(version.stdout.strip(), "0.17.1", "Use the pinned Zig target")

        def prefix_sum(values):
            return [value & 0xFFFFFFFF for value in itertools.accumulate(values)]

        fixtures = {
            "bubble_sort": sorted,
            "prefix_sum": prefix_sum,
            "increment_all": lambda values: [(value + 1) & 0xFFFFFFFF for value in values],
        }
        inputs = [
            list(values)
            for length in range(5)
            for values in itertools.product((0, 1, 2), repeat=length)
        ] + [
            [5, 1, 4, 2, 8], [0xFFFFFFFF, 256, 1, 256], [0xFFFFFFFF, 1, 2],
            [0xFFFFFFFF, 0xFFFFFFFF], [0, 0, 0, 0, 0], list(range(9, 0, -1)),
        ]
        sources = set()
        entries = []
        cases = []
        for name, expected in fixtures.items():
            path = C_FILE.parent / (name + ".refine.json")
            metadata = json.loads(path.read_text(encoding="utf-8"))
            sources.add(path.parent / metadata["source"])
            entries.append(metadata["entry"])
            for values in inputs:
                cases.append({
                    "entry": metadata["entry"], "input": values, "output": expected(values),
                })

        with tempfile.TemporaryDirectory(prefix="refine-acceptance-") as directory:
            wasm = Path(directory) / "acceptance.wasm"
            compiled = subprocess.run(
                [
                    zig, "cc", *TARGET_FLAGS, "-O2", "-Wall", "-Wextra", "-Werror",
                    "-nostdlib", "-Wl,--no-entry",
                    *("-Wl,--export=" + entry for entry in entries),
                    *(str(source) for source in sorted(sources)),
                    "-x", "c", "-", "-o", str(wasm),
                ],
                input=ABI_CHECK, cwd=ROOT, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            compared = subprocess.run(
                [node, "-e", NODE_CHECK, str(wasm)], input=json.dumps(cases),
                capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(compared.returncode, 0, compared.stdout + compared.stderr)
            print(f"Checked target ABI and {len(cases)} C acceptance executions")


if __name__ == "__main__":
    unittest.main()
