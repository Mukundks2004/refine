"""Check the bounded DSL experiment's proofs and compare its executions to C."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
LEAN_FILE = ROOT / "Refine" / "Experiments" / "Feasibility.lean"
C_FILE = ROOT / "examples" / "c" / "feasibility.c"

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
    const values = new Uint32Array(exports.memory.buffer, 16, test.input.length);
    values.set(test.input);
    exports["feasibility_" + test.name](16, BigInt(test.input.length));
    const actual = Array.from(values);
    if (JSON.stringify(actual) !== JSON.stringify(test.output)) {
        throw new Error(JSON.stringify({test, actual}));
    }
}
console.log(`Matched ${cases.length} C/DSL executions`);
"""


class FeasibilityTests(unittest.TestCase):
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
                    "-target",
                    "wasm32-freestanding",
                    "-std=c17",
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


if __name__ == "__main__":
    unittest.main()
