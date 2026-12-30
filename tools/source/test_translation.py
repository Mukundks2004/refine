"""Verify checked lowering, generated-program proofs, and C/DSL agreement."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

import test_frontend as frontend

ROOT = frontend.ROOT
sys.path.insert(0, str(ROOT / "tools" / "feasibility"))
from test_feasibility import NODE_CHECK, TARGET_FLAGS


class TranslationTests(unittest.TestCase):
    setUpClass = classmethod(frontend.FrontendTests.setUpClass.__func__)
    make_input = frontend.FrontendTests.make_input

    def emit(self, metadata, *, expected=0):
        result = subprocess.run(
            [self.dotnet, str(frontend.DLL), "--zig", self.zig, "--emit-lean", str(metadata)],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=90,
        )
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        if expected:
            self.assertEqual(result.stdout, "")
            self.assertNotIn("Unhandled exception", result.stderr)
            return result.stderr
        return result.stdout

    def compare_c(self, cases, sources, directory):
        wasm = Path(directory) / "reference.wasm"
        compiled = subprocess.run(
            [self.zig, "cc", *TARGET_FLAGS, "-O2", "-nostdlib", "-Wl,--no-entry",
             *("-Wl,--export=" + entry for entry in sorted({c["entry"] for c in cases})),
             *(str(source) for source in sources), "-o", str(wasm)],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=90,
        )
        self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
        compared = subprocess.run(
            [shutil.which("node"), "-e", NODE_CHECK, str(wasm)], input=json.dumps(cases),
            capture_output=True, text=True, encoding="utf-8", timeout=60,
        )
        self.assertEqual(compared.returncode, 0, compared.stdout + compared.stderr)

    def test_generated_artifacts_proofs_and_c_execution(self):
        fixtures = [("bubble_sort", "BubbleSort"), ("prefix_sum", "PrefixSum"),
                    ("increment_all", "IncrementAll")]
        for name, module in fixtures:
            actual = self.emit(frontend.EXAMPLES / (name + ".refine.json"))
            stored = ROOT / "Refine" / "Generated" / (module + ".lean")
            self.assertEqual(actual, stored.read_text(encoding="utf-8"),
                             "Regenerate the artifact with --emit-lean; never hand-edit it")
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Proof/execution integration requires Lake and Node.js")
        built = subprocess.run(
            [lake, "build", "Refine.Proofs.BubbleSort", "Refine.Proofs.PrefixSum",
             "Refine.Proofs.IncrementAll"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300,
        )
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        checked = subprocess.run(
            [lake, "env", "lean", "-DrelaxedAutoImplicit=false",
             str(ROOT / "Refine" / "Generated" / "Tests.lean")],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=240,
        )
        output = checked.stdout + checked.stderr
        self.assertEqual(checked.returncode, 0, output)
        self.assertNotIn("sorryAx", output)
        self.assertNotIn("declaration uses `sorry`", output)
        audits = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
        self.assertEqual(len(audits), 3, output)
        for audit in audits:
            self.assertLessEqual(set(audit.split(", ")), {"propext", "Quot.sound"}, output)
        cases = []
        for line in checked.stdout.splitlines():
            if line.startswith("GENERATED|"):
                _, entry, values, result, cost = line.split("|")
                cases.append({"entry": entry, "input": json.loads(values),
                              "output": json.loads(result), "cost": int(cost)})
        self.assertEqual(len(cases), 381, output)
        with tempfile.TemporaryDirectory(prefix="refine-generated-c-") as directory:
            self.compare_c(cases, [frontend.EXAMPLES / "feasibility.c",
                                   frontend.EXAMPLES / "increment_all.c"], directory)
        print("Generated C/DSL: 3 completed complexity proofs and 381 executions agree")

    def test_fresh_affine_bounds_indices_shadowing_and_branches(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        bodies = [
            "for (refine_index i=0; i<n; ++i) {"
            " unsigned temp=values[i];"
            " { unsigned temp=2; values[i]=values[i]+temp; }"
            " values[i]+=temp; }",
            "for (refine_index renamed=0; renamed<n; renamed++) {"
            " if (values[renamed]<=2u) values[renamed]++;"
            " else if (values[renamed]>=4294967295u) values[renamed]=0u;"
            " else if (values[renamed]<values[n-renamed-1])"
            " values[renamed]+=values[n-renamed-1];"
            " else if (values[renamed]>1u) values[renamed]+=2u; }",
            "for (refine_index i=0; i<(n-2)+2; ++i) { values[i]++; }",
            "for (refine_index i=0; i<n-2; ++i) { values[i]++; }",
        ]
        inputs = [[], [0], [1], [4294967295], [2, 1], [3, 5, 1],
                  [4294967295, 2, 7, 4294967295], [5, 5, 5, 5, 5]]
        with tempfile.TemporaryDirectory(prefix="refine-fresh-") as directory:
            for body in bodies:
                with self.subTest(body=body):
                    metadata, source = self.make_input(
                        directory, "typedef long long refine_index;\n"
                        "void sample(unsigned *values, refine_index n) {\n" + body + "\n}",
                    )
                    generated = self.emit(metadata)
                    script = Path(directory) / "Generated.lean"
                    script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def freshInputs : List (List (BitVec 32)) := """ + json.dumps(inputs) + """
def freshCases : IO Unit := do
  for values in freshInputs do
    let initial : State :=
      { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }
    let result := run unitCost values.length [] program initial
    let output := (List.range values.length).map (fun i => (result.1.mem i).toNat)
    IO.println s!"FRESH|{values.map BitVec.toNat}|{output}|{result.2}"
#eval freshCases
""", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    cases = []
                    for line in checked.stdout.splitlines():
                        if line.startswith("FRESH|"):
                            _, values, result, cost = line.split("|")
                            cases.append({"entry": "sample", "input": json.loads(values),
                                          "output": json.loads(result), "cost": int(cost)})
                    self.assertEqual([case["input"] for case in cases], inputs)
                    self.assertTrue(all(case["cost"] > 0 for case in cases))
                    self.compare_c(cases, [source], directory)

    def test_noncanonical_or_effectful_loops_are_rejected(self):
        bodies = [
            "for (refine_index i=0; i<n; ++i) { --n; }",
            "for (refine_index i=0; i<n; ++i) { ++i; }",
            "for (refine_index i=0; i<n; ++i) { i = 0; }",
            "for (refine_index i=0; i<n; i+=2) { values[i] = 1; }",
            "for (refine_index i=0; i<n-i; ++i) { values[i] = 1; }",
            "for (refine_index i=0; i<n++; ++i) { values[i] = 1; }",
            "for (refine_index i=0; i<n; ++i) { values[i++] = 1; }",
            "for (refine_index i=0; i<n; ++i) { values[i-1] = 1; }",
            "for (refine_index i=0; i<n; ++i) { unsigned *p=values; p[i]=1; }",
            "for (refine_index i=0; i<(unsigned long long)n; ++i) { values[i]=1; }",
            "for (refine_index i=0; i<(long long)n; ++i) { values[i]=1; }",
        ]
        with tempfile.TemporaryDirectory(prefix="refine-reject-") as directory:
            for body in bodies:
                with self.subTest(body=body):
                    path, source = self.make_input(
                        directory, "typedef long long refine_index;\n"
                        "void sample(unsigned *values, refine_index n) {\n" + body + "\n}",
                    )
                    self.assertIn(str(source) + ":3:", self.emit(path, expected=1))

    def test_names_and_claimed_growth_do_not_select_the_program(self):
        with tempfile.TemporaryDirectory(prefix="refine-identity-") as directory:
            path, _ = self.make_input(
                directory, "typedef long long refine_index;\n"
                "void sample(unsigned *values, refine_index n) {\n"
                " for (refine_index i=0; i<n; ++i) {\n"
                "  unsigned temp = values[i];\n"
                "  { unsigned temp = 2; values[i] = values[i] + temp; }\n"
                "  values[i] = values[i] + temp;\n } }",
            )
            original = self.emit(path)
            self.assertEqual(original, self.emit(path))
            self.assertIn(".local 0", original)
            self.assertIn(".local 1", original)
            data = json.loads(path.read_text())
            data["complexity"]["growth"]["exponent"] = 0
            path.write_text(json.dumps(data), encoding="utf-8")
            changed = self.emit(path)
            self.assertEqual(original.split("def growth")[0], changed.split("def growth")[0])


if __name__ == "__main__":
    unittest.main()
