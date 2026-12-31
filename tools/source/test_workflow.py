"""Verify the user-owned proof workflow through the actual CLI and Lean kernel."""

from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile
import unittest

import test_frontend as frontend


class WorkflowTests(unittest.TestCase):
    setUpClass = classmethod(frontend.FrontendTests.setUpClass.__func__)
    make_input = frontend.FrontendTests.make_input

    def setUp(self):
        parent = frontend.ROOT / "Refine" / "Workspace"
        parent.mkdir(exist_ok=True)
        temporary = tempfile.TemporaryDirectory(prefix="Test", dir=parent)
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.name = self.directory.name
        self.module = "Refine.Workspace." + self.name
        self.generated = self.directory / "Generated.lean"
        self.proof = self.directory / "Proof.lean"
        self.manifest = self.directory / "generation.json"

    def cli(self, *args, expected=0):
        result = subprocess.run(
            [self.dotnet, str(frontend.DLL), *map(str, args)],
            cwd=frontend.ROOT, capture_output=True, text=True, encoding="utf-8", timeout=480,
        )
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        self.assertNotIn("Unhandled exception", result.stderr)
        if expected:
            self.assertNotIn("VERIFIED:", result.stdout)
        return result.stdout + result.stderr

    def generate(self, metadata, expected=0):
        return self.cli("generate", metadata, "--name", self.name, "--zig", self.zig,
                        expected=expected)

    def require_lean(self):
        if not shutil.which("lake"):
            self.skipTest("Proof checking requires Lake")

    def sample(self):
        return self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void sample(unsigned *values, refine_index n) {\n"
            "for (refine_index i=0; i<n; ++i) values[i]++;\n}",
        )

    def test_completed_three_example_workflows(self):
        self.require_lean()
        fixtures = [("bubble_sort", "BubbleSort", "feasibility_bubble_sort"),
                    ("prefix_sum", "PrefixSum", "feasibility_prefix_sum"),
                    ("increment_all", "IncrementAll", "increment_all")]
        for metadata, reference, entry in fixtures:
            with self.subTest(entry=entry):
                self.generate(frontend.EXAMPLES / (metadata + ".refine.json"))
                translated = self.generated.read_text(encoding="utf-8")
                original = (frontend.ROOT / "Refine" / "Generated" /
                            (reference + ".lean")).read_text(encoding="utf-8")
                def program(text):
                    return re.sub(r"\s+", "", text.split("def program : Cmd :=")[1].split("def growth")[0])
                self.assertEqual(program(translated), program(original))
                completed = (frontend.ROOT / "Refine" / "Proofs" /
                             (reference + ".lean")).read_text(encoding="utf-8")
                completed = completed.replace("Refine.Generated." + reference, self.module + ".Generated")
                completed = completed.replace("Refine.Generated.F_" + entry, self.module)
                self.proof.write_text(completed, encoding="utf-8")
                self.assertIn("VERIFIED:", self.cli("check", self.name))

    def test_scalar_expression_workflow(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void sample(unsigned *values, refine_index n) {\n"
            " for (refine_index i=0; i<n; ++i) {\n"
            "  refine_index k = (refine_index)(int)values[i] - 3;\n"
            "  unsigned counter = 0u;\n"
            "  if (k < 0 && counter++ == 0u) values[i] = (unsigned)k;\n"
            "  else values[i] = (unsigned)(k + 1);\n"
            " }\n}",
        )
        self.generate(metadata)
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
theorem complexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 1000 1
  intro n hn
  simp [program, growth, budget, Index.upper, Index.work, Word.work,
    SignedIndex.work, Scalar.work, ScalarOp.primitive, ScalarOp.indexPrimitive,
    eventWork, unitCost]
  omega
end {self.module}
""", encoding="utf-8")
        self.assertIn("VERIFIED:", self.cli("check", self.name))

    def test_proof_preservation_and_failed_generation(self):
        metadata, source = self.sample()
        self.generate(metadata)
        user_proof = b"-- My proof, including my formatting.\r\n-- Never replace this.\r\n"
        self.proof.write_bytes(user_proof)
        timestamp = self.proof.stat().st_mtime_ns
        self.assertIn("preserved", self.generate(metadata))
        self.assertEqual(self.proof.read_bytes(), user_proof)
        self.assertEqual(self.proof.stat().st_mtime_ns, timestamp)
        snapshots = {path: path.read_bytes() for path in
                     [self.generated, self.proof, self.manifest]}
        source.write_text(source.read_text().replace("values[i]++", "values[i++]++"), encoding="utf-8")
        self.assertIn("error:", self.generate(metadata, expected=1))
        for path, contents in snapshots.items():
            self.assertEqual(path.read_bytes(), contents)
        self.assertFalse(list(self.directory.glob(".refine-*.tmp")))
        self.assertIn("stale", self.cli("check", self.name, expected=1))

    def test_unowned_files_and_directory_conflicts_are_not_overwritten(self):
        metadata, _ = self.sample()
        self.generated.write_bytes(b"")
        self.assertIn("unowned", self.generate(metadata, expected=1))
        self.assertEqual(self.generated.read_bytes(), b"")
        self.assertFalse(self.proof.exists())
        self.generated.unlink()
        self.proof.mkdir()
        self.assertIn("directory", self.generate(metadata, expected=1))
        self.assertFalse(self.generated.exists())
        self.assertFalse(self.manifest.exists())
        self.assertFalse(list(self.directory.glob(".refine-*.tmp")))

    def test_check_rejects_admissions_axioms_wrong_claims_and_stale_outputs(self):
        self.require_lean()
        metadata, source = self.sample()
        self.generate(metadata)
        self.assertIn("sorryAx", self.cli("check", self.name, expected=1))
        header = f"import {self.module}.Generated\nnamespace {self.module}\nopen Refine.HighLevel\n"
        claim = "HasComplexity unitCost program growth"
        self.proof.write_text(header + f"theorem hidden : {claim} := by sorry\n"
                              f"theorem complexity : {claim} := hidden\n"
                              f"end {self.module}\n", encoding="utf-8")
        self.assertIn("sorryAx", self.cli("check", self.name, expected=1))
        self.proof.write_text(header + f"axiom assumed : {claim}\n"
                              f"theorem complexity : {claim} := assumed\n"
                              f"end {self.module}\n", encoding="utf-8")
        self.assertIn("unsupported axioms", self.cli("check", self.name, expected=1))
        self.proof.write_text(header + "theorem complexity : True := by trivial\n"
                              f"end {self.module}\n", encoding="utf-8")
        self.assertIn("Lean proof audit", self.cli("check", self.name, expected=1))
        self.generated.write_text(self.generated.read_text() + "\n-- modified\n", encoding="utf-8")
        self.assertIn("stale", self.cli("check", self.name, expected=1))
        self.generate(metadata)
        source.write_text(source.read_text() + "\n", encoding="utf-8")
        self.assertIn("stale", self.cli("check", self.name, expected=1))

    def test_invalid_names_cannot_escape_the_workspace(self):
        metadata, _ = self.sample()
        self.assertIn("workspace name", self.cli(
            "generate", metadata, "--name", "..\\Outside", expected=1))
        self.assertFalse(self.generated.exists())
        self.assertFalse(self.proof.exists())

    def test_launcher_preserves_machine_readable_stdout(self):
        powershell = shutil.which("pwsh")
        if not powershell:
            self.skipTest("Launcher integration requires PowerShell")
        result = subprocess.run(
            [powershell, "-NoProfile", "-File", str(frontend.ROOT / "refine.ps1"),
             "--zig", self.zig, str(frontend.EXAMPLES / "increment_all.refine.json")],
            cwd=self.directory, capture_output=True, text=True, encoding="utf-8", timeout=120,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("entryId", json.loads(result.stdout))


if __name__ == "__main__":
    unittest.main()
