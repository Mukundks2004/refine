"""Verify the user-owned proof workflow through the actual CLI and Lean kernel."""

from pathlib import Path
import json
import re
import shutil
import subprocess
import tempfile
import unittest

import test_frontend as frontend
import test_translation as translation


class WorkflowTests(unittest.TestCase):
    setUpClass = classmethod(frontend.FrontendTests.setUpClass.__func__)
    make_input = frontend.FrontendTests.make_input
    compare_c = translation.TranslationTests.compare_c

    def setUp(self):
        parent = frontend.ROOT / "Refine" / "Workspace"
        parent.mkdir(exist_ok=True)
        temporary = tempfile.TemporaryDirectory(prefix="Test", dir=parent)
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.name = self.directory.name
        self.module = "Refine.Workspace." + self.name
        self.generated = self.directory / "Generated.lean"
        self.claim = self.directory / "Claim.lean"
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

    def verify_example(self, proof, observation, guards):
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
{proof}
end {self.module}
""", encoding="utf-8")
        self.assertIn("VERIFIED:", self.cli("check", self.name))
        self.verify_observation(observation, guards)

    def verify_observation(self, observation, guards):
        checked = subprocess.run(
            [shutil.which("lake"), "env", "lean", "-DrelaxedAutoImplicit=false", "--stdin"],
            cwd=frontend.ROOT, input=f"import {self.module}.Generated\n"
            f"open Refine.HighLevel {self.module}\n{observation}\n" + "\n".join(guards) + "\n",
            capture_output=True, text=True, encoding="utf-8", timeout=120,
        )
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_acceptance_running_maximum(self):
        self.require_lean()
        if not shutil.which("node"):
            self.skipTest("C comparison requires Node.js")
        metadata, source = self.make_input(self.directory, """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  unsigned peak = 0;
  for (refine_index i = 0; i < n; ++i) {
    if (values[i] > peak) peak = values[i];
    values[i] = peak;
  }
}
""")
        self.generate(metadata)
        fixtures = [
            ([], []), ([4294967295], [4294967295]),
            ([0, 3, 1, 3, 4, 0], [0, 3, 3, 3, 4, 4]),
            ([4294967294, 0, 4294967295, 1], [4294967294, 4294967294, 4294967295, 4294967295]),
        ]
        self.verify_example("""theorem complexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 100 1
  intro n hn
  simp [program, growth, refine_cost, Nat.mul_add]
  omega""", """
def observe (input : List (BitVec 32)) : List Nat :=
  let s := (executeInput input).1
  (List.range input.length).map (fun i => (s.mem i).toNat)
""", (f"#guard observe {values} == {expected}" for values, expected in fixtures))
        self.compare_c([{"entry": "sample", "input": values, "output": expected}
                        for values, expected in fixtures], [source], self.directory)

    def test_linear_search_returns_membership_without_mutating_input(self):
        self.require_lean()
        if not shutil.which("node"):
            self.skipTest("C comparison requires Node.js")
        self.generate(frontend.EXAMPLES / "linear_search.refine.json")
        example = frontend.ROOT / "Refine" / "Workspace" / "LinearSearch" / "Proof.lean"
        self.proof.write_text(example.read_text(encoding="utf-8").replace(
            "Refine.Workspace.LinearSearch", self.module), encoding="utf-8")
        self.assertIn("VERIFIED:", self.cli("check", self.name))
        fixtures = [
            ([], 0, 0), ([7, 9], 7, 1), ([7, 9], 9, 1),
            ([7, 9], 8, 0), ([0, 4294967295], 4294967295, 1),
        ]
        self.verify_observation("""
def observe (input : List (BitVec 32)) (key : Int) : Option (Option Int × List Nat) :=
  (executeInput 128 input key).map fun r =>
    (returnValue r, (List.range input.length).map fun i => (r.state.mem i).toNat)
""", (f"#guard observe {values} {key} == some (some {answer}, {values})"
      for values, key, answer in fixtures))
        self.compare_c([{"entry": "linear_search", "input": values, "args": [key],
                         "returned": answer, "output": values} for values, key, answer in fixtures],
                       [frontend.EXAMPLES / "linear_search.c"], self.directory)

    def test_boolean_and_recursive_scalar_entry_results(self):
        self.require_lean()
        if not shutil.which("node"):
            self.skipTest("C comparison requires Node.js")
        arrays = {"values": {"element_type": "u32", "length_parameter": "n", "access": "read_only"}}
        cases = [
            ("""typedef long long refine_index;
typedef const unsigned Element;
_Bool sample(Element *values, refine_index n, _Bool enabled) {
  return enabled && n != 0 && values[0] != 0;
}
""", ["enabled"], [0], [
                ([], [1], 0, "false"), ([1], [0], 0, "false"), ([1], [1], 1, "true"),
            ]),
            ("""typedef long long refine_index;
typedef int Result;
Result sample(const unsigned *values, refine_index n, int base, int step) {
  if (!n) return base;
  return sample(values, n - 1, base, step) + step;
}
""", ["step", "base"], [1, 0], [
                ([], [-11, 3], -11, "(-11)"), ([1, 2], [-11, 3], -5, "(-5)"),
            ]),
        ]
        for source, names, metadata_order, fixtures in cases:
            with self.subTest(parameters=names):
                metadata, c_file = self.make_input(
                    self.directory, source, arrays=arrays, scalar_parameters=names)
                self.generate(metadata)
                guards = []
                for values, args, _, result in fixtures:
                    lean_args = " ".join(f"({args[i]})" for i in metadata_order)
                    guards.append(f"#guard (executeInput 128 {values} {lean_args}).bind "
                                  f"returnValue == some {result}")
                checked = subprocess.run(
                    [shutil.which("lake"), "env", "lean", "-DrelaxedAutoImplicit=false", "--stdin"],
                    cwd=frontend.ROOT, input=self.generated.read_text(encoding="utf-8") +
                    f"\nopen {self.module}\n" + "\n".join(guards) + "\n",
                    capture_output=True, text=True, encoding="utf-8", timeout=120,
                )
                self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                self.compare_c([{"entry": "sample", "input": values, "args": args,
                                 "returned": answer, "output": values}
                                for values, args, answer, _ in fixtures], [c_file], self.directory)

    def test_acceptance_marked_spread(self):
        self.require_lean()
        if not shutil.which("node"):
            self.skipTest("C comparison requires Node.js")
        metadata, source = self.make_input(self.directory, """typedef long long refine_index;
struct Pair { refine_index delta; };
static refine_index spread(refine_index larger, refine_index smaller) {
  return larger - smaller;
}
void sample(refine_index *values, refine_index n) {
  if (n < 2) return;
  struct Pair pair;
  refine_index slots[2];
  refine_index last = n - 1;
  slots[0] = values[0];
  slots[1] = values[last];
  refine_index i = 0;
  if (slots[1] > slots[0]) ++i;
  pair.delta = spread(slots[i], slots[1-i]);
  values[i == 0 ? 0 : last] = pair.delta;
}
""", arrays={"values": {"length_parameter": "n", "element_type": "refine_index",
                         "access": "read_write"}},
            complexity={"kind": "worst_case_upper", "growth": {"kind": "power", "exponent": 0}})
        self.generate(metadata)
        concrete = [
            ([], []), ([-5], [-5]), ([-8, 11, -3], [-8, 11, 5]),
            ([11, -9], [20, -9]), ([-4, -4], [0, -4]),
            ([-(2 ** 62), 2 ** 62 - 1], [-(2 ** 62), 2 ** 63 - 1]),
        ]
        abstract = [
            ([-(2 ** 82), 7, -(2 ** 79)], [-(2 ** 82), 7, 2 ** 82 - 2 ** 79]),
            ([2 ** 81 + 3, 1 - 2 ** 83], [2 ** 81 + 2 ** 83 + 2, 1 - 2 ** 83]),
        ]
        guards = [f"#guard observe {values} == some (List.map MemoryValue.index {expected})"
                  for values, expected in concrete + abstract]
        guards.append("#guard observeSparse == some [.index (-8), .index (2 ^ 80 + 8), .index 37]")
        self.verify_example("""private def bound : Nat := (Flow.staticBudget unitCost 0 [] program).getD 0
theorem complexity : Flow.HasComplexity unitCost program growth := by
  apply Flow.complexity_of_staticBudget (fun _ => bound) bound 0
  · intro n; rfl
  · intro n hn; simp [growth]""", """
def observe (input : List Int) : Option (List MemoryValue) :=
  let heap : Memory := { cells := fun a =>
    if a.allocation = 0 && a.offset ≥ 0 && a.offset % 8 = 0 then
      (input[(a.offset / 8).toNat]?).elim .uninitialized .index
    else .uninitialized }
  (executeInput 512 input.length heap).map fun r =>
    (List.range input.length).map fun i => r.state.readMemory (Address.input 0 (8 * (i : Int)))

def observeSparse : Option (List MemoryValue) :=
  let n : Nat := 2 ^ 80 + 2
  let first := Address.input 0 0
  let last := Address.input 0 (8 * ((n : Int) - 1))
  let wrapped := Address.input 0 8
  let heap : Memory := {}
  let heap := heap.write first (.index (-8))
  let heap := heap.write last (.index (2 ^ 80))
  let heap := heap.write wrapped (.index 37)
  (executeInput 512 n heap).map fun r => [first, last, wrapped].map r.state.readMemory
""", guards)
        self.compare_c([{"entry": "sample", "signed64": True, "input": list(map(str, values)),
                         "output": list(map(str, expected))}
                        for values, expected in concrete], [source], self.directory)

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

    def test_general_control_flow_workflow(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void sample(unsigned *values, refine_index n) { return; }\n",
        )
        self.generate(metadata)
        self.assertIn("Flow.HasComplexity", self.proof.read_text(encoding="utf-8"))
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
theorem complexity : True := by trivial
end {self.module}
""", encoding="utf-8")
        self.assertIn("Lean proof audit", self.cli("check", self.name, expected=1))
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
theorem complexity : Flow.HasComplexity unitCost program growth := by
  refine ⟨10, 1, ?_⟩
  intro n hn fuel state result h
  rcases fuel with _ | _ | _ | fuel <;>
    simp_all [program, Flow.execute, Flow.Result.addCost, run, SignedIndex.work, unitCost, growth]
  subst result
  simp
  omega
end {self.module}
""", encoding="utf-8")
        output = self.cli("check", self.name)
        self.assertIn("all terminating executions", output)
        self.assertIn("termination is not established", output)

    def test_mutable_loop_complexity_workflow(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void sample(unsigned *values, refine_index n) { while (n > 0) n--; }\n",
        )
        self.generate(metadata)
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
private def loopTest : Scalar := .indexBinary .gt (.index (.local 0)) (.account [.conversion] (.const 0))
private def loopBody : Cmd := .scalarEval (.increment (.index 0) 0 true true true)
private def loopProgram : Flow := .loop false (some loopTest) (.atom loopBody) (.atom .skip)
private theorem loop_bound (n : Nat) :
    Flow.BoundFrom Flow.noFunctions unitCost n [] loopProgram
      (fun s => s.indices 0 = (n : Int)) (50 * n + 50) := by
  apply Flow.BoundFrom.weaken
  · exact Flow.BoundFrom.while_atom (test := loopTest) (body := loopBody)
      (inv := fun s => 0 ≤ s.indices 0) (rank := fun s => (s.indices 0).toNat) (limit := n)
      (caps := []) (by simp [EnvBound])
      (by intro s hs; simp [hs])
      (by
        intro s hs ht
        simp [loopTest, Scalar.eval, SignedIndex.eval, ScalarOp.eval] at ht
        simp [loopTest, loopBody, run, Scalar.eval, SignedIndex.eval, ScalarOp.eval,
          ScalarTarget.write, ScalarTarget.read, scalarCast]
        omega)
  · simp [loopTest, loopBody, refine_cost]
    omega
theorem complexity : Flow.HasComplexity unitCost program growth := by
  apply Flow.complexity_of_boundFrom (fun n => 2 + (50 * n + 50)) 102 1
  · intro n
    have h := Flow.BoundFrom.atom_then (.setIndex 0 .size) (.seq loopProgram (.atom .skip))
      (caps := []) (pre := fun _ => True) (by simp [EnvBound])
      (by intro s _; simp [run, SignedIndex.eval])
      (Flow.BoundFrom.seq (loop_bound n) (.atom .skip (caps := []) (by simp [EnvBound])))
    simpa [program, loopProgram, loopBody, loopTest, refine_cost] using h
  · intro n hn
    simp [growth]
    omega
end {self.module}
""", encoding="utf-8")
        output = self.cli("check", self.name)
        self.assertIn("all terminating executions", output)

    def test_switch_workspace_generated_program_builds(self):
        self.require_lean()
        bodies = [
            "switch (n) { case 1: values[0]++; break; default: return; }",
            "switch (n) { if (n) { case 1: values[0]++; } else { default: return; } }",
        ]
        for body in bodies:
            with self.subTest(body=body):
                metadata, _ = self.make_input(
                    self.directory, "typedef long long refine_index;\n"
                    "void sample(unsigned *values, refine_index n) {\n" + body + "\n}\n",
                )
                self.generate(metadata)
                built = subprocess.run(
                    [shutil.which("lake"), "build", self.module + ".Generated"],
                    cwd=frontend.ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300,
                )
                self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

    def test_marked_memory_complexity_workflow(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void sample(unsigned *values, refine_index n) {\n"
            " refine_index a[1] = {4}; values[0] = (unsigned)a[0];\n}\n",
        )
        self.generate(metadata)
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
theorem complexity : Flow.HasComplexity unitCost program growth := by
  refine ⟨100, 1, ?_⟩
  intro n hn fuel state result he
  rcases fuel with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | fuel <;>
    simp_all [program, Flow.execute, Flow.Result.addCost, run, Scalar.work,
      Pointer.work, SignedIndex.work, unitCost, growth]
  all_goals subst result
  all_goals simp [eventWork, unitCost]
  all_goals omega
end {self.module}
""", encoding="utf-8")
        output = self.cli("check", self.name)
        self.assertIn("VERIFIED:", output)
        self.assertIn("termination is not established", output)

    def test_marked_input_memory_workflow(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void sample(refine_index *values, refine_index n) { values[0] += 3; }\n",
            arrays={"values": {"length_parameter": "n", "element_type": "refine_index",
                               "access": "read_write"}},
        )
        self.generate(metadata)
        generated = self.generated.read_text(encoding="utf-8")
        self.assertIn("initialState (heap : Memory)", generated)
        self.assertIn("inputIsWord := false", generated)
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
theorem complexity : Flow.HasComplexity unitCost program growth := by
  refine ⟨100, 1, ?_⟩
  intro n hn fuel state result he
  rcases fuel with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | fuel <;>
    simp_all [program, Flow.execute, Flow.Result.addCost, run, Scalar.work,
      Pointer.work, SignedIndex.work, unitCost, growth]
  all_goals subst result
  all_goals simp [eventWork, unitCost]
  all_goals omega
end {self.module}
""", encoding="utf-8")
        self.assertIn("VERIFIED:", self.cli("check", self.name))

    def test_marked_call_complexity_uses_callee_bound(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "refine_index advance(refine_index x) { return x + 1; }\n"
            "void sample(unsigned *values, refine_index n) {\n"
            " values[0] = (unsigned)advance(n);\n}\n",
        )
        self.generate(metadata)
        match = re.search(r"def (function_n\d+) : Flow :=", self.generated.read_text(encoding="utf-8"))
        self.assertIsNotNone(match)
        function = match.group(1)
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
private theorem callee_bound (n : Nat) :
    Flow.CostBound unitCost n [] [] {function} 20 := by
  apply Flow.CostBound.weaken
  · unfold {function}
    repeat first
      | apply Flow.CostBound.seq
      | apply Flow.CostBound.returnFlow
      | apply Flow.CostBound.atom; simp [EnvBound]
  · simp [budget, Scalar.work, Pointer.work, eventWork, unitCost]
theorem complexity : Flow.HasComplexity unitCost program growth := by
  refine ⟨100, 1, ?_⟩
  intro n hn fuel state result he
  have bound : Flow.CostBound unitCost n [] [] program 100 := by
    apply Flow.CostBound.weaken
    · unfold program
      repeat first
        | exact callee_bound n
        | apply Flow.CostBound.seq
        | apply Flow.CostBound.call
        | apply Flow.CostBound.atom; simp [EnvBound]
    · simp [budget, Scalar.work, Pointer.work, SignedIndex.work, unitCost]
  have hc := bound.sound fuel state result he
  simp [growth]
  omega
end {self.module}
""", encoding="utf-8")
        self.assertIn("VERIFIED:", self.cli("check", self.name))

    def test_binary64_complexity_without_numerical_reasoning(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void sample(double *values, refine_index n) { values[0] = values[0] * 2.0 + 0.5; }\n",
            arrays={"values": {"element_type": "double", "access": "read_write",
                               "length_parameter": "n"}},
            complexity={"kind": "worst_case_upper", "growth": {"kind": "power", "exponent": 0}},
        )
        self.generate(metadata)
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
theorem complexity : Flow.HasComplexity unitCost program growth := by
  apply Flow.complexity_of_staticBudget (fun _ => 20) 20 1
  · intro n; rfl
  · intro n hn; simp [growth]
end {self.module}
""", encoding="utf-8")
        self.assertIn("VERIFIED:", self.cli("check", self.name))

    def test_allocation_complexity_is_independent_of_reserved_size(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, '#include "refine_alloc.h"\n'
            "typedef long long refine_index;\n"
            "void sample(unsigned *values, refine_index n) {\n"
            "  unsigned *tmp = malloc(n * sizeof *tmp);\n"
            "  free(tmp);\n}\n",
            complexity={"kind": "worst_case_upper", "growth": {"kind": "power", "exponent": 0}},
        )
        self.generate(metadata)
        manifest = json.loads(self.manifest.read_text(encoding="utf-8"))
        self.assertRegex(manifest["AllocationHeaderHash"], r"\A[a-f0-9]{64}\Z")
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
theorem complexity : Flow.HasComplexity unitCost program growth := by
  apply Flow.complexity_of_staticBudget (fun _ => 22) 22 1
  · intro n; rfl
  · intro n hn; simp [growth]
end {self.module}
""", encoding="utf-8")
        self.assertIn("VERIFIED:", self.cli("check", self.name))
        manifest["AllocationHeaderHash"] = "0" * 64
        self.manifest.write_text(json.dumps(manifest), encoding="utf-8")
        self.assertIn("generation snapshot is stale", self.cli("check", self.name, expected=1))

    def test_recursive_complexity_uses_recurrence(self):
        self.require_lean()
        metadata, _ = self.make_input(
            self.directory, "typedef long long refine_index;\n"
            "void walk(refine_index k) { if (k > 0) walk(k - 1); }\n"
            "void sample(unsigned *values, refine_index n) { walk(n); }\n",
        )
        self.generate(metadata)
        generated = self.generated.read_text(encoding="utf-8")
        function = re.search(r"def (function_n\d+) : Flow :=", generated).group(1)
        self.proof.write_text(f"""import {self.module}.Generated
namespace {self.module}
open Refine.HighLevel
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
private def key (s : State) : Int :=
  (s.readMemory (Address.local (s.frames.base + 2) 0)).scalar
private def pre (rank _ : Nat) (s : State) : Prop := key s ≤ (rank : Int)
private def recurCost (rank _ : Nat) : Nat := 100 * (rank + 1)
private theorem walk_bound (n rank : Nat) :
    Flow.BoundFrom functions unitCost n [] {function} (pre rank 0) (recurCost rank 0) := by
  refine Flow.recurrence_cost_le functions unitCost n [] pre recurCost ?_ rank 0 _ rfl
  intro k target body lookup ih
  cases target with
  | succ target => simp [functions] at lookup
  | zero =>
    change some {function} = some body at lookup
    cases lookup
    unfold {function}
    apply Flow.BoundFrom.weaken
    case h =>
      apply Flow.BoundFrom.seq (hb := Flow.BoundFrom.returnFlow)
      apply Flow.BoundFrom.seq (hb := Flow.BoundFrom.atom _ (env := []) (caps := []) (by simp [EnvBound]))
      refine Flow.branch_cost_le _ _ _ _ _ _ _ _ (bound := 100 * k + 50) ?_ ?_
      · intro s hp ht
        have positive : 0 < key s := by
          by_cases h : 0 < key s
          · exact h
          · exfalso
            apply ht
            have nonpositive : key s ≤ 0 := by omega
            simpa [Scalar.eval, Pointer.eval, ScalarOp.eval, SignedIndex.eval, key] using nonpositive
        apply Flow.BoundFrom.weaken
        case h =>
          apply Flow.BoundFrom.atom_seq (env := []) (caps := []) _ _ (by simp [EnvBound])
          intro _ hs
          subst_vars
          apply Flow.BoundFrom.atom_seq (env := []) (caps := []) _ _ (by simp [EnvBound])
          intro _ hs
          subst_vars
          apply Flow.BoundFrom.seq (hb := Flow.BoundFrom.atom _ (env := []) (caps := []) (by simp [EnvBound]))
          refine Flow.invoke_cost_le _ _ [] (caps := []) _ _ _ _ (body := {function})
            _ (calleePre := pre (k - 1) 0) (bound := recurCost (k - 1) 0) rfl (by simp [EnvBound]) ?_ ?_
          · intro _ hs
            subst_vars
            have hk : key s ≤ (k : Int) := hp
            simp [pre, key, run, Scalar.eval, Pointer.eval, ScalarOp.eval, SignedIndex.eval,
              State.readLocal_writeLocal_other]
            unfold key at hk
            omega
          · exact ih (k - 1) (by have : key s ≤ (k : Int) := hp; omega) 0 _ rfl
        case hle =>
          simp [recurCost, budget, Scalar.work, Pointer.work, SignedIndex.work, eventWork, unitCost]
          have : key s ≤ (k : Int) := hp
          omega
      · intro s hp ht
        refine Flow.BoundFrom.weaken (Flow.BoundFrom.atom .skip (env := []) (caps := []) (by simp [EnvBound])) ?_
        simp [budget]
    case hle =>
      simp [recurCost, budget, Scalar.work, Pointer.work, SignedIndex.work, eventWork, unitCost]
      omega

theorem complexity : Flow.HasComplexity unitCost program growth := by
  refine ⟨350, 1, ?_⟩
  intro n hn fuel state result he
  have bound : Flow.BoundFrom Flow.noFunctions unitCost n [] program (fun _ => True) (350 * n) := by
    unfold program
    refine Flow.linked_cost_le _ _ _ _ _ _ _ ?_
    apply Flow.BoundFrom.weaken
    case h =>
      apply Flow.BoundFrom.atom_seq (env := []) (caps := []) _ _ (by simp [EnvBound])
      intro s _
      apply Flow.BoundFrom.atom_seq (env := []) (caps := []) _ _ (by simp [EnvBound])
      intro _ hs
      subst_vars
      apply Flow.BoundFrom.seq (hb := Flow.BoundFrom.atom _ (env := []) (caps := []) (by simp [EnvBound]))
      apply Flow.BoundFrom.atom_seq (env := []) (caps := []) _ _ (by simp [EnvBound])
      intro _ hs
      subst_vars
      apply Flow.BoundFrom.atom_seq (env := []) (caps := []) _ _ (by simp [EnvBound])
      intro _ hs
      subst_vars
      apply Flow.BoundFrom.seq (hb := Flow.BoundFrom.atom _ (env := []) (caps := []) (by simp [EnvBound]))
      refine Flow.invoke_cost_le _ _ [] (caps := []) _ _ _ _ (body := {function})
        _ (calleePre := pre n 0) (bound := recurCost n 0) rfl (by simp [EnvBound]) ?_ ?_
      · intro _ hs
        subst_vars
        simp [pre, key, run, Scalar.eval, Pointer.eval, SignedIndex.eval, State.readLocal_writeLocal_other]
      · exact walk_bound n n
    case hle =>
      simp [recurCost, budget, Scalar.work, Pointer.work, SignedIndex.work, eventWork, unitCost]
      omega
  simpa [growth, Nat.mul_comm] using bound fuel state result trivial he
end {self.module}
""", encoding="utf-8")
        checked = self.cli("check", self.name)
        self.assertIn("VERIFIED:", checked)
        self.assertIn("including recursive executions", checked)
        self.assertIn("termination is not established", checked)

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
        source.write_text(source.read_text().replace("values[i]++", "((unsigned *)1)[i]++"), encoding="utf-8")
        self.assertIn("error:", self.generate(metadata, expected=1))
        for path, contents in snapshots.items():
            self.assertEqual(path.read_bytes(), contents)
        self.assertFalse(list(self.directory.glob(".refine-*.tmp")))
        self.assertIn("stale", self.cli("check", self.name, expected=1))

    def claim_file(self, declarations):
        self.claim.write_text(f"""import {self.module}.Generated
import Refine.HighLevel.Claims

namespace {self.module}
open Refine.HighLevel Claims
{declarations}
end {self.module}
""", encoding="utf-8")

    def claim_proof(self, declarations):
        self.proof.write_text(f"""import {self.module}.Claim

namespace {self.module}
open Refine.HighLevel Claims
{declarations}
end {self.module}
""", encoding="utf-8")

    def test_lean_claim_tight_growth_and_exact_audit(self):
        self.require_lean()
        metadata, _ = self.make_input(self.directory, """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  for (refine_index i = 0; i < n; ++i) values[i]++;
}""", complexity={"kind": "worst_case_tight", "growth": {"kind": "lean"}})
        self.generate(metadata)
        self.assertNotIn("def growth", self.generated.read_text(encoding="utf-8"))
        self.assertIn("sorryAx", self.cli("check", self.name, expected=1))
        definitions = """
def fromLength (metric : Nat × Nat → Nat) : Claim Input where
  Size := Nat × Nat
  scale := Prod.fst
  valid := fun sizes i => i.length = metric sizes
  cofinal threshold := ⟨(threshold, 0), ⟨metric (threshold, 0), initialState []⟩, Nat.le_refl _, rfl⟩
  growth := metric

def logarithmic := fromLength fun (n, _) => 1 + Nat.log2 n
def linearithmic := fromLength fun (n, _) => (n + 1) * (1 + Nat.log2 n)
def fractional := fromLength fun (n, _) => 1 + Nat.sqrt n
def multivariate := fromLength fun (rows, cols) => (rows + 1) * (cols + 1)

def larger : Claim Input :=
  { logarithmic with growth := fun sizes => (sizes.1 + 1) * (1 + Nat.log2 sizes.1) }

def narrower : Claim Input where
  Size := Nat × Nat
  scale := Prod.fst
  valid := fun sizes i => i.length = 1 + Nat.log2 sizes.1 ∧ sizes.2 = 0
  cofinal threshold := ⟨(threshold, 0), ⟨1 + Nat.log2 threshold, initialState []⟩, Nat.le_refl _, rfl, rfl⟩
  growth := fun sizes => 1 + Nat.log2 sizes.1
"""
        proof = """
private theorem rangeWork (step : Nat → State → State × Nat)
    (h : ∀ i s, (step i s).2 = 15) (start count : Nat) (s : State) :
    (runRange 1 1 step start count s).2 = 1 + 17 * count := by
  induction count generalizing start s with
  | zero => rfl
  | succ n ih =>
    simp only [runRange, ih, h, Nat.mul_succ]
    omega

private theorem actualWork (n : Nat) (s : State) : (run unitCost n [] program s).2 = 9 + 17*n := by
  simp only [program, run, Index.eval, Nat.sub_zero, refine_cost]
  rw [rangeWork (h := by intro i t; rfl)]
  omega

private theorem tightFromLength (metric : Nat × Nat → Nat)
    (positive : ∀ sizes, 0 < metric sizes) :
    WorstCaseTight (cmd unitCost program) (fromLength metric) := by
  constructor
  · refine ⟨26, 0, by decide, ?_⟩
    rintro sizes i cost _ hin ⟨final, hex⟩
    change i.length = metric sizes at hin
    change run unitCost i.length [] program i.state = (final, cost) at hex
    have eq := (congrArg Prod.snd hex).symm.trans (actualWork i.length i.state)
    change cost ≤ 26 * metric sizes * 1
    have pos := positive sizes
    omega
  · refine ⟨1, 0, by decide, ?_⟩
    rintro sizes _ ⟨i, hi⟩
    refine ⟨i, (run unitCost i.length [] program i.state).2, hi, ⟨_, rfl⟩, ?_⟩
    change i.length = metric sizes at hi
    change metric sizes * 1 ≤ 1 * (run unitCost i.length [] program i.state).2
    rw [actualWork]
    omega

theorem complexity : WorstCaseTight (cmd unitCost program) CLAIM :=
  tightFromLength _ (by intro sizes; POSITIVE)
"""
        positives = {
            "logarithmic": "change 0 < 1 + Nat.log2 sizes.1; omega",
            "linearithmic": "exact Nat.mul_pos (by omega) (by omega)",
            "fractional": "change 0 < 1 + Nat.sqrt sizes.1; omega",
            "multivariate": "exact Nat.mul_pos (by omega) (by omega)",
        }
        original = self.generated.read_bytes()
        for name, positive in positives.items():
            with self.subTest(growth=name):
                self.claim_file(definitions + f"\ndef claim := {name}")
                self.claim_proof(proof.replace("CLAIM", name).replace("POSITIVE", positive))
                self.assertIn("VERIFIED: WorstCaseTight", self.cli("check", self.name))
                self.assertEqual(self.generated.read_bytes(), original)
        self.claim_file(definitions + "\ndef claim := logarithmic")
        self.claim_proof(proof.replace("CLAIM", "logarithmic").replace(
            "POSITIVE", positives["logarithmic"]))
        theorem = self.proof.read_text(encoding="utf-8")
        self.generate(metadata)
        self.assertIn("def claim := logarithmic", self.claim.read_text(encoding="utf-8"))
        self.assertEqual(self.proof.read_text(encoding="utf-8"), theorem)
        self.assertEqual(self.generated.read_bytes(), original)

        self.proof.write_text(f"""import {self.module}.Generated
import Refine.HighLevel.Claims
namespace {self.module}
open Refine.HighLevel Claims
namespace Independent
{definitions}
end Independent
open Independent
{proof.replace("CLAIM", "logarithmic").replace("POSITIVE", positives["logarithmic"])}
end {self.module}
""", encoding="utf-8")
        self.assertIn("VERIFIED: WorstCaseTight", self.cli("check", self.name))
        for changed in ("larger", "narrower"):
            with self.subTest(wrong_claim=changed):
                self.claim_file(definitions + f"\ndef claim := {changed}")
                self.assertIn("type mismatch", self.cli("check", self.name, expected=1).lower())
        self.claim_file(definitions + "\ndef claim := logarithmic")
        self.proof.write_text(theorem.replace("theorem complexity", "theorem tight").replace(
            f"end {self.module}", f"""theorem complexity : WorstCaseUpper (cmd unitCost program) claim :=
  tight.1
end {self.module}"""), encoding="utf-8")
        self.assertIn("type mismatch", self.cli("check", self.name, expected=1).lower())

        self.claim_proof("""
private def otherModel : CostModel := ⟨fun _ _ => 0⟩
theorem complexity : WorstCaseTight (cmd otherModel program) claim := by sorry
""")
        self.assertIn("type mismatch", self.cli("check", self.name, expected=1).lower())
        self.proof.write_text(theorem.replace("theorem complexity", "theorem tight").replace(
            f"end {self.module}", f"""theorem complexity : WorstCaseTight (cmd unitCost program) claim :=
  ⟨tight.1, by sorry⟩
end {self.module}"""), encoding="utf-8")
        self.assertIn("sorryAx", self.cli("check", self.name, expected=1))
        self.proof.write_text(theorem, encoding="utf-8")
        self.claim_file(definitions + "\ndef claim : Claim Input := { logarithmic with cofinal := by sorry }")
        self.assertIn("sorryAx", self.cli("check", self.name, expected=1))
        self.claim.unlink()
        self.assertIn("claim file is missing", self.cli("check", self.name, expected=1))

    def test_lean_claim_sequence_and_distribution_use_completed_flow_costs(self):
        self.require_lean()
        source = """typedef long long refine_index;
int sample(unsigned *values, refine_index n) { return 1; }
"""
        fixture = """
def evaluated (n : Nat) (s : State) : Flow.Result :=
  (Flow.execute unitCost n [] 16 program s).getD ⟨s, .normal, 0⟩

def charge : Nat := (evaluated 0 (initialState [])).cost

private theorem performed (n : Nat) (s : State) :
    flow unitCost program n s (evaluated n s).state charge :=
  ⟨16, evaluated n s, rfl, rfl, rfl⟩

private theorem actual {n : Nat} {s final : State} {cost : Nat}
    (h : flow unitCost program n s final cost) : cost = charge := by
  obtain ⟨fuel, r, h, _, hc⟩ := h
  have e := Flow.execute_deterministic unitCost n [] program s h
    (show Flow.execute unitCost n [] 16 program s = some (evaluated n s) from rfl)
  have sameCost : r.cost = (evaluated n s).cost := congrArg Flow.Result.cost e
  exact hc.symm.trans (sameCost.trans (show (evaluated n s).cost = charge from rfl))
"""
        modes = [
            ("amortized_upper", "AmortizedUpper", """
def claim : Claim Sequence where
  Size := Nat
  scale := id
  valid := fun n s => s.lengths.length = n + 1
  cofinal threshold :=
    ⟨threshold, ⟨List.replicate (threshold + 1) 1, initialState [], by simp⟩, Nat.le_refl _, by simp⟩
  growth := fun _ => charge
""", """
private theorem trace_cost {ns : List Nat} {s final : State} {cost : Nat}
    (h : ExecutesSequence (flow unitCost program) ns s final cost) :
    cost = charge * ns.length := by
  induction h with
  | nil => simp
  | cons hstep _ ih => simp [actual hstep, ih, Nat.mul_succ, Nat.add_comm]

theorem complexity : AmortizedUpper (flow unitCost program) claim := by
  refine ⟨1, 0, by decide, ?_⟩
  rintro n input cost _ _ ⟨_, h⟩
  exact Nat.le_of_eq (trace_cost h)
"""),
            ("expected_tight", "ExpectedTight", """
def trial (n : Nat) : Distribution :=
  ⟨[⟨⟨n, initialState []⟩, 2, by decide⟩, ⟨⟨n + 1, initialState []⟩, 3, by decide⟩], by simp⟩

def claim : Claim Distribution where
  Size := Nat
  scale := id
  valid := fun n d => d = trial n
  cofinal threshold := ⟨threshold, trial threshold, Nat.le_refl _, rfl⟩
  growth := fun _ => charge
""", """
private theorem support_cost {xs : List WeightedInput} {work : Nat}
    (h : ExecutesSupport (flow unitCost program) xs work) :
    work = (xs.map WeightedInput.weight).sum * charge := by
  induction h with
  | nil => simp
  | cons hstep _ ih => simp [actual hstep, ih, Nat.add_mul]

private theorem trial_cost (n : Nat) :
    expectedWork (flow unitCost program) (trial n) (2 * charge + (3 * charge + 0)) :=
  .cons (performed _ _) (.cons (performed _ _) .nil)

theorem complexity : ExpectedTight (flow unitCost program) claim := by
  constructor
  · constructor
    · intro n d hd
      change d = trial n at hd
      subst d
      exact ⟨_, trial_cost n⟩
    · refine ⟨1, 0, by decide, ?_⟩
      intro n d work _ _ h
      simpa [claim, Distribution.mass, Nat.mul_comm] using Nat.le_of_eq (support_cost h)
  · refine ⟨1, 0, by decide, ?_⟩
    intro n _ _
    exact ⟨trial n, _, rfl, trial_cost n, by simp [claim, trial, Distribution.mass]; omega⟩
"""),
        ]
        for kind, label, claim, proof in modes:
            with self.subTest(kind=kind):
                metadata, _ = self.make_input(
                    self.directory, source, complexity={"kind": kind, "growth": {"kind": "lean"}})
                self.generate(metadata)
                claim_fixture, proof_fixture = fixture.split("\nprivate theorem performed", 1)
                self.claim_file(claim_fixture + claim)
                self.claim_proof("\nprivate theorem performed" + proof_fixture + proof)
                self.assertIn(f"VERIFIED: {label}", self.cli("check", self.name))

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
