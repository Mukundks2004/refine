"""Verify checked lowering, generated-program proofs, and C/DSL agreement."""

import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

import test_frontend as frontend

ROOT = frontend.ROOT
sys.path.insert(0, str(ROOT / "tools" / "feasibility"))
from test_feasibility import NODE_CHECK, STANDARD_AXIOMS, TARGET_FLAGS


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

    def compare_c(self, cases, sources, directory, *, include_dirs=()):
        wasm = Path(directory) / "reference.wasm"
        compiled = subprocess.run(
            [self.zig, "cc", *TARGET_FLAGS, "-O2", "-nostdlib", "-Wl,--no-entry",
             *("-I" + str(path) for path in include_dirs),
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
            self.assertLessEqual(set(audit.split(", ")), STANDARD_AXIOMS, output)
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

    def test_pure_unsigned_operators_and_short_circuit(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  for (refine_index i=0; i<n; ++i) {
    unsigned x = values[i];
    if (x != 0u && ((100u / x) > 0u || x == 4294967295u)) {
      values[i] = (~x ^ ((x * 3u - 5u) | (x & 7u))) +
          ((x / 3u) % 7u) + ((x << 1u) >> 2u);
    } else if (!x || x == 1000u) {
      values[i] = 17u;
    }
  }
}
"""
        inputs = [[], [0], [1, 2, 3], [0, 100, 101, 1000],
                  [4294967295, 2147483648, 31, 32, 99]]
        with tempfile.TemporaryDirectory(prefix="refine-word-") as directory:
            metadata, source = self.make_input(directory, source_text)
            generated = self.emit(metadata)
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def wordInputs : List (List (BitVec 32)) := """ + json.dumps(inputs) + """
def wordCases : IO Unit := do
  for values in wordInputs do
    let initial : State :=
      { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }
    let result := run unitCost values.length [] program initial
    let output := (List.range values.length).map (fun i => (result.1.mem i).toNat)
    IO.println s!"WORD|{values.map BitVec.toNat}|{output}|{result.2}"
#eval wordCases
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            cases = []
            for line in checked.stdout.splitlines():
                if line.startswith("WORD|"):
                    _, values, result, cost = line.split("|")
                    cases.append({"entry": "sample", "input": json.loads(values),
                                  "output": json.loads(result), "cost": int(cost)})
            self.assertEqual([case["input"] for case in cases], inputs)
            self.compare_c(cases, [source], directory)

    def test_signed_marked_locals_and_mixed_arithmetic(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  for (refine_index i=0; i<n; ++i) {
    refine_index k = n - 5;
    k += (refine_index)(values[i] + 1u);
    k++;
    if (((i - 3) < 0 && (k / 2) < 0) || (k % 3) == -1)
      values[i] = 100u;
    else if (k >= n * 2)
      values[i] = 200u;
    else
      values[i] = 300u;
  }
}
"""
        inputs = [[], [0], [1], [1, 0], [0, 1, 2, 9],
                  [4294967295, 0, 4, 1, 7, 8]]
        with tempfile.TemporaryDirectory(prefix="refine-signed-") as directory:
            metadata, source = self.make_input(directory, source_text)
            generated = self.emit(metadata)
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
theorem signedComplexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 1000 1
  intro n hn
  simp [program, growth, budget, Index.upper, Index.work, Word.work,
    SignedIndex.work, Test.work, eventWork, unitCost]
  omega
#print axioms signedComplexity
def signedInputs : List (List (BitVec 32)) := """ + json.dumps(inputs) + """
def signedCases : IO Unit := do
  for values in signedInputs do
    let initial : State :=
      { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }
    let result := run unitCost values.length [] program initial
    let output := (List.range values.length).map (fun i => (result.1.mem i).toNat)
    IO.println s!"SIGNED|{values.map BitVec.toNat}|{output}|{result.2}"
#eval signedCases
def emptyState : State := { mem := fun _ => 0, locals := fun _ => 0 }
#guard SignedIndex.eval 18446744073709551616 [] emptyState (.add .size (.const 1)) ==
  18446744073709551617
#guard SignedIndex.eval 0 [] emptyState (.div (.const (-5)) (.const 2)) == -2
#guard SignedIndex.eval 0 [] emptyState (.rem (.const (-5)) (.const 2)) == -1
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertNotIn("sorryAx", checked.stdout + checked.stderr)
            audit = re.search(r"depends on axioms: \[([^\]]*)\]", checked.stdout)
            self.assertIsNotNone(audit, checked.stdout)
            self.assertLessEqual(set(audit.group(1).split(", ")), STANDARD_AXIOMS)
            cases = []
            for line in checked.stdout.splitlines():
                if line.startswith("SIGNED|"):
                    _, values, result, cost = line.split("|")
                    cases.append({"entry": "sample", "input": json.loads(values),
                                  "output": json.loads(result), "cost": int(cost)})
            self.assertEqual([case["input"] for case in cases], inputs)
            self.compare_c(cases, [source], directory)

    def test_marked_comparison_overrides_c_unsigned_promotion(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Abstract execution integration requires Lake")
        source_text = """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  for (refine_index i=0; i<n; ++i) {
    if (n - 5 < 0ULL) values[i] = 123u;
    else values[i] = 234u;
  }
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-marked-promotion-") as directory:
            metadata, _ = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def zeroState : State := { mem := fun _ => 0, locals := fun _ => 0 }
#guard ((run unitCost 1 [] program zeroState).1.mem 0).toNat == 123
#guard ((run unitCost 6 [] program zeroState).1.mem 0).toNat == 234
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_fixed_width_scalars_conversions_and_local_effects(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  for (refine_index i=0; i<n; ++i) {
    signed char a = (signed char)values[i];
    unsigned char byte = (unsigned char)(values[i] + 1u);
    const unsigned short mask = 255u;
    unsigned short b = (unsigned short)values[i];
    short s = (short)(b + 3u);
    _Bool flag = (_Bool)values[i];
    int signedInt = (int)values[i];
    int negative = -1;
    unsigned mixed = negative < 1u;
    unsigned signedComparison = negative < 1;
    long word = (long)values[i];
    unsigned long uword = (unsigned long)values[i];
    uword <<= 1u;
    uword >>= 1u;
    long long q = (long long)values[i] - 8LL;
    long long lowest = -9223372036854775807LL - 1LL;
    long long highest = 9223372036854775807LL;
    unsigned long long z = (unsigned long long)values[i] * 4294967297ULL;
    z ^= 9223372036854775808ULL;
    refine_index k = (refine_index)a - 5;
    refine_index previous = k++;
    k--;
    unsigned bits = (unsigned)k;
    unsigned t = 0u;
    unsigned before = t++;
    unsigned middle = ++t;
    unsigned guarded = 0u && t++;
    unsigned chosen = 1u ? t++ : ++t;
    (void)t++;
    unsigned down = t--;
    --t;
    unsigned divisor = 100u;
    divisor /= -1;
    unsigned effects = 0u;
    unsigned letter = +'A' + '\\n';
    unsigned sequence = (effects = 3u, effects++);
    unsigned both = (effects = 5u) && (effects += 2u);
    unsigned math = values[i];
    math -= 3u;
    math *= 7u;
    math %= 13u;
    math |= 9u;
    math &= 15u;
    math ^= 3u;
    b += 65535u;
    if ((k < 0 && (t++ > 0u)) || (a > 100 && ++t))
      t += 3u;
    values[i] /= -1;
    values[i] += bits ^ (unsigned)(q / 3LL) ^ (unsigned)(q % 3LL) ^
      (unsigned)(z >> 33u) ^ (unsigned)(q >> 2) ^ (unsigned)(~a) ^
      (unsigned)b ^ (unsigned)s ^ byte ^ flag ^ (unsigned)word ^ t ^
      before ^ middle ^ guarded ^ chosen ^ down ^ divisor ^ effects ^ sequence ^ both ^
      (unsigned)previous ^ (unsigned)(lowest >> 32) ^ (unsigned)(highest / 3LL) ^
      (unsigned)(signedInt >> 31) ^ (unsigned)(s >> 15) ^ (unsigned)uword ^ math ^ letter ^ mask ^
      mixed ^ signedComparison;
  }
}
"""
        inputs = [[], [0], [1, 127, 128, 255], [32767, 32768, 65535, 65536],
                  [2147483647, 2147483648, 4294967295]]
        with tempfile.TemporaryDirectory(prefix="refine-scalars-") as directory:
            metadata, source = self.make_input(directory, source_text)
            inspected = subprocess.run(
                [self.dotnet, str(frontend.DLL), "--zig", self.zig, str(metadata)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=90,
            )
            self.assertEqual(inspected.returncode, 0, inspected.stdout + inspected.stderr)
            self.assertIn("entryId", json.loads(inspected.stdout))
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
theorem scalarComplexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 10000 1
  intro n hn
  simp [program, growth, budget, Index.upper, Index.work, Word.work,
    SignedIndex.work, Scalar.work, ScalarOp.primitive, ScalarOp.indexPrimitive,
    eventWork, unitCost]
  omega
#print axioms scalarComplexity
def scalarInputs : List (List (BitVec 32)) := """ + json.dumps(inputs) + """
def scalarCases : IO Unit := do
  for values in scalarInputs do
    let initial : State :=
      { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }
    let result := run unitCost values.length [] program initial
    let output := (List.range values.length).map (fun i => (result.1.mem i).toNat)
    IO.println s!"SCALAR|{values.map BitVec.toNat}|{output}|{result.2}"
#eval scalarCases
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=240,
            )
            output = checked.stdout + checked.stderr
            self.assertEqual(checked.returncode, 0, output)
            self.assertNotIn("sorryAx", output)
            audit = re.search(r"depends on axioms: \[([^\]]*)\]", output)
            self.assertIsNotNone(audit, output)
            self.assertLessEqual(set(audit.group(1).split(", ")), STANDARD_AXIOMS)
            cases = []
            for line in checked.stdout.splitlines():
                if line.startswith("SCALAR|"):
                    _, values, result, cost = line.split("|")
                    cases.append({"entry": "sample", "input": json.loads(values),
                                  "output": json.loads(result), "cost": int(cost)})
            self.assertEqual([case["input"] for case in cases], inputs)
            self.compare_c(cases, [source], directory)

    def test_scalar_marked_arithmetic_ignores_unsigned_promotions(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Abstract execution integration requires Lake")
        source_text = """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  for (refine_index i=0; i<n; ++i) {
    int negative = -1;
    refine_index k = n - 5;
    unsigned long long largest = 18446744073709551615ULL;
    refine_index big = largest;
    refine_index castBig = (refine_index)largest;
    const refine_index constBig = (refine_index)largest;
    refine_index assigned = 0;
    assigned = largest;
    assigned += 1ULL;
    if (big > 0 && castBig > 0 && constBig > 0 && assigned > largest &&
        (k + 0ULL) + negative < 0)
      values[i] = (unsigned)k;
    else
      values[i] = 77u;
  }
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-scalar-marked-") as directory:
            metadata, _ = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def zeroState : State := { mem := fun _ => 0, locals := fun _ => 0 }
#guard ((run unitCost 1 [] program zeroState).1.mem 0).toNat == 4294967292
#guard ((run unitCost 6 [] program zeroState).1.mem 0).toNat == 77
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_noncanonical_or_effectful_loops_are_rejected(self):
        bodies = [
            "for (refine_index i=0; i<n; ++i) { unsigned *p=(unsigned *)1; p[i]=1; }",
            "refine_index a[n + 1]; a[0] = 1; values[0] = (unsigned)a[0];",
            "refine_index a[2][n]; a[1][0] = 1; values[0] = (unsigned)a[1][0];",
            "refine_index a[1]; unsigned *p = (unsigned *)a; values[0] = *p;",
            "struct Cell { int x; }; { struct Cell { int y; };"
            " struct Cell c; c.y = 1; values[0] = c.y; }",
        ]
        with tempfile.TemporaryDirectory(prefix="refine-reject-") as directory:
            for body in bodies:
                with self.subTest(body=body):
                    path, source = self.make_input(
                        directory, "typedef long long refine_index;\n"
                        "void sample(unsigned *values, refine_index n) {\n" + body + "\n}",
                    )
                    self.assertIn(str(source) + ":3:", self.emit(path, expected=1))

    def check_binary64_fixture(self, source_text, cases, lean_checks, **metadata_changes):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        with tempfile.TemporaryDirectory(prefix="refine-binary64-") as directory:
            metadata, source = self.make_input(
                directory, "typedef long long refine_index;\n" + source_text,
                **metadata_changes,
            )
            generated = self.emit(metadata)
            self.assertIn("def program : Flow", generated)
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
""" + lean_checks, encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.compare_c(cases, [source], directory)

    def test_binary64_arithmetic_comparisons_and_conversions_match_c(self):
        source = """void sample(unsigned *values, refine_index n) {
  double z = values[0] == 0 ? -0.0 : +0.0;
  double d = values[1];
  double nan = d / d;
  double tiny = 0x1p-1074;
  double max = 0x1.fffffffffffffp+1023;
  double inf = max + max;
  values[0] = (z == 0.0) + 2u * !z + 4u * (1.0 / z < 0) + 8u * (_Bool)z;
  values[1] = (nan != nan) + 2u * (nan == nan) + 4u * (nan < 0) + 8u * (nan <= 0)
      + 16u * (nan > 0) + 32u * (nan >= 0) + 64u * (_Bool)nan;
  if (nan) values[1] += 128u;
  values[2] = (tiny > 0) + 2u * (tiny / 2 == 0) + 4u * (tiny + tiny == 0x1p-1073)
      + 8u * (0x0.0000000000003p-1022 / 2 == 0x1p-1073);
  values[3] = (max < inf) + 2u * (inf == 1.0 / d) + 4u * (-inf == -1.0 / d)
      + 8u * (inf > -inf);
  double a = 0x1.0000000000001p0, b = 0x1.ffffffffffffep-1;
  values[4] = (a * b - 1.0 == 0) + 2u * (a > 1.0) + 4u * (b < 1.0);
  values[5] = ((int)-3.9 == -3) + 2u * ((unsigned)-0.9 == 0)
      + 4u * ((refine_index)-3.75 == -3);
  values[6] = ((unsigned long long)0x1.fffffffffffffp63 == 18446744073709549568ULL)
      + 2u * ((long long)-0x1p63 == (-9223372036854775807LL - 1))
      + 4u * ((double)18446744073709551615ULL == 0x1p64)
      + 8u * ((double)9007199254740993LL == 0x1p53);
  values[7] = ((refine_index)(double)n == n) + 2u * (n + 0.5 > (double)n);
  if (z && ++values[8]) values[8] += 4u;
  if (nan || ++values[8]) values[8] += 8u;
  while (z) values[8] += 16u;
  int s = -5; s *= 1.5;
  unsigned u = 7u; u -= 0.25;
  _Bool truth = 1; truth *= 0.5;
  values[9] = (s == -7) + 2u * (u == 6u) + 4u * truth;
}
"""
        cases = [{"entry": "sample", "input": [sign] + [0] * 9,
                  "output": [7 if sign == 0 else 3, 193, 15, 15, 7, 7, 15, 3, 8, 7]}
                 for sign in (0, 1)]
        checks = """
def observeBinary64 (first n : Nat) :=
  let s : State := { mem := fun i => if i = 0 then BitVec.ofNat 32 first else 0,
                     locals := fun _ => 0 }
  (Flow.execute unitCost n [] 512 program s).map
    (fun r => (List.range 10).map (fun i => (r.state.mem i).toNat))
""" + "\n".join(f"#guard observeBinary64 {c['input'][0]} 10 == some {c['output']}"
                for c in cases) + """
#guard (observeBinary64 0 (2 ^ 70)).map (fun out => out[7]!) == some 1
"""
        self.check_binary64_fixture(source, cases, checks)

    def test_binary64_array_struct_and_calls_match_c_bit_for_bit(self):
        source = """typedef double Real;
struct Row { unsigned flag; Real values[3]; Real k; };
Real half(Real x) { return x / 2; }
void sample(Real *values, refine_index n) {
  struct Row r = {7u, {values[0], values[1]}};
  struct Row copy = r;
  Real *q = copy.values;
  refine_index i = 0;
  values[0] = q[i++]++;
  values[1] = ++q[i++];
  *(q + 0) *= -2.0;
  values[2] = q[0];
  values[3] = copy.values[2] + (copy.flag == 7u ? half(values[3]) : 0.0);
  values[4] = copy.k;
  values[5] = values[5] ? half(q[1]) : -0.0;
  values[6] = values[6] && half(q[0]);
  values[7] = values[7] != 0 ? -values[7] : 1.0;
}
"""
        def bits(values):
            return [int.from_bytes(struct.pack("<d", v), "little") for v in values]

        inputs = [bits([-0.0, 3.25, 1.0, 9.0, -7.0, -0.0, -0.0, float("inf")]),
                  bits([2.0, -0.75, 1.0, 0.5, -7.0, 1.0, -1.0, 0.0])]
        outputs = [bits([-0.0, 4.25, -2.0, 4.5, 0.0, -0.0, 0.0, -float("inf")]),
                   bits([2.0, 0.25, -6.0, 0.25, 0.0, 0.125, 1.0, 1.0])]
        cases = [{"entry": "sample", "binary64": True, "input": list(map(str, initial)),
                  "output": list(map(str, expected))}
                 for initial, expected in zip(inputs, outputs)]
        checks = """
def observeDoubleArray (initial : List UInt64) :=
  let heap : Memory := { cells := fun a =>
    if a.allocation = 0 then .binary64 (initial[a.offset.toNat / 8]?.getD 0)
    else .uninitialized }
  let s : State := { mem := fun _ => 0, locals := fun _ => 0, heap := heap, inputIsWord := false }
  (Flow.execute unitCost initial.length [] 512 program s).map (fun r =>
    (List.range initial.length).map (fun i =>
      match r.state.readMemory (Address.input 0 (8 * (i : Int))) with
      | .binary64 bits => some bits
      | _ => none))
""" + "\n".join(f"#guard observeDoubleArray {initial} == some [{', '.join(f'some {v}' for v in expected)}]"
                for initial, expected in zip(inputs, outputs)) + "\n"
        self.check_binary64_fixture(
            source, cases, checks,
            arrays={"values": {"element_type": "double", "access": "read_write",
                               "length_parameter": "n"}},
        )

    def test_allocation_array_and_recursive_linked_list_match_c(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        array = """void sample(unsigned *values, refine_index n) {
  unsigned *p = malloc((n + 1) * sizeof(*(unsigned *)malloc(4)));
  unsigned *q = (unsigned *)malloc(0);
  unsigned distinct = p != q;
  free(q);
  if (n < 0 && malloc(sizeof *p)) return;
  for (refine_index i = 0; i < n; ++i) p[i] = values[i] + 1;
  p[n] = 17;
  for (refine_index i = 0; i < n; ++i) values[i] = p[i] + p[n];
  unsigned *again = malloc(sizeof *again);
  if (n > 0) {
    *again = p[0];
    if (distinct) values[0] += *again;
  }
  free(p);
  free(again);
  free(0);
}
"""
        linked = """struct Node { unsigned value; struct Node *next; };
static struct Node *build(unsigned *values, refine_index k) {
  if (k <= 0) return 0;
  size_t bytes = sizeof(struct Node);
  struct Node *node = (struct Node *)malloc(bytes);
  node->value = values[k - 1] + 2;
  node->next = build(values, k - 1);
  return node;
}
void sample(unsigned *values, refine_index n) {
  struct Node *head = build(values, n);
  refine_index i = 0;
  while (head) {
    struct Node *next = head->next;
    head->value++;
    values[i++] = head->value;
    free((void *)head);
    head = next;
  }
}
"""
        fixture_inputs = [[], [9], [1, 2, 4294967295, 5]]

        def array_output(values):
            return [(value + 18 + (value + 1 if i == 0 else 0)) % (2 ** 32)
                    for i, value in enumerate(values)]

        with tempfile.TemporaryDirectory(prefix="refine-allocation-") as directory:
            runtime = Path(directory) / "runtime.c"
            runtime.write_text("""#include "refine_alloc.h"
/* Fresh Wasm pages suffice for the small, success-only comparison cases. */
void *malloc(size_t bytes) {
  return (void *)(__builtin_wasm_memory_grow(0, 1 + bytes / 65536) * 65536);
}
void free(void *address) { (void)address; }
""", encoding="utf-8")
            fixtures = [
                ("array", array, array_output, lambda _: 3),
                ("recursive list", linked, lambda values: [(v + 3) % (2 ** 32) for v in values[::-1]], len),
            ]
            for name, body, expected, allocations in fixtures:
                with self.subTest(fixture=name):
                    metadata, source = self.make_input(
                        directory, '#include "refine_alloc.h"\n'
                        "typedef long long refine_index;\n" + body,
                    )
                    generated = self.emit(metadata)
                    self.assertIn(".allocate ", generated)
                    self.assertIn(".deallocate ", generated)
                    cases = [{"entry": "sample", "input": values, "output": expected(values)}
                             for values in fixture_inputs]
                    script = Path(directory) / "Generated.lean"
                    checks = """
open Refine.HighLevel Refine.Generated.F_sample
def observeAllocated (input : List (BitVec 32)) :=
  let s : State := { mem := fun i => input[i]?.getD 0, locals := fun _ => 0 }
  (Flow.execute unitCost input.length [] 512 program s).map (fun r =>
    let allocated := r.state.allocations.next
    let allFreed := (List.range allocated).all
      (fun block => (r.state.allocations.liveSize (Address.allocated block).allocation).isNone)
    ((List.range input.length).map (fun i => (r.state.mem i).toNat), allocated, allFreed))
"""
                    script.write_text(generated + checks + "\n".join(
                        f"#guard observeAllocated {c['input']} == "
                        f"some ({c['output']}, {allocations(c['input'])}, true)"
                        for c in cases
                    ) + "\n", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    self.compare_c(cases, [source, runtime], directory, include_dirs=[ROOT / "include"])

    def test_allocation_runtime_requires_the_project_declaration_and_direct_call(self):
        with tempfile.TemporaryDirectory(prefix="refine-allocation-decls-") as directory:
            body = """typedef long long refine_index;
void sample(unsigned *values, refine_index n) { (void)malloc(4); }
"""
            metadata, _ = self.make_input(directory, "extern void *malloc(__SIZE_TYPE__);\n" + body)
            self.assertIn("internal function definition", self.emit(metadata, expected=1))
            metadata, _ = self.make_input(directory, """#include "refine_alloc.h"
typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  void *(*allocate)(size_t) = malloc;
  (void)allocate(4);
}
""")
            self.assertIn("requires a direct call", self.emit(metadata, expected=1))

    def test_typed_memory_aliases_structs_and_mutable_indices(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        examples = [
            ("""struct Pair { refine_index k; unsigned *p; };
void sample(unsigned *values, refine_index n) {
  refine_index a[3] = {1, 2, 3};
  struct Pair pairs[2];
  refine_index *q = &a[1];
  pairs[0].k = *q;
  pairs[0].p = values;
  pairs[1] = pairs[0];
  if (n > 0) pairs[0].p[n - 1] = (unsigned)pairs[1].k;
}""", lambda n: [5] * (n - 1) + [2]),
            ("""void sample(unsigned *values, refine_index n) {
  refine_index i = 0;
  while (i < n) values[i++] += 2;
}""", lambda n: [7] * n),
            ("""void sample(unsigned *values, refine_index n) {
  refine_index i = n;
  while (i > 0) { i--; values[i] = values[i] + (unsigned)i; }
}""", lambda n: [5 + i for i in range(n)]),
            ("""void sample(unsigned *values, refine_index n) {
  refine_index a[n];
  refine_index i = 0;
  while (i < n) { a[i] = i + 2; i++; }
  i = 0;
  while (i < n) { values[i] = (unsigned)a[i]; i++; }
}""", lambda n: [i + 2 for i in range(n)]),
            ("""void sample(unsigned *values, refine_index n) {
  refine_index a[2] = {-4, 8};
  refine_index *p = a;
  refine_index *q = p;
  (*q)++;
  values[0] = (unsigned)*p;
  p++;
  *p += 3;
  if (n > 1) values[1] = (unsigned)a[1];
}""", lambda n: [4294967293] + ([11] if n > 1 else []) + [5] * max(0, n - 2)),
            ("""struct Cell { refine_index k; unsigned *p; };
void sample(unsigned *values, refine_index n) {
  struct Cell cells[2];
  struct Cell *p = cells;
  p->k = 3;
  p->p = values;
  p++;
  p->k = 4;
  (p - 1)->p[0] = (unsigned)(p->k + (p - 1)->k);
}""", lambda n: [7] + [5] * (n - 1)),
            ("""void sample(unsigned *values, refine_index n) {
  refine_index a[4] = {5, [2] = 9};
  values[0] = (unsigned)(a[0] + a[1] + a[2] + a[3]);
}""", lambda n: [14] + [5] * (n - 1)),
            ("""void sample(unsigned *values, refine_index n) {
  unsigned *p = values;
  unsigned *q = p + n - 1;
  q -= n - 1;
  if (q == p && q <= p) values[0] = (unsigned)((p + n) - q);
}""", lambda n: [n] + [5] * (n - 1)),
            ("""void sample(unsigned *values, refine_index n) {
  unsigned *p = n > 1 ? values : 0;
  if (p) p[0] = 8; else values[0] = 6;
}""", lambda n: [8 if n > 1 else 6] + [5] * (n - 1)),
            ("""void sample(unsigned *values, refine_index n) {
  unsigned *p = values;
  refine_index i = 0;
  0[p] = 7;
  (i++, p)[0] += 1;
  values[0] += (unsigned)i;
}""", lambda n: [9] + [5] * (n - 1)),
            ("""void sample(unsigned *values, refine_index n) {
  refine_index a[2][3] = {{1, 2, 3}, {4, 5, 6}};
  a[1][2] += a[0][1];
  values[0] = (unsigned)a[1][2];
}""", lambda n: [8] + [5] * (n - 1)),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-memory-") as directory:
            for body, expected in examples:
                with self.subTest(body=body):
                    metadata, source = self.make_input(
                        directory, "typedef long long refine_index;\n" + body + "\n",
                    )
                    generated = self.emit(metadata)
                    self.assertIn("def program : Flow", generated)
                    cases = [{"entry": "sample", "input": [5] * n, "output": expected(n), "cost": 0}
                             for n in (1, 2, 4)]
                    script = Path(directory) / "Generated.lean"
                    script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 5, locals := fun _ => 0 }
""" + "\n".join(
                        "#guard ((Flow.execute unitCost " + str(len(case["input"])) +
                        " [] 512 program initial).map (fun r => (List.range " +
                        str(len(case["input"])) +
                        ").map (fun i => (r.state.mem i).toNat))) == some " +
                        json.dumps(case["output"])
                        for case in cases
                    ) + "\n", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    self.compare_c(cases, [source], directory)

    def test_marked_memory_preserves_unbounded_values_through_aliases(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Execution integration requires Lake")
        with tempfile.TemporaryDirectory(prefix="refine-marked-memory-") as directory:
            metadata, _ = self.make_input(
                directory, "typedef long long refine_index;\n"
                "void sample(unsigned *values, refine_index n) {\n"
                " refine_index a[2]; refine_index *p = a;\n"
                " p[0] = n * n; p[1] = -n; p[0] += 1; p[1]--;\n"
                " values[0] = p[0] > n && p[1] < -n;\n}\n",
            )
            generated = self.emit(metadata)
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#guard ((Flow.execute unitCost (2 ^ 70) [] 512 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 1
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_typed_input_arrays_match_c(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        examples = [
            ("refine_index", "typedef refine_index index_alias;\n"
             "void sample(index_alias *values, refine_index n) { values[0] += 3; }\n"),
            ("struct Cell", "struct Cell { refine_index k; unsigned *p; };\n"
             "void sample(struct Cell *values, refine_index n) {"
             " refine_index *p = &values[0].k; *p += 3; }\n"),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-input-memory-") as directory:
            for element, source_text in examples:
                with self.subTest(element=element):
                    metadata, source = self.make_input(
                        directory, "typedef long long refine_index;\n" + source_text,
                        arrays={"values": {"length_parameter": "n", "element_type": element,
                                           "access": "read_write"}},
                    )
                    generated = self.emit(metadata)
                    script = Path(directory) / "Generated.lean"
                    script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State :=
  { mem := fun _ => 0, locals := fun _ => 0, inputIsWord := false,
    heap := { cells := fun a => if a = ⟨0, 0⟩ then .index (-5) else .uninitialized } }
#guard ((Flow.execute unitCost 1 [] 512 program initial).map
  (fun r => r.state.readMemory ⟨0, 0⟩)) == some (.index (-2))
""", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    wasm = Path(directory) / "reference.wasm"
                    compiled = subprocess.run(
                        [self.zig, "cc", *TARGET_FLAGS, "-O2", "-nostdlib", "-Wl,--no-entry",
                         "-Wl,--export=sample", str(source), "-o", str(wasm)],
                        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=90,
                    )
                    self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
                    compared = subprocess.run(
                        [node, "-e", """
const fs = require("fs");
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
const memory = new DataView(e.memory.buffer);
memory.setBigInt64(16, -5n, true);
e.sample(16, 1n);
if (memory.getBigInt64(16, true) !== -2n) throw Error("C result differs");
""", str(wasm)], capture_output=True, text=True, encoding="utf-8", timeout=60,
                    )
                    self.assertEqual(compared.returncode, 0, compared.stdout + compared.stderr)

    def test_input_pointer_aliases_external_allocation(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        with tempfile.TemporaryDirectory(prefix="refine-input-alias-") as directory:
            metadata, source = self.make_input(
                directory, "typedef long long refine_index;\n"
                "struct Cell { refine_index *p; };\n"
                "void sample(struct Cell *values, refine_index n) { *values[0].p += 3; }\n",
                arrays={"values": {"length_parameter": "n", "element_type": "struct Cell",
                                   "access": "read_write"}},
            )
            generated = self.emit(metadata)
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State :=
  { mem := fun _ => 0, locals := fun _ => 0, inputIsWord := false,
    heap := { cells := fun a =>
      if a = Address.input 0 0 then .pointer (some (Address.input 1 0))
      else if a = Address.input 1 0 then .index (-5) else .uninitialized } }
#guard ((Flow.execute unitCost 1 [] 512 program initial).map
  (fun r => r.state.readMemory (Address.input 1 0))) == some (.index (-2))
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            wasm = Path(directory) / "reference.wasm"
            compiled = subprocess.run(
                [self.zig, "cc", *TARGET_FLAGS, "-O2", "-nostdlib", "-Wl,--no-entry",
                 "-Wl,--export=sample", str(source), "-o", str(wasm)],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=90,
            )
            self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            compared = subprocess.run(
                [node, "-e", """
const fs = require("fs");
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[1]))).exports;
const memory = new DataView(e.memory.buffer);
memory.setUint32(16, 32, true);
memory.setBigInt64(32, -5n, true);
e.sample(16, 1n);
if (memory.getBigInt64(32, true) !== -2n) throw Error("C result differs");
""", str(wasm)], capture_output=True, text=True, encoding="utf-8", timeout=60,
            )
            self.assertEqual(compared.returncode, 0, compared.stdout + compared.stderr)

    def test_function_calls_callbacks_structs_and_sequencing(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
struct Pair { refine_index k; unsigned *p; };
struct Ops { refine_index (*f)(refine_index); };
refine_index inc(refine_index x) { return x + 1; }
refine_index apply(refine_index (*f)(refine_index), refine_index x) {
  return f(x) + f(x);
}
void store(struct Pair p) { p.p[0] = (unsigned)p.k; p.k = 0; }
int adjust(unsigned *p) { p[0]++; return 1; }
void sample(unsigned *values, refine_index n) {
  struct Ops ops = {inc};
  struct Pair p = {n, values};
  p.k = apply(ops.f, p.k);
  store(p);
  if (n > 1 && adjust(values)) values[0] += 3;
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-functions-") as directory:
            metadata, source = self.make_input(directory, source_text)
            generated = self.emit(metadata)
            cases = [{"entry": "sample", "input": [5] * n,
                      "output": [2 * (n + 1) + (4 if n > 1 else 0)] + [5] * (n - 1),
                      "cost": 0} for n in (1, 2, 4)]
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 5, locals := fun _ => 0 }
""" + "\n".join(
                "#guard ((Flow.execute unitCost " + str(len(case["input"])) +
                " [] 1024 program initial).map (fun r => (List.range " +
                str(len(case["input"])) +
                ").map (fun i => (r.state.mem i).toNat))) == some " +
                json.dumps(case["output"]) for case in cases
            ) + "\n", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.compare_c(cases, [source], directory)

    def test_marked_function_values_are_unbounded(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Execution integration requires Lake")
        source_text = """typedef long long refine_index;
typedef refine_index index_alias;
index_alias next(index_alias x) { return x + 1; }
refine_index negative(refine_index x) { return -x; }
refine_index echo(refine_index x) { return x; }
void sample(unsigned *values, refine_index n) {
  index_alias a = next(n);
  refine_index b = echo(negative(a));
  values[0] = a > n && b < -n;
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-call-marked-") as directory:
            metadata, _ = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#guard ((Flow.execute unitCost (2 ^ 70) [] 1024 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 1
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_function_call_short_circuit_conditional_and_loop(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        examples = [
            ("""typedef long long refine_index;
int tick(unsigned *p, int value) { (*p)++; return value; }
void sample(unsigned *values, refine_index n) {
  unsigned i = 0;
  unsigned a = n > 1 && tick(values, 1);
  unsigned b = n > 1 ? tick(values, 2) : tick(values, 3);
  unsigned c = (i++, tick(values, (int)i));
  values[0] += a + b + c + i;
}""", lambda n: [13 if n > 1 else 12] + [5] * (n - 1)),
            ("""typedef long long refine_index;
int below(refine_index *p, refine_index n) { return (*p)++ < n; }
void sample(unsigned *values, refine_index n) {
  refine_index i = 0;
  while (below(&i, n)) values[i - 1]++;
}""", lambda n: [6] * n),
            ("""typedef long long refine_index;
int below(refine_index *p, refine_index n) { return (*p)++ < n; }
int keep(refine_index p, refine_index n) { return p < n; }
void sample(unsigned *values, refine_index n) {
  refine_index i = 0;
  for (; below(&i, n); values[i - 1]++) { continue; }
  i = 0;
  do { values[i++]++; } while (keep(i, n));
}""", lambda n: [7] * n),
            ("""typedef long long refine_index;
typedef refine_index index_alias;
typedef refine_index (*Callback)(refine_index);
index_alias increment(index_alias value) { return value + 1; }
index_alias apply(Callback callback, index_alias value) { return (*callback)(value); }
void sample(unsigned *values, refine_index n) {
  Callback callback = increment;
  values[0] = (unsigned)apply(callback, n);
}""", lambda n: [n + 1] + [5] * (n - 1)),
            ("""typedef long long refine_index;
struct Pair { refine_index k; unsigned *p; };
unsigned *identity(unsigned *p) { return p; }
struct Pair make(unsigned *p, refine_index n) {
  struct Pair result = {n, p}; return result;
}
void sample(unsigned *values, refine_index n) {
  struct Pair pair = make(identity(values), n);
  *pair.p = (unsigned)pair.k;
}""", lambda n: [n] + [5] * (n - 1)),
            ("""typedef long long refine_index;
refine_index add(refine_index value, unsigned other) { return value + other; }
unsigned narrow(refine_index value) { return (unsigned)value; }
void sample(unsigned *values, refine_index n) {
  values[0] = narrow(add(-n, 3u));
}""", lambda n: [(3 - n) % (2 ** 32)] + [5] * (n - 1)),
            ("""typedef long long refine_index;
void touch(unsigned *p) { ++*p; }
void sample(unsigned *values, refine_index n) {
  ((void)touch(values), values[0]++);
}""", lambda n: [7] + [5] * (n - 1)),
            ("""typedef long long refine_index;
void touch(unsigned *p) { ++*p; }
void sample(unsigned *values, refine_index n) {
  n > 1 ? touch(values) : touch(values);
  ((void)touch(values), (void)touch(values));
}""", lambda n: [8] + [5] * (n - 1)),
            ("""typedef long long refine_index;
refine_index change(refine_index x);
refine_index change(refine_index x) {
  refine_index result = x;
  { refine_index x = 5; result += x; }
  return result;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)change(n);
}""", lambda n: [n + 5] + [5] * (n - 1)),
            ("""typedef long long refine_index;
refine_index inc(refine_index x) { return x + 1; }
refine_index (*get(void))(refine_index) { return inc; }
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)get()(n);
}""", lambda n: [n + 1] + [5] * (n - 1)),
            ("""typedef long long refine_index;
signed int add_one(signed int x) { return x + 1; }
int invoke(int (*f)(int), int value) { return f(value); }
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)invoke(add_one, (int)n);
}""", lambda n: [n + 1] + [5] * (n - 1)),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-call-sequence-") as directory:
            for source_text, expected in examples:
                with self.subTest(source=source_text):
                    metadata, source = self.make_input(directory, source_text)
                    generated = self.emit(metadata)
                    cases = [{"entry": "sample", "input": [5] * n,
                              "output": expected(n), "cost": 0} for n in (1, 2, 4)]
                    script = Path(directory) / "Generated.lean"
                    script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 5, locals := fun _ => 0 }
""" + "\n".join(
                        "#guard ((Flow.execute unitCost " + str(len(case["input"])) +
                        " [] 1024 program initial).map (fun r => (List.range " +
                        str(len(case["input"])) +
                        ").map (fun i => (r.state.mem i).toNat))) == some " +
                        json.dumps(case["output"]) for case in cases
                    ) + "\n", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    self.compare_c(cases, [source], directory)

    def test_recursive_frames_match_c(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
struct Result { refine_index total; unsigned *out; };
struct Result odd(refine_index k, refine_index *parent, unsigned *out);
struct Result even(refine_index k, refine_index *parent, unsigned *out) {
  refine_index local = k + 2;
  *parent += 2;
  struct Result r = {0, out};
  if (k > 0) r = odd(k - 1, &local, out);
  r.total += local;
  return r;
}
struct Result odd(refine_index k, refine_index *parent, unsigned *out) {
  refine_index local = k + 2;
  *parent += 3;
  struct Result r = {0, out};
  if (k > 0) r = even(k - 1, &local, out);
  r.total += local;
  return r;
}
refine_index twice(refine_index k, refine_index x) {
  if (k <= 0) return x;
  return twice(k - 1, x) + twice(k - 1, x);
}
void sample(unsigned *values, refine_index n) {
  if (values[0] == 99u) {
    values[0] = twice(3, -n) < -n;
    return;
  }
  if (n > 2) sample(values, n - 1);
  refine_index root = 0;
  struct Result result = even(n, &root, values);
  *result.out += (unsigned)(result.total + root);
  values[1] = (unsigned)(twice(3, -n) + 8*n + 1);
}
"""
        def total(n):
            return sum(k + 2 for k in range(n + 1)) + 2 + 3 * ((n + 1) // 2) + 2 * (n // 2)

        with tempfile.TemporaryDirectory(prefix="refine-recursive-frames-") as directory:
            metadata, source = self.make_input(directory, source_text)
            generated = self.emit(metadata)
            self.assertIn(".linked functions", generated)
            cases = [{"entry": "sample", "input": [0] * n, "cost": 0,
                      "output": [sum(total(i) for i in range(2, n + 1)), 1] + [0] * (n - 2)}
                     for n in (2, 4, 9)]
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
def observed (n fuel : Nat) :=
  (Flow.execute unitCost n [] fuel program initial).map
    (fun r => ((r.state.mem 0).toNat, (r.state.mem 1).toNat))
""" + "\n".join(
                f"#eval observed {len(case['input'])} 300 == some ({case['output'][0]}, 1)"
                for case in cases
            ) + """
#eval (observed 9 4).isNone
#eval observed 9 600 == observed 9 300
#eval ((Flow.execute unitCost (2 ^ 70) [] 300 program
  { initial with mem := fun _ => 99 }).map (fun r => (r.state.mem 0).toNat)) == some 1
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"] * (len(cases) + 3))
            self.compare_c(cases, [source], directory)

    def test_nonrecursive_wrapper_is_not_an_indirect_target(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
struct Ops { int (*f)(int); };
int first(int x) { return x + 1; }
int invoke(int (*f)(int), int x) { return f(x); }
int relay(int (*f)(int), int x) { return invoke(f, x); }
int relay_struct(struct Ops ops, int x) {
  int (*target)(int) = ops.f;
  return relay(target, x);
}
int wrapper(int x) {
  struct Ops ops = { first };
  struct Ops *alias = &ops;
  return relay_struct(ops, x) + (*alias->f)(x);
}
void sample(unsigned *values, refine_index n) {
  int (*unused)(int) = wrapper;
  values[0] = (unsigned)wrapper((int)n);
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-call-wrapper-") as directory:
            metadata, source = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#eval ((Flow.execute unitCost 1 [] 1024 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 4
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"])
            self.compare_c([{"entry": "sample", "input": [0], "output": [4], "cost": 0}],
                           [source], directory)

    def test_callback_analysis_includes_all_callers(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
int first(int x) { return x + 1; }
int second(int x) { return x + 2; }
int invoke(int (*f)(int), int x) { return f(x); }
int wrapper(int x) { return invoke(first, x); }
int other(int x) { return invoke(x > 0 ? second : first, x); }
void sample(unsigned *values, refine_index n) {
  int (*unused)(int) = wrapper;
  values[0] = (unsigned)wrapper((int)n - 1);
  values[1] = (unsigned)other((int)n);
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-call-targets-") as directory:
            metadata, source = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#eval ((Flow.execute unitCost 2 [] 1024 program initial).map
  (fun r => [(r.state.mem 0).toNat, (r.state.mem 1).toNat])) == some [2, 4]
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"])
            self.compare_c([{"entry": "sample", "input": [0, 0], "output": [2, 4], "cost": 0}],
                           [source], directory)

    def test_returned_callback_does_not_create_false_cycle(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
int first(int x) { return x + 1; }
int (*get(void))(int) { return first; }
int wrapper(int x) { return get()(x); }
void sample(unsigned *values, refine_index n) {
  int (*unused)(int) = wrapper;
  values[0] = (unsigned)wrapper((int)n);
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-returned-callback-") as directory:
            metadata, source = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#eval ((Flow.execute unitCost 1 [] 1024 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 2
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"])
            self.compare_c([{"entry": "sample", "input": [0], "output": [2], "cost": 0}],
                           [source], directory)

    def test_assigned_callback_targets_are_all_considered(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
struct Ops { int (*f)(int); };
int first(int x) { return x + 1; }
int second(int x) { return x + 2; }
int call_ops(struct Ops ops, int x) {
  struct Ops backup = { first };
  if (x > 2) ops = backup;
  return ops.f(x);
}
int wrapper(int x) {
  struct Ops ops;
  struct Ops *writer = &ops;
  struct Ops replacement = { second };
  int (*target)(int);
  ops.f = first;
  target = first;
  if (x > 1) { writer->f = second; target = second; }
  if (x > 1) ops = replacement;
  return call_ops(ops, x) + target(x);
}
void sample(unsigned *values, refine_index n) {
  int (*unused)(int) = wrapper;
  values[0] = (unsigned)wrapper((int)n - 2);
  values[1] = (unsigned)wrapper((int)n - 1);
  values[2] = (unsigned)wrapper((int)n);
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-assigned-callback-") as directory:
            metadata, source = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#eval ((Flow.execute unitCost 3 [] 1024 program initial).map
  (fun r => [(r.state.mem 0).toNat, (r.state.mem 1).toNat,
    (r.state.mem 2).toNat])) == some [4, 8, 9]
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"])
            self.compare_c([{"entry": "sample", "input": [0, 0, 0], "output": [4, 8, 9], "cost": 0}],
                           [source], directory)

    def test_recursive_callback_dispatch(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
struct Ops { int (*f)(int); };
int first(int x) { return x + 1; }
int recursive(int x);
void set(struct Ops *ops, int (*f)(int)) { ops->f = f; }
int safe(int x) {
  struct Ops ops = { first };
  set(&ops, first);
  return ops.f(x);
}
int recursive(int x) {
  struct Ops ops = { first };
  set(&ops, x ? recursive : first);
  return x ? ops.f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  int (*unused)(int) = safe;
  values[0] = values[0] ? (unsigned)recursive((int)n) :
    (unsigned)(safe((int)n) + safe((int)n + 1));
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-recursive-callback-") as directory:
            metadata, source = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial (value : BitVec 32) : State :=
  { mem := fun i => if i = 0 then value else 0, locals := fun _ => 0 }
#eval ((Flow.execute unitCost 1 [] 1024 program (initial 0)).map
  (fun r => (r.state.mem 0).toNat)) == some 5
#eval ((Flow.execute unitCost 1 [] 1024 program (initial 1)).map
  (fun r => (r.state.mem 0).toNat)) == some 0
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true", "true"])
            self.compare_c([{"entry": "sample", "input": [0], "output": [5], "cost": 0},
                            {"entry": "sample", "input": [1], "output": [0], "cost": 0}],
                           [source], directory)

    def test_indirect_recursion_executes(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Execution integration requires Lake")
        examples = [
            """typedef long long refine_index;
int recurse(int x);
int (*get(void))(int) { return recurse; }
int recurse(int x) { return x ? get()(x - 1) : 0; }
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
int recurse(int x);
int invoke(int (*f)(int), int x) { return f(x); }
int recurse(int x) { return x ? invoke(recurse, x - 1) : 0; }
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)invoke(recurse, (int)n);
}
""",
            """typedef long long refine_index;
int recurse(int x);
int first(int x) { return x; }
int invoke(int (*f)(int), int x) { f = recurse; return f(x); }
int recurse(int x) { return x ? invoke(first, x - 1) : 0; }
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)invoke(first, (int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
int recurse(int x) {
  struct Ops ops = { first };
  ops.f = recurse;
  return x ? ops.f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int recurse(int x) {
  struct Ops ops;
  ops.f = recurse;
  return x ? ops.f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
int recurse(int x);
int recurse(int x) {
  int (*target)(int);
  target = recurse;
  return x ? target(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
int recurse(int x) {
  struct Ops ops = { first };
  struct Ops other = { recurse };
  ops = other;
  return x ? ops.f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
int invoke(struct Ops ops, int x) {
  struct Ops other = { recurse };
  ops = other;
  return ops.f(x);
}
int recurse(int x) {
  struct Ops ops = { first };
  return x ? invoke(ops, x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
int invoke(struct Ops ops, int x) { ops.f = recurse; return ops.f(x); }
int recurse(int x) {
  struct Ops ops = { first };
  return x ? invoke(ops, x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
int recurse(int x) {
  struct Ops ops = { first };
  struct Ops *alias = &ops;
  alias->f = recurse;
  return x ? alias->f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
int recurse(int x) {
  struct Ops ops = { first };
  struct Ops *reader = &ops;
  struct Ops *writer = &ops;
  writer->f = recurse;
  return x ? reader->f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
void change(struct Ops *p) { p->f = recurse; }
int recurse(int x) {
  struct Ops ops = { first };
  struct Ops *reader = &ops;
  change(&ops);
  return x ? reader->f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
struct Ops { int (*f)(int); };
int recurse(int x);
int first(int x) { return x; }
int recurse(int x) {
  struct Ops ops = { first };
  struct Ops other = { first };
  struct Ops *writer = &other;
  writer = &ops;
  writer->f = recurse;
  return x ? ops.f(x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
int recurse(int x);
int invoke(int (*f)(int), int x) { return f(x); }
int recurse(int x) {
  int (*target)(int) = recurse;
  return x ? invoke(target, x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
int recurse(int x);
int first(int x) { return x; }
int invoke(int (*f)(int), int x) { return f(x); }
int recurse(int x) {
  int (*target)(int) = first;
  target = recurse;
  return x ? invoke(target, x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
            """typedef long long refine_index;
int recurse(int x);
int first(int x) { return x; }
int invoke(int (*f)(int), int x) { return f(x); }
int recurse(int x) {
  int (*target)(int) = first;
  *(&target) = recurse;
  return x ? invoke(target, x - 1) : 0;
}
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)recurse((int)n);
}
""",
        ]
        with tempfile.TemporaryDirectory(prefix="refine-indirect-recursion-") as directory:
            modules = []
            checks = []
            for index, source in enumerate(examples):
                with self.subTest(source=source):
                    metadata, _ = self.make_input(directory, source)
                    generated = self.emit(metadata)
                    self.assertIn(".linked functions", generated)
                    namespace = f"Refine.Generated.Recursive{index}"
                    generated = generated.replace("import Refine\n", "")
                    generated = generated.replace("Refine.Generated.F_sample", namespace)
                    modules.append(generated)
                    checks.append(
                        f"((Flow.execute unitCost 0 [] 1024 {namespace}.program initial).map "
                        f"(fun r => (r.state.mem 0).toNat) == some 0) && "
                        f"((Flow.execute unitCost 2 [] 1024 {namespace}.program initial).map "
                        f"(fun r => (r.state.mem 0).toNat) == some 0)"
                    )
            script = Path(directory) / "Generated.lean"
            script.write_text("import Refine\n" + "\n".join(modules) + """
open Refine.HighLevel
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#eval [""" + ",\n".join(checks) + """].all id
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"])

    def test_input_function_pointer_keeps_unreferenced_internal_target(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Execution integration requires Lake")
        source_text = """typedef long long refine_index;
struct Ops { int (*f)(int); int result; };
int plus(int x) { return x + 1; }
void sample(struct Ops *values, refine_index n) {
  values[0].result = values[0].f((int)n);
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-input-callback-") as directory:
            metadata, _ = self.make_input(
                directory, source_text,
                arrays={"values": {"length_parameter": "n", "element_type": "struct Ops",
                                   "access": "read_write"}},
            )
            generated = self.emit(metadata)
            target = re.search(
                r"\.pointerEqual \(\.read \(\.address \(Address\.local \d+ 0\)\)\) "
                r"\(\.address \(Address\.local (\d+) 0\)\)", generated,
            )
            self.assertIsNotNone(target, generated)
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State :=
  { mem := fun _ => 0, locals := fun _ => 0, inputIsWord := false,
    heap := { cells := fun a =>
      if a = Address.input 0 0 then .pointer (some (Address.local """ +
                target.group(1) + """ 0)) else .uninitialized } }
#eval ((Flow.execute unitCost 1 [] 1024 program initial).map
  (fun r => (r.state.readMemory (Address.input 0 4)).scalar)) == some 2
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"])

    def test_implicit_and_explicit_return_charge_the_same(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Execution integration requires Lake")
        source_text = """typedef long long refine_index;
void implicit_return(unsigned *p) { (*p)++; }
void explicit_return(unsigned *p) { (*p)++; return; }
void sample(unsigned *values, refine_index n) {
  if (n > 1) implicit_return(values); else explicit_return(values);
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-call-cost-") as directory:
            metadata, _ = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
def observed (n : Nat) :=
  (Flow.execute unitCost n [] 1024 program initial).map (fun r => r.cost)
#guard (observed 1).isSome
#guard observed 1 == observed 2
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_marked_callback_accepts_converted_argument(self):
        lake = shutil.which("lake")
        if not lake:
            self.skipTest("Execution integration requires Lake")
        source_text = """typedef long long refine_index;
refine_index inc(refine_index x) { return x + 1; }
refine_index invoke(refine_index (*f)(refine_index)) { return f(1); }
void sample(unsigned *values, refine_index n) {
  values[0] = (unsigned)invoke(inc);
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-call-conversion-") as directory:
            metadata, _ = self.make_input(directory, source_text)
            script = Path(directory) / "Generated.lean"
            script.write_text(self.emit(metadata) + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 0, locals := fun _ => 0 }
#guard ((Flow.execute unitCost 1 [] 1024 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 2
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_callback_ignores_incompatible_same_size_functions(self):
        lake, node = shutil.which("lake"), shutil.which("node")
        if not (lake and node):
            self.skipTest("Execution integration requires Lake and Node.js")
        source_text = """typedef long long refine_index;
typedef signed int number;
typedef int *IntPtr;
int first(int x) { return x; }
number increment(const number x) { return x + 1; }
long different_return(int x) { return x; }
int different_parameter(long x) { return (int)x; }
int read_int(int *p) { return *p; }
int read_const(int *const p) { return *p + 1; }
int read_typedef(const IntPtr p) { return *p + 2; }
int read_long(long *p) { return (int)*p; }
int read_void(void *p) { return p != 0; }
int read_const_pointee(const int *p) { return *p; }
int read_double_pointer(long **p) { return p != 0; }
typedef int Unary(int);
typedef Unary *unary;
int apply(const unary f) { return f(2); }
int apply_long(int (*f)(long)) { return f(2L); }
typedef int *int_pointer;
int_pointer identity(int *p) { return p; }
const int *const_identity(int *p) { return p; }
int invoke(int (*f)(int), int x) { return f(x); }
int invoke_pointer(int (*f)(int *), int *p) { return f(p); }
int invoke_nested(int (*f)(int (*)(int)), unary arg) { return f(arg); }
int *invoke_return(int *(*f)(int *), int *p) { return f(p); }
void choose(int (**slot)(int), unary f) { *slot = f; }
void sample(unsigned *values, refine_index n) {
  int (*selected)(int) = n > 1 ? increment : first;
  int (*selected_pointer)(int *) = n > 2 ? read_typedef : n > 1 ? read_const : read_int;
  int (*unrelated_nested)(int (*)(long)) = apply_long;
  const int *(*unrelated_return)(int *) = const_identity;
  unary argument = first;
  choose(&argument, increment);
  int value = 7;
  values[0] = (unsigned)(invoke(selected, (int)n) + invoke_pointer(selected_pointer, &value) +
                         invoke_nested(apply, argument) + *invoke_return(identity, &value));
}
"""
        with tempfile.TemporaryDirectory(prefix="refine-call-types-") as directory:
            metadata, source = self.make_input(directory, source_text)
            generated = self.emit(metadata)
            cases = [{"entry": "sample", "input": [5] * n,
                      "output": [n + (1 if n > 1 else 0) +
                                 (2 if n > 2 else 1 if n > 1 else 0) + 17] + [5] * (n - 1),
                      "cost": 0} for n in (1, 2, 4)]
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 5, locals := fun _ => 0 }
""" + "\n".join(
                "#eval ((Flow.execute unitCost " + str(len(case["input"])) +
                " [] 1024 program initial).map (fun r => (List.range " +
                str(len(case["input"])) +
                ").map (fun i => (r.state.mem i).toNat))) == some " +
                json.dumps(case["output"]) for case in cases
            ) + "\n", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertEqual(checked.stdout.splitlines(), ["true"] * len(cases))
            self.compare_c(cases, [source], directory)

    def test_unsafe_function_pointer_cases_are_rejected(self):
        examples = [
            ("""typedef long long refine_index;
void update(long long *p) { *p += 1; }
void sample(unsigned *values, refine_index n) {
  refine_index a[1] = {n};
  update(a);
  values[0] = (unsigned)a[0];
}""", "pointer values cannot change marked-value annotations"),
             ("""typedef long long refine_index;
void update(long long **p) { **p += 1; }
void sample(unsigned *values, refine_index n) {
   refine_index a = n; refine_index *p = &a;
   update(&p); values[0] = (unsigned)a;
}""", "pointer values cannot change marked-value annotations"),
             ("""typedef long long refine_index;
void marked(refine_index *p) { *p += 1; }
void unmarked(long long *p) { *p += 1; }
void invoke(void (*f)(refine_index *), refine_index *p) { f(p); }
void sample(unsigned *values, refine_index n) {
   refine_index a = n; invoke(marked, &a); values[0] = (unsigned)a;
}""", "indirect targets have incompatible marked-value annotations"),
             ("""typedef long long refine_index;
long long plain(long long x) { return x + 1; }
refine_index invoke(refine_index (*f)(refine_index), refine_index x) { return f(x); }
void sample(unsigned *values, refine_index n) {
   values[0] = (unsigned)invoke(plain, n);
}""", "pointer values cannot change marked-value annotations"),
            ("""typedef long long refine_index;
typedef refine_index (*Marked)(refine_index);
refine_index marked(refine_index x) { return x; }
long long apply(long long (*f)(long long), long long x) { return f(x); }
void sample(unsigned *values, refine_index n) {
   long long (*invoke)(Marked, long long) = apply;
   values[0] = (unsigned)invoke(marked, (long long)n);
}""", "pointer values cannot change marked-value annotations"),
            ("""typedef long long refine_index;
refine_index *identity(long long *p) { return p; }
void sample(unsigned *values, refine_index n) {
  long long a = 1; refine_index *p = identity(&a);
  values[0] = (unsigned)*p;
}""", "pointer values cannot change marked-value annotations"),
            ("""typedef long long refine_index;
long long *identity(long long *p) { return p; }
void sample(unsigned *values, refine_index n) {
  long long a = 1; refine_index *p = identity(&a);
  values[0] = (unsigned)*p;
}""", "pointer values cannot change marked-value annotations"),
            ("""typedef long long refine_index;
long long *identity(long long *p) { return p; }
void sample(unsigned *values, refine_index n) {
  long long a = 1; refine_index *p = 0;
  p = identity(&a); values[0] = (unsigned)*p;
}""", "pointer values cannot change marked-value annotations"),
            ("""typedef long long refine_index;
void use(refine_index n) { refine_index a[n]; a[0] = n; }
void sample(unsigned *values, refine_index n) { use(n); }
""", "variable-length array bounds"),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-call-boundary-") as directory:
            for source, diagnostic in examples:
                with self.subTest(diagnostic=diagnostic):
                    metadata, _ = self.make_input(directory, source)
                    self.assertIn(diagnostic, self.emit(metadata, expected=1))

    def test_general_control_flow_matches_c(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        bodies = [
            """unsigned total = 0;
  refine_index i = 0, limit = n + 2;
  while (i < limit) {
    i++;
    if (i == 2) continue;
    switch (i % 4) {
      case 0: total += 1; break;
      case 1: total += 2;
      case 2: total += 4; break;
      default: total += 8;
    }
    if (i == 6) break;
  }
  do { total++; n--; } while (n > 0 && n > 3);
  values[0] = total + (unsigned)n;""",
            """for (refine_index i = 0; i < n; i++) {
    if (i == 1) continue;
    if (i == 4) return;
    values[0] += 1;
  }
  values[0] += 10;""",
            """refine_index i = 0;
  do {
    i++;
    switch (i) {
      default: values[0] += 1; break;
      case 2: continue;
      case 3: values[0] += 3;
      case 4: values[0] += 4; break;
    }
  } while (i < n && i < 5);""",
            """for (refine_index i = 0, limit = n + 3; i < limit; i++) {
    if (i == 1) limit -= 2;
    if (i == 2) i++;
    values[0] += 1;
  }""",
            """refine_index i = 0;
  while (n-- > 0) {
    if (i++ == 1) continue;
    values[0] += 2;
  }""",
            """switch (values[0]) {
    case -1: values[0] = 10; break;
    case 3: values[0] = 8; break;
    default: values[0] = 1;
  }""",
        ]
        inputs = [[4294967295] if n == 1 else [3] * n for n in range(1, 9)]
        with tempfile.TemporaryDirectory(prefix="refine-flow-") as directory:
            for body in bodies:
                with self.subTest(body=body):
                    metadata, source = self.make_input(
                        directory, "typedef long long refine_index;\n"
                        "void sample(unsigned *values, refine_index n) {\n" + body + "\n}",
                    )
                    generated = self.emit(metadata)
                    self.assertIn("def program : Flow", generated)
                    script = Path(directory) / "Generated.lean"
                    script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def inputs : List (List (BitVec 32)) := """ + json.dumps(inputs) + """
def cases : IO Unit := do
  for values in inputs do
    let initial : State := { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }
    match Flow.execute unitCost values.length [] 512 program initial with
    | none => throw (IO.userError "insufficient test fuel")
    | some result =>
      let output := (List.range values.length).map (fun i => (result.state.mem i).toNat)
      match Flow.execute unitCost values.length [] 256 program initial with
      | none => throw (IO.userError "insufficient comparison fuel")
      | some other =>
        let otherOutput := (List.range values.length).map (fun i => (other.state.mem i).toNat)
        if otherOutput != output || other.cost != result.cost || decide (other.control ≠ result.control) then
          throw (IO.userError "fuel changed the execution result")
      IO.println s!"FLOW|{values.map BitVec.toNat}|{output}|{result.cost}"
#eval cases
""", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    cases = []
                    for line in checked.stdout.splitlines():
                        if line.startswith("FLOW|"):
                            _, values, result, cost = line.split("|")
                            cases.append({"entry": "sample", "input": json.loads(values),
                                          "output": json.loads(result), "cost": int(cost)})
                    self.assertEqual([case["input"] for case in cases], inputs)
                    self.compare_c(cases, [source], directory)

    def test_for_without_condition_exits_on_break(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        with tempfile.TemporaryDirectory(prefix="refine-for-break-") as directory:
            metadata, source = self.make_input(
                directory, """typedef long long refine_index;
void sample(unsigned *values, refine_index n) {
  refine_index i = 0;
  for (;;) { values[0]++; if (++i >= n) break; }
}
""",
            )
            generated = self.emit(metadata)
            script = Path(directory) / "Generated.lean"
            script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 3, locals := fun _ => 0 }
#guard ((Flow.execute unitCost 1 [] 100 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 4
#guard ((Flow.execute unitCost 2 [] 100 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 5
#guard ((Flow.execute unitCost 4 [] 100 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some 7
""", encoding="utf-8")
            checked = subprocess.run(
                [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                text=True, encoding="utf-8", timeout=120,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            cases = [{"entry": "sample", "input": [3] * n,
                      "output": [3 + n] + [3] * (n - 1), "cost": 0}
                     for n in (1, 2, 4)]
            self.compare_c(cases, [source], directory)

    def test_switch_nested_block_and_unbraced_body(self):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        examples = [
            ("switch (n) { { case 1: values[0] += 1; break; } "
             "default: values[0] += 2; }", (4, 5)),
            ("switch (n) case 1: values[0] += 4;", (7, 3)),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-switch-") as directory:
            for body, expected in examples:
                with self.subTest(body=body):
                    metadata, source = self.make_input(
                        directory, "typedef long long refine_index;\n"
                        "void sample(unsigned *values, refine_index n) {\n" + body + "\n}",
                    )
                    generated = self.emit(metadata)
                    script = Path(directory) / "Generated.lean"
                    script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def initial : State := { mem := fun _ => 3, locals := fun _ => 0 }
#guard ((Flow.execute unitCost 1 [] 100 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some """ + str(expected[0]) + """
#guard ((Flow.execute unitCost 2 [] 100 program initial).map
  (fun r => (r.state.mem 0).toNat)) == some """ + str(expected[1]) + """
""", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    cases = [{"entry": "sample", "input": [3] * n,
                              "output": [expected[n - 1]] + [3] * (n - 1), "cost": 0}
                             for n in (1, 2)]
                    self.compare_c(cases, [source], directory)

    def test_switch_jumps_into_conditionals_and_loops(self):
        bodies = [
            """unsigned t = 0;
  switch (n) {
    case 1: values[0] += 10;
      if (++t) { case 2: values[0] += 2; }
      else { case 3: values[0] += 3; }
      values[0] += t; break;
    default: values[0] += 8;
  }""",
            """refine_index i = 0;
  switch (n) {
    case 1: while (i < 3) {
      values[0]++;
      case 2: values[0] += 2;
      if (i++ == 0) continue;
      case 3: values[0] += 4;
    }
    values[0] += 8; break;
    default: values[0] += 16;
  }""",
            """refine_index i = 0;
  switch (n) {
    case 1: do {
      values[0]++;
      case 2: values[0] += 2;
      if (i++ == 0) continue;
      case 3: values[0] += 4;
    } while (i < 2);
    values[0] += 8; break;
    default: values[0] += 16;
  }""",
            """refine_index i = 1;
  switch (n) {
    case 1: for (i = 0; i < 3; i++) {
      values[0]++;
      case 2: values[0] += 2;
      if (i == 1) continue;
      case 3: values[0] += 4;
    }
    values[0] += 8; break;
    default: values[0] += 16;
  }""",
            """switch (n) {
    case 1: while (1) {
      case 2: switch (values[0] % 2) {
        case 0: values[0]++; break;
        default: values[0] += 2;
      }
      values[0] += 4; break;
    }
    values[0] += 8; break;
    default: values[0] += 16;
  }""",
            """switch (n) {
    case 1:
      switch (values[0] % 3) {
        if (n) { case 0: values[0]++; }
        else { default: values[0] += 2; }
      }
      break;
    default: values[0] += 16;
  }""",
        ]
        self.check_switch_jump_cases(bodies, [[3] * n for n in range(1, 6)])

    def test_switch_jump_label_edge_cases(self):
        bodies = [
            """switch (n) {
    while (1) { case 1: case 2: values[0] += 5; break; }
    break;
    default: values[0]++;
  }""",
            """switch (n) {
    if (n) { case 1: values[0]++; }
  }
  values[0] += 2;""",
            """switch (n) {
    case 1:
      switch (values[0] % 3) {
        if (n) { case 0: values[0]++; }
        else { default: values[0] += 2; }
      }
      break;
    default: values[0] += 16;
  }""",
        ]
        self.check_switch_jump_cases(bodies, [[4], [3, 3], [3, 3, 3]])

    def check_switch_jump_cases(self, bodies, inputs):
        lake = shutil.which("lake")
        if not (lake and shutil.which("node")):
            self.skipTest("Execution integration requires Lake and Node.js")
        with tempfile.TemporaryDirectory(prefix="refine-switch-jump-") as directory:
            for body in bodies:
                with self.subTest(body=body):
                    metadata, source = self.make_input(
                        directory, "typedef long long refine_index;\n"
                        "void sample(unsigned *values, refine_index n) {\n" + body + "\n}",
                    )
                    generated = self.emit(metadata)
                    self.assertIn(".switchJump", generated)
                    script = Path(directory) / "Generated.lean"
                    script.write_text(generated + """
open Refine.HighLevel Refine.Generated.F_sample
def inputs : List (List (BitVec 32)) := """ + json.dumps(inputs) + """
def cases : IO Unit := do
  for values in inputs do
    let initial : State := { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }
    match Flow.execute unitCost values.length [] 1024 program initial,
          Flow.execute unitCost values.length [] 512 program initial with
    | some result, some other =>
      let output := (List.range values.length).map (fun i => (result.state.mem i).toNat)
      let otherOutput := (List.range values.length).map (fun i => (other.state.mem i).toNat)
      if output != otherOutput || result.cost != other.cost ||
          decide (result.control ≠ other.control) then
        throw (IO.userError "fuel changed the execution result")
      IO.println s!"JUMP|{values.map BitVec.toNat}|{output}|{result.cost}"
    | _, _ => throw (IO.userError "insufficient test fuel")
#eval cases
""", encoding="utf-8")
                    checked = subprocess.run(
                        [lake, "env", "lean", str(script)], cwd=ROOT, capture_output=True,
                        text=True, encoding="utf-8", timeout=120,
                    )
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                    cases = []
                    for line in checked.stdout.splitlines():
                        if line.startswith("JUMP|"):
                            _, values, result, cost = line.split("|")
                            cases.append({"entry": "sample", "input": json.loads(values),
                                          "output": json.loads(result), "cost": int(cost)})
                    self.assertEqual([case["input"] for case in cases], inputs)
                    self.compare_c(cases, [source], directory)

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
