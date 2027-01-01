"""Exercise the typed-source frontend through its real compiler/CLI boundary."""

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "tools" / "source" / "Refine.SourceTranslator"
DLL = PROJECT / "bin" / "Debug" / "net8.0" / "Refine.SourceTranslator.dll"
EXAMPLES = ROOT / "examples" / "c"


def walk(node):
    yield node
    for child in node.get("inner", []):
        yield from walk(child)


class FrontendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dotnet = shutil.which("dotnet")
        cls.zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not (cls.dotnet and cls.zig):
            raise unittest.SkipTest("Requires .NET 8+ SDK and Zig 0.17.1 (PATH or REFINE_ZIG)")
        built = subprocess.run(
            [cls.dotnet, "build", str(PROJECT / "Refine.SourceTranslator.csproj"),
             "--no-restore", "--no-dependencies"],
            cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=120,
        )
        if built.returncode:
            raise RuntimeError(built.stdout + built.stderr)

    def run_frontend(self, metadata, *, expected=0, cwd=ROOT, zig=None, env=None):
        result = subprocess.run(
            [self.dotnet, str(DLL), "--zig", zig or self.zig, str(metadata)],
            cwd=cwd, env=env, capture_output=True, text=True, encoding="utf-8", timeout=90,
        )
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        if expected:
            self.assertEqual(result.stdout, "", "Failure must not emit a partial successful AST")
            self.assertNotIn("Unhandled exception", result.stderr)
            return result
        return json.loads(result.stdout)

    def make_input(self, directory, source, **changes):
        root = Path(directory)
        c_file = root / "sourc\u00e9 file.c"
        c_file.write_text(source, encoding="utf-8")
        data = json.loads((EXAMPLES / "increment_all.refine.json").read_text())
        data.update(source=c_file.name, entry="sample", **changes)
        path = root / "input.refine.json"
        path.write_text(json.dumps(data), encoding="utf-8")
        return path, c_file

    def test_all_acceptance_entries_and_loop_structure(self):
        for name, loops in (("bubble_sort", 2), ("prefix_sum", 1), ("increment_all", 1)):
            with self.subTest(name=name):
                report = self.run_frontend(EXAMPLES / (name + ".refine.json"))
                nodes = list(walk(report["ast"]))
                entry = next(n for n in nodes if n.get("id") == report["entryId"])
                size = next(d for d in report["declarations"] if d["id"] == report["sizeParameterId"])
                self.assertEqual(size["name"], "n")
                self.assertTrue(size["type"]["isIndexTypedef"])
                self.assertEqual(sum(n.get("kind") == "ForStmt" for n in walk(entry)), loops)
                for loop in (n for n in walk(entry) if n.get("kind") == "ForStmt"):
                    self.assertEqual(len(loop["inner"]), 5)
                    self.assertEqual(loop["inner"][1], {})

    def test_aliases_shadowing_casts_effects_spans_and_stable_ids(self):
        source = """/* UTF-8: \u03c0 */
typedef long long refine_index;
typedef refine_index length_t;
#define ONE 1
void sample(unsigned *values, length_t n) {
    for (length_t i = 0; i < n; ++i) {
        { unsigned i = 7; values[0] += i; }
        values[i] = (unsigned)(i + (refine_index)ONE);
        values[0]++;
    }
}
"""
        with tempfile.TemporaryDirectory(prefix="refine source ") as directory:
            metadata, c_file = self.make_input(directory, source)
            env = dict(os.environ, REFINE_ZIG=str(Path(directory) / "missing.exe"))
            report = self.run_frontend(metadata, cwd=directory, env=env)
            self.assertEqual(report, self.run_frontend(metadata, cwd=directory))
            declarations = {d["id"]: d for d in report["declarations"]}
            indices = [d for d in declarations.values() if d["name"] == "i"]
            self.assertEqual(len(indices), 2)
            self.assertNotEqual(indices[0]["id"], indices[1]["id"])
            self.assertNotEqual(indices[0]["scopeId"], indices[1]["scopeId"])
            self.assertEqual([d["type"]["isIndexTypedef"] for d in indices], [True, False])
            nodes = list(walk(report["ast"]))
            references = [n for n in nodes if n.get("kind") == "DeclRefExpr"
                          and n["referencedDecl"]["name"] == "i"]
            self.assertEqual({n["referencedDecl"]["id"] for n in references},
                             {d["id"] for d in indices})
            casts = [n for n in nodes if n.get("kind") == "CStyleCastExpr"]
            self.assertTrue(any(c["type"]["isIndexTypedef"] for c in casts))
            self.assertTrue(any(c["type"]["qualType"] == "unsigned int" for c in casts))
            self.assertTrue(any(n.get("kind") == "CompoundAssignOperator"
                                and n["opcode"] == "+=" for n in nodes))
            self.assertEqual({n["isPostfix"] for n in nodes
                              if n.get("kind") == "UnaryOperator" and n["opcode"] == "++"},
                             {False, True})
            self.assertTrue(any("expansionLoc" in n.get("range", {}).get("begin", {}) for n in nodes))
            raw = c_file.read_bytes()
            for declaration in declarations.values():
                span = declaration["span"]
                fragment = raw[span["offset"]:span["endOffset"]].decode("utf-8")
                self.assertIn(declaration["name"], fragment)
                self.assertEqual(span["line"], raw[:span["offset"]].count(b"\n") + 1)

    def test_missing_for_slots_are_not_dropped(self):
        with tempfile.TemporaryDirectory(prefix="refine-for-") as directory:
            metadata, _ = self.make_input(
                directory, "typedef long long refine_index;\n"
                "void sample(unsigned *values, refine_index n) { for (;;) {} }",
            )
            report = self.run_frontend(metadata)
            loop = next(n for n in walk(report["ast"]) if n.get("kind") == "ForStmt")
            self.assertEqual(loop["inner"][:4], [{}, {}, {}, {}])
            self.assertEqual(loop["inner"][4]["kind"], "CompoundStmt")

    def test_production_compiler_target_matches_frozen_abi(self):
        source = """
typedef char check_char[(__CHAR_BIT__ == 8 && (char)-1 < 0) ? 1 : -1];
typedef char check_int[(sizeof(int) == 4 && sizeof(long) == 4) ? 1 : -1];
typedef char check_pointer[(sizeof(void *) == 4) ? 1 : -1];
typedef char check_long_long[(sizeof(long long) == 8 && _Alignof(long long) == 8) ? 1 : -1];
typedef char check_double[(sizeof(double) == 8 && __DBL_MANT_DIG__ == 53) ? 1 : -1];
typedef char check_endian[(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__) ? 1 : -1];
typedef long long refine_index;
void sample(unsigned *values, refine_index n) {}
"""
        with tempfile.TemporaryDirectory(prefix="refine-abi-") as directory:
            path, _ = self.make_input(directory, source)
            self.run_frontend(path)

    def test_invalid_metadata_is_rejected(self):
        original = json.loads((EXAMPLES / "increment_all.refine.json").read_text())
        changes = [
            {"version": 2}, {"unknown": True}, {"entry": "not a C name"},
            {"complexity": {"kind": "worst_case_upper",
                            "growth": {"kind": "power", "exponent": -1}}},
            {"complexity": {"kind": "worst_case_upper",
                            "growth": {"kind": "power", "exponent": 1, "extra": 0}}},
            {"complexity": {"kind": "worst_case_tight", "growth": {"kind": "power", "exponent": 1}}},
            {"complexity": {"kind": "worst_case_upper", "growth": {"kind": "power"}}},
            {"complexity": {"kind": "expected_upper", "growth": {"kind": "lean", "exponent": 1}}},
            {"complexity": {"kind": "unknown", "growth": {"kind": "lean"}}},
            {"arrays": None}, {"complexity": None}, {"source": None},
            {"input_model": "unknown"},
            {"input_model": "machine"},
            {"input_model": "marked", "size_parameters": ["n"]},
            {"input_model": "marked", "pointers": {
                "values": {"element_type": "u32", "access": "read_write"}}},
            {"arrays": {"values": {"length_parameter": "wrong", "element_type": "u32",
                                   "access": "read_write"}}},
        ]
        with tempfile.TemporaryDirectory(prefix="refine-metadata-") as directory:
            path = Path(directory) / "input.refine.json"
            for change in changes:
                with self.subTest(change=change):
                    data = copy.deepcopy(original)
                    data.update(change)
                    path.write_text(json.dumps(data), encoding="utf-8")
                    self.assertIn("error:", self.run_frontend(path, expected=1).stderr)
            for text in ('{"version":1,"version":1}', '{"version":1}', '{broken'):
                with self.subTest(text=text):
                    path.write_text(text, encoding="utf-8")
                    self.run_frontend(path, expected=1)

    def test_bad_entry_annotations_and_types_are_rejected(self):
        prefix = "typedef long long refine_index; "
        readonly = {"values": {
            "element_type": "u32", "length_parameter": "n", "access": "read_only",
        }}
        cases = [
            (prefix + "void other(unsigned *values, refine_index n) {}", "definition of entry", {}),
            ("void sample(unsigned *values, long long n) {}", "size parameter", {}),
            (prefix + "void sample(int *values, refine_index n) {}", "unsigned int *", {}),
            ("typedef int refine_index; void sample(unsigned *values, refine_index n) {}",
             "typedef of long long", {}),
            (prefix + "unsigned *sample(unsigned *values, refine_index n) { return values; }",
             "return void or a supported integral type", {}),
            (prefix + "int sample(unsigned *values, refine_index n, int *key) { return *key; }",
             "supported integral types", {"scalar_parameters": ["key"]}),
            (prefix + "int sample(unsigned *values, refine_index n, int key) { return key; }",
             "entry parameters must match", {"scalar_parameters": ["other"]}),
            (prefix + "int sample(unsigned *values, refine_index n, int key) { return key; }",
             "entry parameters must match", {}),
            (prefix + "void sample(unsigned *values, refine_index n) {}",
             "read_only arrays require const elements", {"arrays": readonly}),
            (prefix + "void sample(const unsigned *values, refine_index n) {}",
             "read_write arrays require non-const elements", {}),
            (prefix + "void sample(unsigned *values, refine_index n) {}",
             "duplicate input parameter", {"scalar_parameters": ["n"]}),
            (prefix + "void sample(unsigned *values, refine_index n) {}",
             "refine_index changes execution semantics", {"input_model": "machine",
                 "complexity": {"kind": "worst_case_upper", "growth": {"kind": "lean"}}}),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-entry-") as directory:
            for source, diagnostic, metadata in cases:
                with self.subTest(source=source, metadata=metadata):
                    path, _ = self.make_input(directory, source, **metadata)
                    self.assertIn(diagnostic, self.run_frontend(path, expected=1).stderr)

    def test_compiler_and_unsupported_source_diagnostics(self):
        bodies = [
            ("values[0] = ;", "error:"),
            ("goto done; done: values[0] = 1;", "GotoStmt"),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-diagnostics-") as directory:
            for body, diagnostic in bodies:
                with self.subTest(body=body):
                    path, source = self.make_input(
                        directory, "typedef long long refine_index;\n"
                        "void sample(unsigned *values, refine_index n) {\n"
                        f"    {body}\n}}\n",
                    )
                    error = self.run_frontend(path, expected=1).stderr
                    self.assertIn(diagnostic, error)
                    self.assertIn(str(source) + ":3:", error)
            path, _ = self.make_input(
                directory, "typedef long long refine_index;\n"
                "void sample(unsigned *values, refine_index n) {}",
            )
            self.run_frontend(path, expected=1, zig=str(Path(directory) / "absent.exe"))
            path.unlink()
            self.run_frontend(path, expected=1)

    def test_included_declarations_are_reported_not_silently_skipped(self):
        with tempfile.TemporaryDirectory(prefix="refine-header-") as directory:
            header = Path(directory) / "index.h"
            header.write_text("typedef long long refine_index;\n", encoding="utf-8")
            path, _ = self.make_input(
                directory, '#include "index.h"\n'
                "void sample(unsigned *values, refine_index n) {}",
            )
            error = self.run_frontend(path, expected=1).stderr
            self.assertIn("included declarations", error)
            self.assertIn("index.h:1:", error)

    def test_unsupported_declarations_are_not_silently_skipped(self):
        cases = [
            ("unsigned shared;", "", "global/static/extern"),
            ("union Cell { unsigned value; };", "", "only struct records"),
            ("", "volatile unsigned x = 1;", "volatile"),
            ("", "static unsigned x = 1;", "global/static/extern"),
        ]
        with tempfile.TemporaryDirectory(prefix="refine-declarations-") as directory:
            for prefix, body, diagnostic in cases:
                with self.subTest(diagnostic=diagnostic, prefix=prefix):
                    path, _ = self.make_input(
                        directory, "typedef long long refine_index;\n" + prefix + "\n"
                        "void sample(unsigned *values, refine_index n) { " + body + " }",
                    )
                    self.assertIn(diagnostic, self.run_frontend(path, expected=1).stderr)


if __name__ == "__main__":
    unittest.main()
