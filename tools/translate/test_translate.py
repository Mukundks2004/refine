import unittest
import subprocess
import tempfile
import shutil
import os
from pathlib import Path

TRANSLATOR = Path(__file__).parent / "Refine.Translator" / "bin" / "Debug" / "net8.0" / "Refine.Translator.dll"


class TranslationError(ValueError):
    pass


def translate(data, assume_in_bounds=False, export=None):
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "input.wasm"
        target = Path(directory) / "Generated.lean"
        source.write_bytes(data)
        command = ["dotnet", str(TRANSLATOR)]
        if assume_in_bounds:
            command.append("--assume-in-bounds")
        if export is not None:
            command += ["--export", export]
        result = subprocess.run(command + [str(source), str(target)],
                                capture_output=True, text=True, check=False)
        if result.returncode:
            raise TranslationError(result.stderr)
        return target.read_text(encoding="utf-8")


def u32(value):
    encoded = bytearray()
    while True:
        byte = value & 0x7f
        value >>= 7
        encoded.append(byte | (0x80 if value else 0))
        if not value:
            return bytes(encoded)


def section(section_id, payload):
    return bytes([section_id]) + u32(len(payload)) + payload


def module(body, params=2, value_type=0x7e, memory=False):
    function_type = bytes([1, 0x60, params]) + bytes([value_type] * params) + bytes([1, value_type])
    code = bytes([1, len(body)]) + body
    return (
        b"\0asm\x01\0\0\0"
        + section(1, function_type)
        + section(3, b"\x01\x00")
        + (section(5, b"\x01\x00\x01") if memory else b"")
        + section(7, b"\x01\x03add\x00\x00")
        + section(10, code)
    )


def module_with_calls(caller, exports=b"\x01\x04main\x00\x00"):
    callee = b"\x00\x20\x00\x41\x02\x6c\x0b"
    types = b"\x02\x60\x01\x7f\x01\x7f\x60\x02\x7f\x7f\x01\x7f"
    code = bytes([2, len(caller)]) + caller + bytes([len(callee)]) + callee
    return (
        b"\0asm\x01\0\0\0" + section(1, types) + section(3, b"\x02\x01\x00")
        + section(7, exports) + section(10, code)
    )


def module_with_initializers():
    body = (b"\x00\x23\x00\x41\x08\x28\x02\x00\x6a"
            b"\x24\x00\x23\x00\x0b")
    return (
        b"\0asm\x01\0\0\0"
        + section(1, b"\x01\x60\x00\x01\x7f")
        + section(3, b"\x01\x00")
        + section(5, b"\x01\x00\x01")
        + section(6, b"\x01\x7f\x01\x41\x05\x0b")
        + section(7, b"\x02\x03run\x00\x00\x06memory\x02\x00")
        + section(10, bytes((1, len(body))) + body)
        + section(11, b"\x01\x00\x41\x08\x0b\x04\x03\x02\x00\x00")
    )


def module_with_indirect_calls():
    types = (b"\x03\x60\x01\x7f\x01\x7f\x60\x02\x7f\x7f\x01\x7f"
             b"\x60\x01\x7e\x01\x7e")
    bodies = [
        b"\x00\x20\x00\x20\x01\x11\x00\x00\x0b",
        b"\x00\x20\x00\x41\x01\x6a\x0b",
        b"\x00\x20\x00\x41\x02\x6c\x0b",
        b"\x00\x20\x00\x0b",
    ]
    code = bytes([len(bodies)]) + b"".join(bytes([len(body)]) + body for body in bodies)
    return (
        b"\0asm\x01\0\0\0" + section(1, types) + section(3, b"\x04\x01\x00\x00\x02")
        + section(4, b"\x01\x70\x00\x05")
        + section(7, b"\x01\x04main\x00\x00")
        + section(9, b"\x01\x00\x41\x01\x0b\x03\x01\x02\x03")
        + section(10, code)
    )


def module_with_typed_blocks(body):
    types = (b"\x04\x60\x03\x7f\x7f\x7f\x01\x7f"
             b"\x60\x02\x7f\x7f\x02\x7f\x7f"
             b"\x60\x00\x02\x7f\x7f"
             b"\x60\x01\x7f\x01\x7f")
    return (
        b"\0asm\x01\0\0\0" + section(1, types) + section(3, b"\x01\x00")
        + section(7, b"\x01\x03run\x00\x00")
        + section(10, bytes([1, len(body)]) + body)
    )


def module_with_multi_results(indirect=False):
    types = b"\x02\x60\x01\x7f\x01\x7f\x60\x01\x7f\x02\x7f\x7e"
    call = b"\x41\x00\x11\x01\x00" if indirect else b"\x10\x01"
    main = b"\x00\x20\x00" + call + b"\xa7\x20\x00" + call + b"\xa7\x6a\x6a\x6a\x0b"
    callee = b"\x00\x20\x00\x42\x02\x0c\x00\x0b"
    code = bytes([2, len(main)]) + main + bytes([len(callee)]) + callee
    return (
        b"\0asm\x01\0\0\0" + section(1, types) + section(3, b"\x02\x00\x01")
        + (section(4, b"\x01\x70\x00\x01") if indirect else b"")
        + section(7, b"\x02\x04main\x00\x00\x05multi\x00\x01")
        + (section(9, b"\x01\x00\x41\x00\x0b\x01\x01") if indirect else b"")
        + section(10, code)
    )


def module_with_start():
    types = b"\x02\x60\x00\x01\x7f\x60\x00\x00"
    main = b"\x00\x23\x00\x0b"
    start = b"\x00\x23\x00\x41\x01\x6a\x24\x00\x0b"
    code = bytes([2, len(main)]) + main + bytes([len(start)]) + start
    return (
        b"\0asm\x01\0\0\0" + section(1, types) + section(3, b"\x02\x00\x01")
        + section(6, b"\x01\x7f\x01\x41\x05\x0b")
        + section(7, b"\x01\x03run\x00\x00") + section(8, b"\x01")
        + section(10, code)
    )


def module_with_passive_data():
    types = b"\x02\x60\x03\x7f\x7f\x7f\x01\x7f\x60\x00\x01\x7f"
    initialize = b"\x00\x20\x00\x20\x01\x20\x02\xfc\x08\x00\x00\x41\x01\x0b"
    drop = b"\x00\xfc\x09\x00\x41\x07\x0b"
    code = bytes([2, len(initialize)]) + initialize + bytes([len(drop)]) + drop
    return (
        b"\0asm\x01\0\0\0" + section(1, types) + section(3, b"\x02\x00\x01")
        + section(5, b"\x01\x00\x01")
        + section(7, b"\x03\x04init\x00\x00\x04drop\x00\x01\x06memory\x02\x00")
        + section(12, b"\x01") + section(10, code) + section(11, b"\x01\x01\x03ABC")
    )


def module_with_mutable_table(export_table=False):
    types = b"\x01\x60\x01\x7f\x01\x7f"
    bodies = [
        b"\x00\x41\x07\x20\x00\x11\x00\x00\x0b",
        b"\x00\x20\x00\x41\x01\x6a\x0b",
        b"\x00\x20\x00\x41\x02\x6c\x0b",
        b"\x00\x20\x00\xd2\x02\x26\x00\x41\x00\x0b",
        b"\x00\x20\x00\xd0\x70\x26\x00\x41\x00\x0b",
        b"\x00\x20\x00\x25\x00\xd1\x0b",
    ]
    code = bytes([len(bodies)]) + b"".join(bytes([len(body)]) + body for body in bodies)
    exports = b"\x04\x04main\x00\x00\x03set\x00\x03\x05clear\x00\x04\x06isNull\x00\x05"
    if export_table:
        exports = (b"\x06" + exports[1:] + b"\x05twice\x00\x02\x05table\x01\x00")
    return (
        b"\0asm\x01\0\0\0" + section(1, types) + section(3, b"\x06\x00\x00\x00\x00\x00\x00")
        + section(4, b"\x01\x70\x00\x02")
        + section(7, exports)
        + section(9, b"\x02\x00\x41\x00\x0b\x01\x01\x03\x00\x01\x02")
        + section(10, code)
    )


def module_with_table_bulk():
    types = (b"\x04\x60\x00\x01\x7f\x60\x01\x7f\x01\x7f"
             b"\x60\x03\x7f\x7f\x7f\x01\x7f\x60\x02\x7f\x7f\x01\x7f")
    bodies = [
        b"\x00\x20\x00\x11\x00\x00\x0b",
        b"\x00\x41\x0b\x0b",
        b"\x00\x41\x16\x0b",
        b"\x00\x41\x00\x41\x00\x41\x02\xfc\x0c\x00\x00\x41\x00\x0b",
        b"\x00\xfc\x0d\x00\x41\x00\x0b",
        b"\x00\xd2\x02\x20\x00\xfc\x0f\x00\x0b",
        b"\x00\xfc\x10\x00\x0b",
        b"\x00\x20\x00\x20\x01\x20\x02\xfc\x0e\x00\x00\x41\x00\x0b",
        b"\x00\x20\x00\xd0\x70\x20\x01\xfc\x11\x00\x41\x00\x0b",
        b"\x00\x20\x00\x25\x00\xd1\x0b",
    ]
    code = bytes([len(bodies)]) + b"".join(bytes([len(body)]) + body for body in bodies)
    exports = (b"\x08\x04call\x00\x00\x04init\x00\x03\x04drop\x00\x04"
               b"\x04grow\x00\x05\x04size\x00\x06\x04copy\x00\x07"
               b"\x04fill\x00\x08\x04null\x00\x09")
    return (
        b"\0asm\x01\0\0\0" + section(1, types)
        + section(3, b"\x0a\x01\x00\x00\x00\x00\x01\x00\x02\x03\x01")
        + section(4, b"\x01\x70\x01\x02\x04") + section(7, exports)
        + section(9, b"\x01\x05\x70\x02\xd2\x01\x0b\xd2\x02\x0b")
        + section(10, code)
    )


def module_with_reference_global():
    bodies = [
        b"\x00\x23\x00\xd1\x0b",
        b"\x00\x41\x07\x0b",
        b"\x00\xd0\x70\x24\x00\x41\x00\x0b",
    ]
    code = bytes([len(bodies)]) + b"".join(bytes([len(body)]) + body for body in bodies)
    return (
        b"\0asm\x01\0\0\0" + section(1, b"\x01\x60\x00\x01\x7f")
        + section(3, b"\x03\x00\x00\x00") + section(6, b"\x01\x70\x01\xd2\x01\x0b")
        + section(7, b"\x02\x05check\x00\x00\x05clear\x00\x02")
        + section(9, b"\x01\x03\x00\x01\x01") + section(10, code)
    )


def module_with_large_data():
    contents = b"x" * 100001
    data = b"\x01\x00\x41\x00\x0b" + u32(len(contents)) + contents
    return (
        b"\0asm\x01\0\0\0" + section(1, b"\x01\x60\x00\x01\x7f")
        + section(3, b"\x01\x00") + section(5, b"\x01\x00\x02")
        + section(7, b"\x01\x03run\x00\x00") + section(10, b"\x01\x04\x00\x41\x00\x0b")
        + section(11, data)
    )


class TranslatorTests(unittest.TestCase):
    def test_add(self):
        source = module(b"\x00\x20\x00\x20\x01\x7c\x0b")
        output = translate(source)
        self.assertIn("params := 2", output)
        self.assertIn(".bin .add (.get 2) (.get 3)", output)
        self.assertIn(".ret (some (.get 4))", output)
        self.assertIn("theorem translated_cost_bound", output)
        self.assertIn("theorem translated_bigO", output)
        self.assertIn("Proof template", output)

    def test_proof_template_includes_definition_skeletons(self):
        output = translate(module(b"\x00\x20\x00\x20\x01\x7c\x0b"))
        start = output.index("-- Proof template")
        block_start = output.index("\n/-\n", start)
        block_end = output.index("\n-/", block_start)
        template = output[block_start:block_end]
        self.assertIn("def inputValid (n : Nat) (initial : State 64) : Prop", template)
        self.assertIn("def outputCorrect (n : Nat) (initial : State 64)", template)
        self.assertIn("(result : Option (BitVec 64)) (final : State 64) : Prop", template)
        self.assertIn("def costBound (n : Nat) : Nat", template)
        self.assertIn("def complexity (n : Nat) : ℝ", template)
        self.assertIn("theorem translated_bigO", template)

    def test_stack_values_are_captured_before_local_mutation(self):
        source = module(b"\x00\x20\x00\x42\x01\x21\x00\x20\x00\x7c\x0b")
        output = translate(source)
        self.assertIn(".set 2 (.get 0)", output)
        self.assertIn(".set 0 (.get 3)", output)
        self.assertIn(".bin .add (.get 2) (.get 4)", output)

    def test_negative_constant_wraps_to_i64(self):
        source = module(b"\x00\x42\x7f\x0b", params=0)
        self.assertIn("18446744073709551615", translate(source))

    def test_i32_add_is_masked(self):
        source = module(b"\x00\x20\x00\x20\x01\x6a\x0b", value_type=0x7f)
        output = translate(source)
        self.assertIn("4294967295", output)
        self.assertIn(".bin .add", output)

    def test_i32_signed_comparison_sign_extends(self):
        source = module(b"\x00\x20\x00\x20\x01\x48\x0b", value_type=0x7f)
        output = translate(source)
        self.assertIn(".bin .ltS", output)
        self.assertEqual(output.count(".bin .shrS"), 2)

    def test_select_and_integer_conversions(self):
        source = module(b"\x00\x20\x00\x20\x01\x20\x00\x1b\x0b", value_type=0x7f)
        self.assertIn(".ite", translate(source))
        signed = module(b"\x00\x41\x7f\xac\x0b", params=0)
        self.assertIn(".bin .shrS", translate(signed))
        wrapped = module(b"\x00\x42\x7f\xa7\x0b", params=0, value_type=0x7f)
        self.assertIn("4294967295", translate(wrapped))

    def test_structured_branch(self):
        source = module(b"\x00\x02\x40\x03\x40\x20\x00\x50\x0d\x01\x0c\x00\x0b\x0b\x20\x00\x0b")
        output = translate(source)
        self.assertIn(".block", output)
        self.assertIn(".loop", output)
        self.assertIn(".brIf", output)
        self.assertIn(".br 0", output)

    def test_dead_nops_and_unreachable_after_return(self):
        source = module(b"\x00\x20\x00\x0f\x01\x00\x01\x0b",
                        params=1, value_type=0x7f)
        output = translate(source)
        self.assertIn(".ret (some", output)

    def test_dead_code_still_checks_stack_types(self):
        source = module(b"\x00\x20\x00\x0f\x42\x01\x6a\x0b",
                        params=1, value_type=0x7f)
        with self.assertRaisesRegex(TranslationError, "operand type mismatch"):
            translate(source)

    def test_multiple_functions_and_return_value(self):
        source = module_with_calls(b"\x00\x20\x00\x10\x01\x20\x01\x6a\x0b")
        output = translate(source)
        self.assertIn(".callAssign 3 1 [.get 2]", output)
        self.assertIn("translatedFunctions : Array (Func 64)", output)
        self.assertIn("translatedFunction0, translatedFunction1", output)

    def test_call_requires_valid_index_and_operand_type(self):
        with self.assertRaisesRegex(TranslationError, "call function index"):
            translate(module_with_calls(b"\x00\x20\x00\x10\x02\x0b"))
        with self.assertRaisesRegex(TranslationError, "operand type mismatch"):
            translate(module_with_calls(b"\x00\x42\x01\x10\x01\x0b"))

    def test_indirect_calls_use_initialized_table_and_matching_types(self):
        source = module_with_indirect_calls()
        output = translate(source)
        self.assertIn(".callAssign 4 1", output)
        self.assertIn(".callAssign 4 2", output)
        self.assertNotIn(".callAssign 4 3", output)
        self.assertIn("(.trap)", output)
        invalid = source.replace(b"\x01\x00\x41\x01\x0b\x03\x01\x02\x03",
                                 b"\x01\x00\x41\x04\x0b\x03\x01\x02\x03")
        with self.assertRaisesRegex(TranslationError, "exceeds initial table"):
            translate(invalid)

    def test_multiple_exports_require_selection(self):
        source = module_with_calls(
            b"\x00\x20\x00\x10\x01\x20\x01\x6a\x0b",
            b"\x02\x04main\x00\x00\x06helper\x00\x01",
        )
        with self.assertRaisesRegex(TranslationError, "--export"):
            translate(source)
        self.assertIn("translatedFunction : Func 64 := translatedFunction1",
                      translate(source, export="helper"))
        with self.assertRaisesRegex(TranslationError, "unknown function export"):
            translate(source, export="missing")

    def test_rejects_unsupported_instructions_and_invalid_block_types(self):
        with self.assertRaisesRegex(TranslationError, "unsupported instruction"):
            translate(module(b"\x00\xff\x0b"))
        with self.assertRaisesRegex(TranslationError, "invalid block type"):
            translate(module(b"\x00\x02\x01\x0b"))

    def test_value_block_and_conditional_branch(self):
        source = module(b"\x00\x02\x7f\x20\x00\x20\x01\x0d\x00\x1a"
                        b"\x41\x05\x0b\x0b", value_type=0x7f)
        output = translate(source)
        self.assertIn(".block", output)
        self.assertIn(".ite", output)
        self.assertIn(".br 0", output)

    def test_rejects_memory_without_memory_section(self):
        with self.assertRaisesRegex(TranslationError, "without memory"):
            translate(module(b"\x00\x29\x00\x00\x0b"))

    def test_memory_bounds_are_checked_by_default(self):
        source = module(b"\x00\x20\x00\x28\x02\x00\x0b",
                        params=1, value_type=0x7f, memory=True)
        checked = translate(source)
        self.assertIn(".bin .gtU", checked)
        self.assertIn("(.trap)", checked)
        output = translate(source, assume_in_bounds=True)
        self.assertEqual(output.count(".load"), 4)
        self.assertIn(".const 24", output)

    def test_global_and_data_initialization(self):
        output = translate(module_with_initializers(), assume_in_bounds=True)
        self.assertIn("def initialMemory", output)
        self.assertIn("def activeData0", output)
        self.assertIn("if addr = 18446744073709551615 then 5", output)
        self.assertIn(".store (.const 18446744073709551615)", output)

    def test_large_data_segment_is_compact(self):
        output = translate(module_with_large_data())
        self.assertIn("Array.replicate 100001 120", output)
        self.assertLess(len(output), 10000)

    def test_start_function_must_have_void_no_argument_type(self):
        source = module_with_start().replace(section(8, b"\x01"), section(8, b"\x00"))
        with self.assertRaisesRegex(TranslationError, "start function must have type"):
            translate(source)

    def test_passive_data_count_validation(self):
        source = module_with_passive_data()
        with self.assertRaisesRegex(TranslationError, "data count does not match"):
            translate(source.replace(section(12, b"\x01"), section(12, b"\x02")), export="init")
        with self.assertRaisesRegex(TranslationError, "data count section is required"):
            translate(source.replace(section(12, b"\x01"), b""), export="init")

    def test_rejects_invalid_module_initialization(self):
        source = module_with_initializers()
        immutable = source.replace(b"\x06\x06\x01\x7f\x01\x41\x05\x0b",
                                   b"\x06\x06\x01\x7f\x00\x41\x05\x0b")
        with self.assertRaisesRegex(TranslationError, "immutable global"):
            translate(immutable, assume_in_bounds=True)
        out_of_bounds = source.replace(b"\x05\x03\x01\x00\x01",
                                       b"\x05\x03\x01\x00\x00")
        with self.assertRaisesRegex(TranslationError, "data segment exceeds initial memory"):
            translate(out_of_bounds, assume_in_bounds=True)

    def test_signed_narrow_load_and_store(self):
        source = module(
            b"\x00\x20\x00\x20\x01\x3a\x00\x00\x20\x00\x2c\x00\x00\x0b",
            value_type=0x7f, memory=True,
        )
        output = translate(source, assume_in_bounds=True)
        self.assertIn(".bin .shrS", output)
        self.assertEqual(output.count(".store"), 1)
        self.assertEqual(output.count(".load"), 1)
        with self.assertRaisesRegex(TranslationError, "invalid memory alignment"):
            translate(
                module(b"\x00\x20\x00\x2c\x01\x00\x0b",
                       params=1, value_type=0x7f, memory=True),
                assume_in_bounds=True,
            )

    def test_local_initialization(self):
        source = module(b"\x01\x01\x7e\x20\x00\x0b", params=0)
        self.assertIn(".set 0 (.const 0)", translate(source))

    def test_rejects_wrong_result_type(self):
        with self.assertRaisesRegex(TranslationError, "declared type"):
            translate(module(b"\x00\x20\x00\x20\x01\x51\x0b"))

    def test_rejects_malformed_input(self):
        for data in (b"", module(b"\x00\x20\x00\x0b")[:-1],
                     b"\0asm\x01\0\0\0\x00\x00"):
            with self.subTest(data=data):
                with self.assertRaises(TranslationError):
                    translate(data)

    def test_empty_import_section_and_rejects_external_imports(self):
        source = module(b"\x00\x20\x00\x20\x01\x7c\x0b")
        function_section = section(3, b"\x01\x00")
        empty = source.replace(function_section, section(2, b"\x00") + function_section)
        self.assertIn("translatedFunction", translate(empty))
        imported = source.replace(function_section, section(2, b"\x01") + function_section)
        with self.assertRaisesRegex(TranslationError, "imported functions"):
            translate(imported)

    def test_cli_writes_output_only_for_supported_wasm(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "input.wasm"
            target = Path(directory) / "out.lean"
            source.write_bytes(module(b"\x00\x20\x00\x20\x01\x7c\x0b"))
            good = subprocess.run(
                ["dotnet", str(TRANSLATOR), str(source), str(target)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(good.returncode, 0, good.stderr)
            output = target.read_text(encoding="utf-8")
            self.assertIn("def translatedProgram : Program 64", output)
            source.write_bytes(module(b"\x00\xff\x0b"))
            bad = subprocess.run(
                ["dotnet", str(TRANSLATOR), str(source), str(target)],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("unsupported instruction", bad.stderr)
            self.assertEqual(target.read_text(encoding="utf-8"), output)

    def test_cli_rejects_wrong_zig_version(self):
        git = shutil.which("git")
        if not git:
            self.skipTest("Git is required for the version-check fixture")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "input.c"
            target = Path(directory) / "out.lean"
            source.write_text("unsigned add(unsigned x) { return x; }", encoding="utf-8")
            result = subprocess.run(
                ["dotnet", str(TRANSLATOR), "--c", "--zig", git, "--export",
                 "add", str(source), str(target)],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Zig 0.17.1 is required", result.stderr)
            self.assertFalse(target.exists())

    def test_cli_uses_refine_zig_and_explicit_option_takes_precedence(self):
        git = shutil.which("git")
        if not git:
            self.skipTest("Git is required for the version-check fixture")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "input.c"
            target = Path(directory) / "out.lean"
            source.write_text("unsigned add(unsigned x) { return x; }", encoding="utf-8")
            command = ["dotnet", str(TRANSLATOR), "--c", "--export",
                       "add", str(source), str(target)]
            env = os.environ.copy()
            env["REFINE_ZIG"] = git
            result = subprocess.run(command, env=env, capture_output=True, text=True, check=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Zig 0.17.1 is required; found git version", result.stderr)

            env["REFINE_ZIG"] = str(Path(directory) / "missing-zig")
            result = subprocess.run(command + ["--zig", git], env=env,
                                    capture_output=True, text=True, check=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Zig 0.17.1 is required; found git version", result.stderr)
            self.assertFalse(target.exists())

    def test_cli_refine_zig_and_path_fallback(self):
        zig = os.environ.get("REFINE_ZIG") or shutil.which("zig")
        if not zig or not Path(zig).is_file():
            self.skipTest("set REFINE_ZIG to a Zig compiler or add Zig to PATH")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "input.c"
            target = Path(directory) / "out.lean"
            source.write_text("unsigned add(unsigned x) { return x; }", encoding="utf-8")
            command = ["dotnet", str(TRANSLATOR), "--c", "--export",
                       "add", str(source), str(target)]
            env = os.environ.copy()
            env["REFINE_ZIG"] = zig
            result = subprocess.run(command, env=env, capture_output=True, text=True,
                                    timeout=180, check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("translatedProgram", target.read_text(encoding="utf-8"))

            env["PATH"] = str(Path(zig).parent) + os.pathsep + env["PATH"]
            missing = Path(directory) / "missing.c"
            for value in (None, " "):
                with self.subTest(refine_zig=value):
                    if value is None:
                        env.pop("REFINE_ZIG", None)
                    else:
                        env["REFINE_ZIG"] = value
                    result = subprocess.run(
                        ["dotnet", str(TRANSLATOR), "--c", "--export",
                         "add", str(missing), str(target)],
                        env=env, capture_output=True, text=True, timeout=180, check=False,
                    )
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("compiler zig exited with code", result.stderr)


if __name__ == "__main__":
    unittest.main()
