# Refine Wasm-to-Lean translator placeholder

This directory is reserved for the planned integer-only WebAssembly translator.
It is not implemented in this scaffolding phase.

## Inputs

The planned translator accepts integer-only `.wasm` lowered by:

- `clang --target=wasm32 -O1 -nostdlib`
- `rustc --target wasm32-unknown-unknown` with `#![no_std]`

## Mapping

- Wasm `i64` operations become `w`-bit `Refine` operations.
- Wasm `i32` operations become `w`-bit operations followed by masking to 32 bits.
- Operand-stack expressions are folded into `Refine.Core.Syntax.Expr` values.
- Structured control flow is emitted as `block`, `loop`, `br`, and `brIf` statements.

## Output

The translator will emit a Lean file containing a `Refine.Program` and theorem stubs
with `sorry` proofs. Those stubs will describe correctness, exact cost, and asymptotic cost.

The implementation language is open: Lean may provide in-process translation, or the
translator may be an external tool emitting Lean terms. Reuse of an existing Lean Wasm
parser such as Talos or WasmLean remains an open option.
