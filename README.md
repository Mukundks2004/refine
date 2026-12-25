# Refine

Refine is an unfinished Lean 4 project for reasoning about costs on a
parameterized `BitVec` word RAM. The design is in `src\spec.md`.

**Status:** The core interpreter, structured control flow, and several routines
are executable. Correctness and cost proofs still contain `sorry`, including
interpreter agreement; merge sort remains a specification, not a verified
implementation. The experimental Wasm translator supports a limited subset,
not arbitrary C or Rust. It emits commented proof templates, not verified
theorems. Do not treat generated programs or theorem statements as verified.

## Getting started

Install the Lean toolchain in `lean-toolchain`, .NET 8 SDK or later, and Zig
0.17.1 for C input. Python 3 is needed for
the test suite. From the repository root:

```powershell
lake exe cache get
lake build Refine.Core.SemanticsTest
dotnet build tools\translate\Refine.Translator\Refine.Translator.csproj --no-dependencies
```

Translate the included C array-sum function:

```powershell
dotnet tools\translate\Refine.Translator\bin\Debug\net8.0\Refine.Translator.dll --c --export array_sum examples\c\sum.c Generated.lean
lake env lean Generated.lean
```

To execute it on the array `[3, 5, 9]`, create a small Lean driver:

```powershell
Set-Content RunSum.lean 'import Refine.Core.Semantics'
Get-Content Generated.lean | Add-Content RunSum.lean
@'
open Refine

def input : State 64 :=
  { locals := fun i => if i = 0 then 16 else if i = 1 then 3 else 0
    mem := Generated.initialMemory (fun a =>
      if a = 16 then 3 else if a = 20 then 5 else if a = 24 then 9 else 0) }

#eval match run (baseModel 64) Generated.translatedProgram 500
    Generated.translatedFunction.body input with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none
'@ | Add-Content RunSum.lean
lake env lean RunSum.lean
```

The expected result is `some 17`.

The translator also includes a tested Dijkstra example at
`tools\translate\examples\dijkstra.c`. Its generated Lean executes for a small
graph in the integration tests; that test is not a proof of correctness or
complexity.

Refine has total word-addressed memory, whereas Wasm memory is bounded and
byte-addressed. The generated program uses one Refine word per Wasm byte and
checks bounds by default. Initial memory must encode the Wasm bytes, and the C
program requires valid inputs and no undefined behavior. `--assume-in-bounds`
omits bounds checks only when the caller can guarantee all accesses are valid.

The translator is implemented in C#. It does not yet support every
self-contained integer program: for example, imports and cross-module function
references are unsupported. The C path links Zig's
libc and initializes its reactor on the first call. Growth succeeds by default;
the state can model host allocation failures. See `tools\translate\README.md` for the
module-initialization contract and current coverage.

Run the translator tests with:

```powershell
python -B -m unittest discover -s tools\translate -p "test_*.py" -v
```

C integration tests require Zig on `PATH` or its executable path in
`REFINE_ZIG`; Rust tests require the `wasm32-unknown-unknown` target. See
`tools\translate\README.md` for supported instructions and limitations.
