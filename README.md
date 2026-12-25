# Refine

Refine is an experimental Lean 4 project for reasoning about the **running
time of algorithms on a word-RAM model**. It lets you write an algorithm in C
and translate supported compiled code into a small language defined in Lean.
You can then run that model on concrete inputs and work towards proofs of its
correctness and time complexity.

**Refine is not yet a finished verifier.** It supports a subset of compiled
programs, generates proof templates rather than proofs, and has not been
proved to translate WebAssembly correctly in general. See
[Current status and limitations](#current-status-and-limitations).

For a step-by-step Windows walkthrough, see [readme-dumb.md](readme-dumb.md).

## What problem is Refine trying to solve?

When we say that an algorithm takes O(n) or O(n log n) time, we are counting
operations under a mathematical model. Refine's intended model is a **word
RAM**: values fit into fixed-width words, and a cost model says which
operations are available and how much they cost.

This is not a measurement of seconds on your computer. A word operation can
be assigned a cost of 1 in the model even though real hardware takes a
different amount of time. Conversely, an arbitrary-precision value may require
multiple words and multiple operations; it is not automatically a single
unit-cost word operation.

The goal is to make the modeled program and its cost precise enough to reason
about in Lean. C is a convenient way to describe the input algorithm; the
object of the proof is the generated **Refine model**, not C source code
directly.

## How it works

```text
C source
  -> Zig compiles and optimizes it into WebAssembly
  -> Refine's C# translator reads the WebAssembly
  -> a Lean file describes the program using Refine operations
  -> you run the model and write proofs about its behavior and cost
```

For example, `examples\c\sum.c` loops over an integer array and sums its
elements. Zig compiles it, and Refine translates the resulting supported
WebAssembly into a Lean definition. Running that definition on the example
array `[3, 5, 9]` returns `17` along with a modeled cost.

Comments and preprocessing directives such as `#include` are handled by the
C compiler. They are not translated individually. Compilation can fail if,
for example, a header or linked function is unavailable. Translation can
also fail if the resulting WebAssembly contains an unsupported type,
instruction, or import. Always check the command's result: a failed
translation can leave an older output file in place.

Refine can also accept a supported `.wasm` file directly, and has an
experimental path for suitable self-contained Rust crates. The main workflow
described here is C.

## The Refine language and its costs

Refine's language is a set of Lean data types representing operations such as
reading or setting a local variable, integer arithmetic, loading or storing
memory, branching, loops, and function calls. For example:

```lean
def increment : Refine.Stmt 64 :=
  .set 0 (.bin .add (.get 0) (.const 1))
```

This describes adding 1 to local variable 0 using 64-bit words. It is not
Lean evaluating a native C program. Refine defines the meaning of its
operations and keeps track of state and execution cost.

The core language is parameterized by word width. Values are `BitVec w`, so
integer arithmetic is finite-width and can wrap. The current translator
generates **64-bit Refine words** and models **32-bit WebAssembly memory
addresses**. This finite configuration is important when interpreting a
claim about an unbounded input size.

`Refine\Core\CostModel.lean` defines costs for operations such as arithmetic,
loads, stores, branches, and calls:

| Model | Behavior |
| --- | --- |
| `baseModel` | Allows all modeled binary operations, including word-sized division, and assigns unit costs. |
| `minimalModel` | Allows only addition, subtraction, multiplication, unsigned less-than, and equality as binary operations; other binary operations get stuck. |
| `logCostModel` | Allows the modeled binary operations and assigns costs based on operand bit lengths. |

These are choices of mathematical cost model, not claims about physical
timings. You can define another `CostModel`. The costs apply to **Refine
operations**: one WebAssembly instruction may translate to several of them,
including operations for temporary values and bounds checks. The resulting
cost is therefore not an exact WebAssembly instruction count.

For example, `malloc` is currently compiled as allocator code and its
individual operations are charged. There is no current setting to make only
`malloc` free or unit-cost.

## Running a model versus proving a theorem

Refine provides two ways to describe execution:

- `run` is a fuel-limited interpreter. For a concrete initial state it can
  produce an outcome and a cost. Fuel limits how much interpreter work is
  attempted; it is **not** the cost being measured. `none` can indicate
  fuel exhaustion or another stuck execution.
- `Exec` is a Lean proposition relating a program and its initial state to
  an outcome and a cost. It is used to state claims about executions.

Running a model on a few examples is useful testing, but it does not prove a
claim for every valid input. The generated Lean file contains commented definition skeletons for valid
inputs, correct output, a cost bound and a comparison function, followed by
theorem templates for:

1. **Termination:** execution produces a result for the specified inputs.
2. **Correctness:** the returned result and final state satisfy your
   specification.
3. **Cost bound:** the execution cost is at most a bound you define.
4. **Big-O:** the bound has the asymptotic growth rate you claim.

You must define the inputs, specifications and bounds, supply any needed
invariants, and write the proofs. A Lean declaration containing `sorry` is an
unfinished proof, even if the file builds. Correctness and cost templates are
conditional on an execution; termination is a separate obligation.

The interpreter's `run_sound` theorem is proved, but `run_complete` is not.
There is no verified theorem connecting all supported C/Wasm translations to
their generated Refine models. Consequently, even a completed proof about a
generated model does not yet formally establish the same claim about the
original C program.

## Getting started

You need Lean and Lake through `elan` (the repository's `lean-toolchain`
selects the Lean version), Mathlib, the .NET 8 SDK or later, and Zig
**0.17.1** for C input. Python 3 is needed to run translator tests.

From PowerShell in the repository root, prepare Lean and build the translator:

```powershell
lake exe cache get
lake build Refine.Core.Semantics
dotnet restore tools\translate\Refine.Translator\Refine.Translator.csproj
dotnet build tools\translate\Refine.Translator\Refine.Translator.csproj --no-restore --no-dependencies
```

The initial Lean and .NET setup may need network access. For later translator
builds, the final command avoids restoring or rebuilding dependencies.

Zig can be on `PATH`, or `REFINE_ZIG` can contain the full path to its
executable. The `--zig PATH` option overrides both. Zig's version command is
`zig version`, not `zig --version`.

Translate the included C example and check the generated Lean file:

```powershell
dotnet tools\translate\Refine.Translator\bin\Debug\net8.0\Refine.Translator.dll --c --export array_sum examples\c\sum.c Generated.lean
lake env lean Generated.lean
```

Open `Generated.lean` to see the model and commented proof templates. For the
complete example showing how to provide an array and execute the model, see
[readme-dumb.md](readme-dumb.md). `--export` selects the C function to
translate; multiple C source files can be passed before the output filename.

Run the translator tests with:

```powershell
python -B -m unittest discover -s tools\translate -p "test_*.py" -v
```

Some integration tests require Zig, Lean, Node.js or a Rust
`wasm32-unknown-unknown` target. Tests can skip when prerequisites are
missing. The detailed commands, initialization contract and coverage
inventory are in `tools\translate\README.md`.

## Current status and limitations

| Area | Current state |
| --- | --- |
| Integer algorithms | Many integer operations and control-flow forms are implemented. Arrays, structs, pointers, allocation, indirect calls and `setjmp`/`longjmp` have tested examples; not every valid program or combination has been tested. |
| Floating point and SIMD | WebAssembly floating-point and SIMD types and instructions are not supported. An unused C declaration may be optimized away, but generated floating-point or SIMD code is rejected. |
| External services | WebAssembly imports, including host services such as file I/O, are unsupported. Multiple C files can be statically linked; general Wasm-module linking is not supported. |
| Memory and allocation | One 32-bit-addressed Wasm memory is modeled. Memory64, multiple memories, threads and atomic instructions are unsupported. Memory growth can fail; the default resource policy permits growth within the modeled limits. |
| Costs | Costs describe generated Refine operations, not wall-clock time or necessarily one cost per Wasm instruction. `malloc` does not have a separately configurable fixed cost. |
| Proofs | The generated proof templates are not proofs. Interpreter completeness, translation correctness, and several library and example theorems remain unfinished. |

Inputs must be valid and C code must avoid undefined behavior. By default,
the translator adds Wasm memory-bounds checks. `--assume-in-bounds` removes
them and should only be used when the caller can establish that all accesses
are in bounds. The generated model stores one Wasm byte per Refine memory
word and requires correct initialization and preservation of module state;
see `tools\translate\README.md`.

## Repository guide

| Path | Contents |
| --- | --- |
| `Refine\Core` | Operations, language syntax, state, cost models and execution semantics. |
| `Refine\Logic` | Cost-annotated proof interfaces and rules; the verification-condition generator is a placeholder. |
| `Refine\Lemmas`, `Refine\Routines`, `Refine\Input` | Supporting lemmas, routines and input descriptions; some proofs remain unfinished. |
| `Refine\Examples` and `examples\c` | Lean case studies and example C algorithms. |
| `tools\translate\Refine.Translator` | C# WebAssembly-to-Refine translator and C/Rust command-line entry points. |
| `tools\translate\test_*.py` | Translator and integration tests. |
| `src\spec.md`, `docs\ARCHITECTURE.md` | Original scaffold specification and architecture. The original spec predates the implemented translator. |

The Dijkstra example in `tools\translate\examples\dijkstra.c` is tested on
selected small graph inputs. It demonstrates the pipeline, not a proof of
correctness or complexity.
