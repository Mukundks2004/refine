# Experimental Wasm translator

```powershell
dotnet build tools\translate\Refine.Translator\Refine.Translator.csproj --no-dependencies
dotnet tools\translate\Refine.Translator\bin\Debug\net8.0\Refine.Translator.dll input.wasm Generated.lean
python -B -m unittest discover -s tools\translate -p "test_*.py" -v
```

For C input, pass `--c --export FUNCTION`; this compiles using `zig cc` on
`PATH` in `wasm32-wasi` reactor mode and links Zig's libc before translation.
The C path requires Zig **0.17.1** and checks its version before compilation;
the version and target flags fix the toolchain being tested.
The translator chooses Zig in this order: `--zig PATH`, the `REFINE_ZIG`
environment variable (the path to `zig.exe`), then `zig` on `PATH`.
Allocation using `malloc`, `free`,
`calloc`, and `realloc` is covered by integration tests. The C path enables
Zig's setjmp lowering and models the legacy Wasm exception instructions it
emits for `setjmp` and `longjmp`; this does not support every exception opcode.
C source files can be compiled and statically linked together by passing all
their paths before the output path: `--c --export run main.c helper.c Generated.lean`.
C programs that require
OS imports, such as file I/O, are still rejected. For Rust
input, pass `--rust` (and `--export FUNCTION` when there is more than one
function export); this invokes `rustc` with the `wasm32-unknown-unknown` target
and requires a suitable self-contained crate, such as a `#![no_std]` library.
These compilation modes do not add support for arbitrary libraries or imports.

The translator accepts a restricted WebAssembly module containing functions
with integer or function-reference parameters, results, and locals. It supports
direct calls and indirect calls through one internally initialized mutable
function table, integer constants, locals, arithmetic, comparisons, bitwise
operations and shifts, blocks, loops, conditionals, branches, returns, drop,
select, integer conversions, and branch tables. Integer globals and active data
segments with constant offsets are supported. Typed blocks may have parameters
and multiple results. Supported
instructions in unreachable code are validated using Wasm's polymorphic stack
rules. Passive data and element segments, bulk initialization, and internal
table mutation are supported. Legacy `try`, `catch`, `catch_all`, `throw`,
`rethrow`, and `delegate` are supported; newer exception forms are rejected.
Imported tables and other imports are rejected.
Exported tables can be manipulated using the generated `functionTableSize`,
`functionTableGet`, and `functionTableSet` helpers, using this module's function
indices; references to functions from other modules are not supported. Other
unsupported constructs are rejected. When there is more than one
exported function, select one with `--export NAME`.

## Coverage inventory

This is an implementation inventory, not a proof of complete compiler coverage.
The C compiler is pinned to Zig 0.17.1 and the flags in `Program.cs`.

| Area | Implemented | Boundary or evidence |
| --- | --- | --- |
| Scalar integer operations | i32/i64 comparisons, arithmetic, shifts, rotations, bit counts, wrap and integer extensions | All 66 opcode forms are differentially tested on selected inputs against Node. |
| Integer memory operations | All 19 scalar integer loads/stores, memory size and growth, bulk copy/fill/init/drop | Loads/stores are differentially tested on selected values and bounds; growth uses the policy below. |
| Control flow | Blocks, loops, if/else, branches, branch tables, direct and indirect calls, multi-value results | Tests include typed blocks, large branch tables, many call targets and traps. |
| Function tables | One mutable funcref table, indirect calls, table size/grow/fill/copy/init/drop | External module function references and imported tables are not supported. |
| Exceptions | Tags and legacy try/catch/catch_all/throw/rethrow/delegate | C `setjmp`/`longjmp` is tested; newer exception instructions and imported tags are not supported. |
| Module state | Integer/funcref globals, start/reactor initialization, active/passive data and element segments | Offsets and global initializers are restricted to the forms accepted by the translator; imports are rejected. |
| Other types/features | None | Floating point, SIMD, threads/atomics, memory64, multiple memories or tables, and external host imports are rejected; these are not needed by all integer algorithms. |

These tests do not cover all inputs, compiler output or instruction combinations.
`run_sound` is proved, but `run_complete` remains unproved, and there is no
verified translation-correctness theorem.

The generated file defines `Refine.Generated.translatedFunction` and
`Refine.Generated.translatedProgram`, using 64-bit words. i32 operations are
masked to 32 bits and signed comparisons sign-extend their operands. Operand
stack values are captured in temporary locals, which add Refine cost; it is
not an exact Wasm instruction count.

For a function with multiple results, `.returned` contains the first result.
`Refine.Generated.translatedResultTail finalState` reads the remaining results,
in order, from reserved memory. Internal calls copy those values into locals
immediately, before another call can overwrite them. Those memory operations
also contribute to the generated Refine cost.
Function references are encoded as zero for null and one plus the function
index otherwise. This encoding and the internal table are stored in reserved
Refine memory; they are not host-language function pointers.

Initialize the memory of a fresh module instance with
`Refine.Generated.initialMemory (fun _ => 0)`. This installs the module's
active data segments, initial global values, and memory size. It also zeroes
the not-yet-allocated part of the 32-bit address space, regardless of the
supplied base memory. Place input bytes inside the current Wasm memory, outside
initialized regions and preserve the returned memory between calls; do not
reinitialize it for every call. Do not write to unallocated addresses between
calls. The Wasm start function and, for `--c` output, the reactor initializer
run automatically on the first call to `translatedFunction`; the initialized
flag is preserved in memory. To initialize before writing inputs, run
`initializeModule` with `translatedProgram` on the fresh state, preserve the
resulting memory, and then place the inputs. Globals, segment state, memory
size, the initializer flag, extra function results, and table state use reserved
64-bit addresses disjoint from 32-bit Wasm memory. For
example:

```lean
def input : Refine.State 64 :=
  { locals := fun _ => 0
    mem := Refine.Generated.initialMemory (fun _ => 0) }
```

The output includes commented definition skeletons for `inputValid`,
`outputCorrect`, `costBound` and `complexity`, followed by theorem templates
for termination, correctness, an execution-cost bound, and Big-O. Follow the
generated instructions to add the Mathlib import and uncomment the block,
then replace every `sorry` with an algorithm-specific definition or proof.
The block is only a starting point: the input-size measure and specifications
are not inferred. Cost and correctness statements are conditional on an
execution; termination is a separate obligation.

Integer division and remainder check zero divisors and signed division overflow;
these cases produce a trapped outcome. These checks add Refine cost.

Integer loads and stores, including narrow and signed loads, `memory.copy`, and
`memory.fill` check Wasm memory bounds by default. Each Wasm byte is represented
by one Refine memory word; loads and stores use little-endian byte order. The
optional `--assume-in-bounds` omits those checks and requires the caller to
ensure every access is in bounds. `memory.grow` and `table.grow` return the old
size on success or `0xffffffff` on failure. Growth within the declared maximum
consults `State.resourceAvailable` at `State.resourceAttempts` and advances
the counter; `false` models host allocation failure. Requests exceeding the
maximum fail without consulting the policy. The default policy always permits
growth. Preserve these state fields between calls to model a sequence of host
decisions. Fresh pages are already zero in the total Refine memory, so growing
updates the modeled size without charging for zeroing; its cost is not an
exact host allocation cost. Traps produce an explicit `.trapped` outcome;
`none` still represents fuel exhaustion or other stuck executions.

The generated program uses 64-bit words and Wasm's 32-bit memory addressing.
Care is needed when interpreting asymptotic claims for these finite input sizes;
the template does not by itself establish an unbounded-size complexity result.
The translator has not been proved semantics-preserving. Integration tests
compile small C and Rust examples, including a Dijkstra implementation with
caller-supplied scratch arrays, and execute generated Lean on concrete inputs.
Set `REFINE_ZIG` to the Zig executable if it is not on `PATH`; Rust tests require
`wasm32-unknown-unknown`.
