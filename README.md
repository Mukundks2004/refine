# Refine

Refine translates well-behaved C17 algorithms into a
proof-friendly Lean DSL for running-time analysis under a RAM cost model.
The user supplies a proposed complexity bound and completes one Lean
complexity theorem.

**First-version acceptance passed for the [supported C17 dialect](docs/CONVENTIONS.md).**
Completed Lean proofs establish O(n^2) for generated bubble sort and O(n)
for generated prefix sum, increment-all, running maximum, and
[linear search](docs/GETTING-STARTED.md#try-a-function-that-returns-a-result).
Linear search takes a read-only array and a separate key, and returns an
`int` instead of modifying the input.
A fresh endpoint-spread example has a constant-cost proof and tests marked
values and indices beyond 64 bits in Lean. The `generate`/`check` commands
manage readable generated files and a protected, user-owned proof.

## Try bubble sort yourself

```powershell
.\refine.ps1 generate examples\c\bubble_sort.refine.json --name BubbleSort
.\refine.ps1 check BubbleSort
```

Inspect `Refine\Workspace\BubbleSort\Generated.lean` and its completed
`Proof.lean`. To try independently, generate a fresh workspace with a new
name; its `Proof.lean` starts with `sorry` and its check fails until the
proof is complete. Regeneration never overwrites a proof, and `check`
rejects admissions and stale inputs. The separate reference solution is
not imported into an exercise.
See **[Your first complexity proof](docs/GETTING-STARTED.md)** for the
generated DSL, exact workflow, and current language boundaries.
Use a [custom Lean claim](docs/GETTING-STARTED.md#use-a-custom-complexity-claim)
for tight bounds, user-defined growth rates, or more than one size measure.

The preserved feasibility experiment has completed proofs of bubble sort's
O(n^2) and prefix sum's O(n) execution costs. Its DSL programs are manually
encoded, not generated. Its regression checks transitive axiom dependencies
for admissions and compares 254 compiled-C/DSL executions.

## Run the baseline

From PowerShell in the repository root:

```powershell
lean --version
node --version
zig version
python -B -m unittest discover -s tools\feasibility -p "test_*.py" -v
```

Lean is pinned by `lean-toolchain`. The C reference tests use Zig **0.17.1**
and Node.js. Zig can be on `PATH`, or selected with:

```powershell
$env:REFINE_ZIG = 'C:\path\to\zig.exe'
```

These are checks using installed tools, not installation commands. Missing
tools cause integration tests to skip; a skipped test is not a verified
baseline. The experiment itself needs only Lean's `Std` library. Mathlib
is pinned and available for the optional asymptotics bridge.

`lake build Refine` checks the reusable DSL/proof library. The root no longer
imports the experiment, algorithm examples, or their test entry points.

## Reusable Lean library

`import Refine` (or `import Refine.HighLevel`) exposes `Refine.HighLevel`:
syntax/state, executable semantics, cost policy, conservative budgets, and
proved execution-cost/complexity rules. It does not import Mathlib.
Use `simp [refine_cost]` to simplify modeled costs and
`Flow.complexity_of_staticBudget` for straight-line code and simple
conditionals. For loops or calls needing custom bounds, see the
[proof rules](docs/GETTING-STARTED.md#reusable-proof-rules).
Import `Refine.HighLevel.BigO` explicitly for the Mathlib `IsBigO` bridge.

`Refine\HighLevel\Examples.lean` contains manually encoded library clients.
Bubble sort's O(n^2) and prefix sum's O(n) proofs still take 7 and 4 lines
of proof, using `complexity_of_budget` with `unitCost`. These prove uniform
eventual bounds for arbitrary sizes and states, not just the regression
inputs. These manual clients remain separate from the generated-program
acceptance proofs.

```powershell
lake build Refine Refine.HighLevel.Examples
python -B tools\feasibility\test_feasibility.py FeasibilityTests.test_reusable_core_proofs_and_reference_agreement -v
```

The test checks proof axioms, primitive/branch/loop costs, and exact
output/cost agreement with the preserved experiment. The initial range
indices are nonnegative naturals; marked scalar locals use `Int`. General
control, typed memory, and internal calls are supported for the
documented slice. See
`docs\CONVENTIONS.md` for the library and cost-policy boundaries.

## Inspect a C input

The new frontend needs the .NET 8 SDK or later, in addition to Zig 0.17.1.
Restore once for the new project, then build without dependency rebuilds:

```powershell
dotnet restore tools\source\Refine.SourceTranslator\Refine.SourceTranslator.csproj
dotnet build tools\source\Refine.SourceTranslator\Refine.SourceTranslator.csproj --no-restore --no-dependencies
$ast = dotnet tools\source\Refine.SourceTranslator\bin\Debug\net8.0\Refine.SourceTranslator.dll examples\c\bubble_sort.refine.json | ConvertFrom-Json
$ast.declarations | Select-Object id, name, scopeId
python -B -m unittest discover -s tools\source -p "test_*.py" -v
```

The frontend uses `REFINE_ZIG` or `zig` on `PATH`; `--zig PATH` overrides
both. Metadata source paths are relative to the metadata file. Success
emits one JSON source-tree report to stdout; errors go to stderr with a
nonzero exit and no partial report.

The report preserves declaration references, scopes, typedefs, casts,
expression side effects, loop child slots, and source spans. Its initial
node subset and current limitations are documented in
`docs\CONVENTIONS.md`. **A parsed AST is not a DSL program or a complexity
proof.** Use the separate lowering mode below to produce a DSL program.

## Translate C and check its complexity proof

```powershell
dotnet tools\source\Refine.SourceTranslator\bin\Debug\net8.0\Refine.SourceTranslator.dll --emit-lean examples\c\bubble_sort.refine.json
lake build Refine.Proofs.BubbleSort Refine.Proofs.PrefixSum Refine.Proofs.IncrementAll
python -B -m unittest discover -s tools\source -p "test_translation.py" -v
```

The lower-level `--emit-lean` interface writes the complete generated module to stdout only after
successful translation. It does not create or overwrite proof files.
Checked-in `Refine\Generated` modules are actual translator outputs;
`Refine\Proofs` contains separately maintained, completed proofs against
those definitions. No generated program is hand-repaired.
The proposed growth changes the theorem's claim, not the program.

The current lowering supports scalar expressions, checked canonical ranges,
and a separate general-control path for mutable loops, switch and control
transfers. Typed-memory lowering supports mutable array indices, named
structs, pointers, aliases, and marked array elements and fields. Cross-type
pointer casts and byte reinterpretation of marked values are rejected.
Ordinary C entry types can use the `machine` input model with named
scalars and typed pointer or buffer views, without source rewrites. Machine
claims give pointwise budgets; the marked model is for unbounded sizes.
See the [ordinary signature example](docs/GETTING-STARTED.md#use-an-ordinary-c-signature).
Internal calls, callbacks, direct and mutual recursion, and marked
arguments/returns are supported in the documented C17 dialect. Recursive
calls get fresh frames and are not capped by a fixed depth in the model.
Lean supplies recurrence-based cost rules; a checked bound does not by
itself establish termination.
`double` uses IEEE-754 binary64 rather than real numbers. Arithmetic,
comparisons, and integer conversions work in expressions, including with
`double` values stored in arrays and structs or passed through calls.
Include [`refine_alloc.h`](include/refine_alloc.h) for `malloc` and `free`.
The abstract model charges one unit each to reserve and release a block;
reservation does not initialize it. Arbitrary external calls remain
unsupported.
Signed expressions are normalized as a whole before converting to the
nonnegative DSL.
Explicit operation events conservatively charge source work removed by
normalization; these are not exact C instruction counts.

Tests audit the three proofs for admissions and compare compiled C with
actual generated executions, including fresh shadowing, affine-index,
empty-loop, and wraparound cases. Concrete tests supplement the general
complexity theorems; they are not their input-size domain.

## Where to look

| Path | Purpose |
| --- | --- |
| `SPEC-COMPLEXITY.md` | Authoritative requirements for the rewrite. |
| `IMPLEMENTATION-PLAN.md` | Steps, estimates, dependencies, and acceptance gates. |
| `FEASIBILITY-QUESTIONS.md` | Agreed decisions and the bounded experiment's results. |
| `docs\CONVENTIONS.md` | Concrete C target, abstract-model boundary, metadata, and planned generated-file contract. |
| `Refine\Experiments\Feasibility.lean` | Executable candidate DSL and completed generic/algorithm cost proofs. |
| `Refine\HighLevel` | Reusable syntax, cost policy, runner, budget/complexity proofs, and separate example/test clients. |
| `examples\c` | Bubble sort, prefix sum, and increment-all acceptance inputs with metadata. |
| `tools\feasibility` | Proof, C/DSL comparison, and acceptance-fixture tests. |
| `tools\source` | New typed C frontend and CLI integration tests. |
| `Refine\Generated`, `Refine\Proofs` | Deterministic generated programs and separate completed complexity proofs. |

Step 5 preserves the small-proof interface through the usable command
workflow. Step 6 supports scalar expressions and marked locals. General-flow
complexity proofs bound terminating executions and do not establish termination;
reusable invariant and decreasing-rank rules support loop proofs.
The supported slice and limits are in `docs\CONVENTIONS.md`. Legacy
sources remain recoverable in Git history.
