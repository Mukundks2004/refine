# Refine

Refine is being rebuilt to translate well-behaved C17 algorithms into a
proof-friendly Lean DSL for running-time analysis under a RAM cost model.
The user supplies a proposed complexity bound and completes one Lean
complexity theorem.

**Current status: Step 4, automatic bounded-loop translation.** The typed C
frontend generates Lean DSL programs for the three acceptance algorithms.
Completed Lean proofs establish O(n^2) for the generated bubble sort and
O(n) for generated prefix sum and increment-all, for arbitrary input sizes.
The safe file-generation/proof-ownership workflow is Step 5; broader C
semantics remain later work.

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
remains pinned and available for later work; its installed cache is not
removed or reinstalled by the reset.

`lake build Refine` checks the reusable DSL/proof library. The root no longer
imports the experiment, algorithm examples, or their test entry points.

## Reusable Lean library

`import Refine` (or `import Refine.HighLevel`) exposes `Refine.HighLevel`:
syntax/state, executable semantics, cost policy, conservative budgets, and
proved execution-cost/complexity rules. It imports only `Std`, not Mathlib.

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
output/cost agreement with the preserved experiment. Initial indices remain
nonnegative naturals; signed marked-`Int` support is still Step 6. See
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

`--emit-lean` writes the complete generated module to stdout only after
successful translation. It does not create or overwrite proof files.
Checked-in `Refine\Generated` modules are actual translator outputs;
`Refine\Proofs` contains separately maintained, completed 7/4/4-line proof
bodies against those definitions. No generated program is hand-repaired.
The proposed growth changes the theorem's claim, not the program.

The current lowering supports u32 array data/locals, addition, assignments,
comparisons/branches, and checked canonical nested loops with pure affine
index bounds. It rejects mutable counters/bounds, effects in index
expressions, pointer aliases, and unsupported casts. Signed expressions
are normalized as a whole before converting to the nonnegative DSL.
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

Next is Step 5: safe generated-file management and a user-owned proof
template. The first usable command workflow must preserve the small-proof interface
before broader C support is added. Legacy sources remain recoverable in
Git history.
