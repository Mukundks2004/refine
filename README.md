# Refine

Refine is being rebuilt to translate well-behaved C17 algorithms into a
proof-friendly Lean DSL for running-time analysis under a RAM cost model.
The user supplies a proposed complexity bound and completes one Lean
complexity theorem.

**Current status: Step 2, typed C frontend.** A new C# command validates input
metadata and obtains an inspectable typed source tree from Zig's embedded
Clang. The legacy Wasm translator remains removed. There is no automatic
C-to-Lean translation yet.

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

`lake build Refine` checks the Lean library root, which now exposes only the
feasibility experiment. It does not build the retired translator.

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
proof.** Steps 3-5 supply the reusable proof library and generated workflow.

## Where to look

| Path | Purpose |
| --- | --- |
| `SPEC-COMPLEXITY.md` | Authoritative requirements for the rewrite. |
| `IMPLEMENTATION-PLAN.md` | Steps, estimates, dependencies, and acceptance gates. |
| `FEASIBILITY-QUESTIONS.md` | Agreed decisions and the bounded experiment's results. |
| `docs\CONVENTIONS.md` | Concrete C target, abstract-model boundary, metadata, and planned generated-file contract. |
| `Refine\Experiments\Feasibility.lean` | Executable candidate DSL and completed generic/algorithm cost proofs. |
| `examples\c` | Bubble sort, prefix sum, and increment-all acceptance inputs with metadata. |
| `tools\feasibility` | Proof, C/DSL comparison, and acceptance-fixture tests. |
| `tools\source` | New typed C frontend and CLI integration tests. |

Next is Step 3: package the working DSL/proof core. The first automatic
workflow completes at Step 5 and must preserve the small-proof interface
before broader C support is added. Legacy sources remain recoverable in
Git history.
