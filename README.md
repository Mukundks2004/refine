# Refine

Refine is being rebuilt to translate well-behaved C17 algorithms into a
proof-friendly Lean DSL for running-time analysis under a RAM cost model.
The user supplies a proposed complexity bound and completes one Lean
complexity theorem.

**Current status: Step 1, clean baseline.** The legacy Wasm translator and
its unfinished proof infrastructure have been removed. There is no
automatic C-to-Lean translator yet.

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

The next step is a source-aware C frontend adapter. The first automatic
workflow spans Steps 2-5 and must preserve the small-proof interface before
broader C support is added. Legacy sources remain recoverable in Git history.
