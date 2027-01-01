# Refine: implementation and acceptance plan

## Goal

Write a self-contained algorithm in ordinary C, tell Refine what the input
sizes and running-time claim mean, and get readable Lean plus a theorem to
prove. Use the real checker to verify that theorem against the translated
program and the selected RAM cost model. For an ordinary algorithm, the
proof should be the argument a researcher would make on paper, not a tour
of interpreter fuel, memory slots, or compiler lowering.

[SPEC-COMPLEXITY.md](SPEC-COMPLEXITY.md) describes the C and RAM model
contract. This plan replaces the old implementation milestones and their
first-version acceptance gate. Passing that gate demonstrated a working
prototype, not the goal above. The conventional linear search translated
but needed about 70 lines of proof. The supplied binary search was rejected
as written; with permitted type changes it translated, but the CLI could
not state its logarithmic bound. Both are known failures to fix, not fresh
acceptance examples.

## 1. Make the claim independent of the translator

- Let users name a Lean growth function in their proof workspace. The CLI
  must not require a growth family or exponent it already knows. Keep
  existing power metadata working as shorthand. A claim-only change must
  not change the generated program or its cost semantics.
- Support multiple size parameters and explicit valid-input conditions: for
  example, input length and key width, or vertices and edges. Make the
  asymptotic domain and worst-case quantifiers explicit. Define upper and
  lower bounds on the same cost model and input domain; check tight bounds
  against both. For a worst-case lower bound, allow a witness family of
  valid inputs whose executions incur the claimed work. A bound on all
  completed runs alone is not a lower bound or a termination proof.
  If the claim is amortized or expected rather than worst-case, define
  the operation sequence or probability model and check that claim
  explicitly; do not silently change the meaning of the bound.
- Exercise the interface with logarithms, `n log n`, fractional exponents
  such as `n^(log₂ 7)`, and multivariate bounds. For a model that counts
  natural-number operations, use the appropriate ceiling or a comparison
  via the real-valued asymptotics interface. These are examples of the
  interface, not an allowlist of growth functions.
- Bind the checked theorem to the actual generated program, model, size
  measures, and chosen claim. Audit transitive dependencies, including
  user-supplied definitions and helpers. Keep assumptions visible and
  distinguish a verified bound from an assumption or a weaker theorem.

**Exit:** The CLI audits user-defined growth and tight-bound claims; it
rejects a substituted claim, a mismatched domain or cost model, stale
output, and admitted or assumed bounds. Preserve the old workflow.

**Status: complete.** `Claim.lean` separates the size domain, valid inputs,
and growth from the generated program. CLI regression tests check tight
logarithmic, linearithmic, square-root, and two-variable claims, plus
amortized sequence and weighted expected costs. They also check that legacy
power workspaces still pass and that changing a claim does not regenerate
the program. These are interface tests, not proofs of binary search or
Strassen and not part of the post-freeze acceptance suite.

## 2. Translate C as people write it

- Separate entry and size metadata from C types. Accept ordinary integral
  lengths and signed arrays, scalar-only inputs, multiple buffers and size
  parameters, and pointer-based inputs described by memory/layout
  contracts rather than one mandatory array. Keep explicit `refine_index`
  annotations available; do not require source rewrites merely to select
  an easy lowering path.
- Preserve defined, fixed-width C execution. Keep mathematical size
  measures separate from C machine values. Where an asymptotic claim needs
  an unbounded domain, require an explicit abstraction or model of the
  executable family. Do not silently widen machine arithmetic or accept a
  vacuous bound whose threshold is above all representable inputs.
- Track coverage across **combinations** of control flow, expressions,
  arrays, structs, aliases and pointer arithmetic, calls and callbacks,
  recursion, floating point, and allocation. Reuse the typed Clang
  frontend and the existing validated semantics where possible. Treat
  coverage gaps on self-contained algorithms as work to resolve, not
  grounds to define a narrower dialect after seeing a failure. Preserve the
  spec's boundaries for undefined behavior, I/O, and arbitrary external
  libraries; report any other remaining restriction.
- Compare compiled C and Lean execution on observable results, effects,
  and boundary cases under the documented target. Separately test control
  and cost accounting. These checks support trust in translation; they
  do not amount to a theorem of C-to-Lean equivalence.

**Exit:** The unchanged supplied binary search signature and loop
translate under a stated model, and mixed-feature regressions pass without
simplifying their C to satisfy the translator.

**Status: complete.** The supplied binary search translates unchanged with
`input_model: "machine"`. Nine compiled C/Lean comparisons cover return
values and unchanged arrays; separate checks cover input ranges,
termination fuel, early returns, and modeled costs. Mixed regressions
cover overlapping buffers with separate sizes, struct fields, binary64,
callbacks and switch, as well as scalar recursion, unsigned wraparound,
and pointer tables with pointer results. Machine claims use pointwise
budgets; unbounded claims require the marked model. The remaining C
restrictions are recorded in [the conventions](docs/CONVENTIONS.md).
This does not prove binary search's logarithmic complexity or count
towards the post-freeze acceptance suite.

## 3. Emit readable Lean and make generic proofs short

- Add a source-shaped Lean representation: named locals, expressions,
  indexing, branches, loops, and calls, with generated bookkeeping
  factored into shared definitions. The readable program must be the one
  the theorem refers to, directly or through a checked connection to the
  execution IR. Do not emit an unrelated pretty view while checking an
  opaque program. For a search of roughly 10 meaningful C lines, aim for
  roughly 10 readable Lean program lines.
- Build reusable proof rules around the semantics of control flow and
  cost, not syntactic recognition of algorithms. Cover straight-line
  blocks and branches, counted and early-exit loops, general loop
  invariants and rankings, shrinking intervals, calls, recursive
  recurrences, and potential-based arguments where work is amortized.
  Include reusable lower-bound and witness rules. Compose rules across
  those constructs instead of requiring users to unfold the interpreter.
- Discharge routine cost and state bookkeeping in the shared library or
  with kernel-checked automation. Leave algorithm-specific facts visible:
  what changes, why the progress measure decreases, and what reaches the
  worst case. Keep line counts honest: include local lemmas, custom
  tactics and definitions that carry algorithm-specific work. Formatting
  tricks and moving that work into generated helpers do not count.
- Ensure the cost used for a tight bound is the selected modeled cost.
  An over-approximating budget is useful for upper bounds, but a lower
  bound on it is not a lower bound on execution. Preserve model charges
  through lowering or justify a two-sided asymptotic comparison.

**Exit:** Re-run the known search failures as development regressions,
including an audited tight logarithmic bound for binary search. Check the
same reusable rules on different program structures, and show the generated
code and full short proofs. Audit all claims and preserve existing working
examples. These checks do not count toward the blind acceptance suite.

## 4. Freeze, then run the acceptance suite

Finish implementation and freeze the translator, proof library, and CLI
before **selecting** the examples. Record the revision and toolchain. The
algorithm names mentioned during scoping are examples of the range of
difficulty, not a preselected test list. Select and record the complete
suite before running it, so failures cannot quietly disappear from the
denominator.

| Group | Minimum | Proof usability target |
| --- | ---: | --- |
| Basic algorithms | 20 | About 10–15 readable Lean lines. |
| Advanced algorithms | 10 | About 10–15 readable Lean lines. |
| Research algorithms | 5 | Choose the simplest feasible published algorithms from 2024–2026. Longer proofs are allowed; record why. |

Write each implementation as a person would normally write it, using the
agreed input annotations only. Run C → generated Lean → completed tight
proof → real audit, and compare representative C and Lean executions where
the models agree. For each case, retain the source, metadata, generated
code, complete proof, model and size assumptions, verified claim, line
counts, and run results. Demonstrate tightness with a matching lower bound
or a worst-case witness, not just a familiar upper bound. Report all
failures, including translation rejection, incorrect execution, a weaker
claim, unreadable output, or basic/advanced proofs missing the usability
target. Do not patch either the implementation or the test source during
the run. If fixes are needed, keep the failed cases as regressions, freeze
again, and use a newly selected blind suite for a new acceptance claim.

## Checkpoints and effort

Use a bounded milestone with an agreed time or spend limit at each
checkpoint. Start with the claim interface and a small prototype of the
readable Lean representation and shared proof rules. Inspect the audited
proofs and generated code before committing to broad frontend changes.
The claim interface is likely days; ordinary C signature support and an
initial proof-quality milestone are likely weeks. Neither estimate covers
the full mixed-feature scope or the 35-algorithm audit. Re-estimate those
after the prototype establishes the cost of a fresh case. At every
checkpoint, report what was verified, what failed, and what remains. Do not
declare the goal complete on the strength of development demos.
