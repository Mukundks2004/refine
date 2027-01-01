# Refine implementation plan

## 1. Target and current position

The user writes a basic, well-behaved C17 algorithm and supplies its claimed
complexity and input-size information. The tool translates it into Refine's
DSL and provides one complexity theorem to fill in. The model, execution
semantics, supporting definitions, and general proof rules are supplied by
the project.

The important deliverable is not just a successful translation: elementary
complexity proofs must be practical for a person or AI. Bubble sort is the
mandatory usability benchmark.

The agreed requirements are in `SPEC-COMPLEXITY.md`; the discussion and
feasibility results are in `FEASIBILITY-QUESTIONS.md`.

### Already demonstrated

`Refine\Experiments\Feasibility.lean` contains an executable candidate DSL,
shared cost-bound rules, and manually encoded bubble sort and prefix sum.
Their execution-complexity proofs check without `sorryAx`. The theorem
declarations are 9 and 6 lines, including 7 and 4 lines of proof.
The regression suite matched 254 compiled-C/DSL execution pairs.

This demonstrates a proof-friendly bounded-loop representation. It is not
an automatic source translator and does not demonstrate the complete C
feature set.

### Implementation status

**Step 1 is complete.** Legacy source, translator binaries, unfinished
proof infrastructure, generated examples, and obsolete documentation have
been removed from the working tree. Git history, toolchain/dependency
setup, and the successful experiment are preserved.

`docs\CONVENTIONS.md` freezes the concrete target, abstract-model boundary,
initial metadata format, and intended generated-file contract. Three C
acceptance configurations cover bubble sort, prefix sum, and increment-all.

Validation passed: `lake build Refine` and the complete
`tools\feasibility` unittest suite, including both existing Lean proofs,
254 C/DSL comparisons, target ABI assertions, and 381 C acceptance runs.
At that stage the third fixture was not yet a DSL program.

**Step 2's typed-source frontend is implemented.** The new package-free
`tools\source\Refine.SourceTranslator` executable validates metadata and
uses Zig 0.17.1's embedded Clang to emit an inspectable JSON AST report.
All three acceptance entries parse with resolved declarations, typedef
chains, lexical scopes, and source spans. Nine integration tests cover
those properties, casts and side effects, deterministic IDs, the target
ABI, and failure diagnostics. The project builds without dependency
rebuilds; formatting is checked with `dotnet format`.

Step 2 alone is not C-to-DSL translation. The initial adapter reports broader
unimplemented constructs rather than skipping them; the current boundaries
are in `docs\CONVENTIONS.md`.

**Step 3 is complete.** `Refine\HighLevel` separates syntax/state, cost
policy, executable semantics, and generic bound proofs. The library root
imports that reusable core, not the original experiment or algorithm
examples. The experiment is preserved unchanged as a regression reference.
Manual library clients reproduce both complexity proofs in 7 and 4 proof
lines, with the original 40*n^2 and 20*n bounds. Six transitive axiom audits
find only standard logical axioms and no admissions. The full feasibility
suite passes, including exact output/cost agreement with the reference.

**Step 4 is complete.** `--emit-lean` lowers the checked typed AST into
deterministic programs, using declaration identities and conservative
affine-range checks rather than algorithm-name dispatch. Actual generated
bubble sort, prefix sum, and increment-all have completed, admission-free
complexity proofs in 7/4/4 proof lines, with bounds 200*n^2, 80*n, and 40*n
for n >= 1. Explicit operation events charge source work removed by
normalization, in addition to DSL work.

Generated-program tests compare all 381 acceptance executions with compiled
C and exercise fresh affine-index, negative-intermediate, shadowing, branch,
and empty-loop cases. Unsupported or effectful ranges fail with source
locations. The original frontend and feasibility regressions still pass.

**Step 5 is complete.** `.\refine.ps1 generate INPUT --name NAME` creates a
readable imported program, a never-overwritten user proof, and a versioned
input/program snapshot. `check NAME` builds the proof, checks its exact
claim, rejects transitive admissions/custom axioms and stale inputs, and
reports success only for a completed current theorem. Generated files use
atomic replacement, with the snapshot committed last.

Gate A passes for bubble sort, prefix sum, and increment-all through this
actual command workflow, preserving the small reference proofs. The user's
`Refine\Workspace\BubbleSort\Proof.lean` is now completed and checked,
without importing the reference solution. New proof files start unfinished.
`docs\GETTING-STARTED.md` explains inspection, proving, checking, and safe
regeneration.

**Step 6 is complete for scalar expressions and marked locals.** Marked
indices in arrays/fields and across function parameters/returns are
explicitly assigned to Steps 8 and 9, respectively; moving those
requirements does not remove them.

**Step 7 is complete for the supported control-flow slice.** General
control flow, mutable loops, and their proof rules are implemented; the
original bounded-loop workflow remains available.

**Step 8 is complete for the supported memory slice.** Typed arrays,
structs, pointers, aliases, and marked memory values are implemented, with
the restrictions documented in `docs\CONVENTIONS.md`.

**Step 9 is complete for the supported C17 dialect.** Nonrecursive internal
calls, callbacks, and marked function values work, including callbacks
assigned through aliases. Generated proofs reuse callee bounds on both the
ordinary and formerly guarded dispatch paths.

**Step 10 is complete for the supported C17 dialect.** Direct, mutual, and
indirect recursion use fresh activation frames and have no fixed model-wide
depth limit. A generated recursive complexity proof checks using a
smaller-argument bound by induction.

**Step 11 is complete for the supported C17 dialect.** The translator and
Lean runner support binary64 arithmetic, comparison, conversions, and
storage in scalars, arrays, and structs.

**Step 12 is complete for the supported C17 dialect.** Project-provided
`malloc` and `free` reserve and release fresh blocks at unit cost, with
sizes and lifetimes tracked separately from user data.

**Step 13 is complete.** The proof library supplies cost simplification,
certified static summaries, and reusable loop, call, and memory rules.
Gate C passes for the three elementary C examples. Mathlib's `IsBigO` is
available through an opt-in bridge.

**Step 14 is complete for the documented dialect.** Both fresh programs
pass source-to-proof acceptance, including concrete C comparisons and
Lean-only checks beyond the target's integer and address widths.

### Decision: clean rewrite, not a salvage project

Build the revised system around the successful feasibility experiment,
not around the old Wasm translator and semantics. A clean implementation
boundary is preferable to preserving architecture that caused the
usability problem. The user has delegated this choice to the implementer;
the chosen approach is a fresh core and source translator, not further
auditing or porting the old implementation.

Use new Lean modules/namespaces and a small source-aware C# executable.
For example, `Refine\HighLevel` and
`tools\source\Refine.SourceTranslator` could provide that boundary; exact
names are an implementation detail. `Refine.lean` now imports only the
reusable high-level core. New modules must not reintroduce legacy
dependencies through cached build artifacts or an old aggregate import.

There is **no requirement to retain the old command line, proofs, feature
coverage, modules, or tests**. Do not port old components just because they
exist, or keep two product architectures alive.

Keep only these assets as the starting baseline:

- The current specification, feasibility decisions, and this plan.
- The successful feasibility experiment, its C examples, and its passing
  regression suite, as proof-usability references and acceptance checks.
- Git history and working language toolchains/dependency setup. A source
  rewrite does not require reinstalling Lean, Mathlib, or .NET.

The experiment is evidence for a useful interface, not a requirement to keep
its prototype representation unchanged as general C support is designed.

The cutover was performed at the start of Step 1, before new core/frontend
implementation. The starting worktree was clean and the old implementation
was committed. The removed paths are recorded in the Git diff; the old
sources remain recoverable in history. Active build/test roots no longer
include the retired implementation. The repository, dependency caches, and
toolchain installations have not been deleted.

The LOC estimates below already assume a substantially new implementation;
no salvage savings are required to make them add up.

## 2. Intended architecture

```text
C17 source + refine_index annotations + input/complexity description
    |
    v
Existing C parser/type checker
    |
    v
C# source-aware normalizer and DSL emitter
    |
    +--> generated program definitions and input description
    |
    +--> user proof file: one complexity theorem
                 |
                 v
        imported Refine DSL, model, and reusable proof rules
```

The initial frontend now consumes typed Clang JSON AST output in C#, using
the embedded `-cc1` entry point of pinned Zig 0.17.1. Compiler availability,
successful Windows invocation, typedef preservation, and matching target
properties were verified in Step 2. The ordinary `zig cc` AST-dump driver
was tested but failed to produce its expected object file; the selected
embedded invocation exits successfully and does not ignore compiler errors.

Do not write a C parser from scratch. Owning the target DSL does not require
owning the C grammar or parser.

The proof-friendly source path must retain typedef identity, declarations,
source locations, and structured control flow. It must not depend on
recovering that information from optimized Wasm.

### Two execution/proof layers, with a connection between them

1. A general DSL semantics represents the requested C constructs faithfully
   under the documented abstractions.
2. Recognized loop patterns and reusable summaries provide the small proof
   interface demonstrated in the experiment.

These cannot become unrelated programs. Recognizing a canonical loop must
be justified by explicit checks, or by a proved DSL-level normalization
rule. General loops must not silently become fixed-range loops.

The prototype evaluates range bounds once and uses immutable lexical
indices. A C loop whose body changes its bound or counter cannot be
translated that way without further reasoning.

Complexity is measured in the selected DSL model, not claimed to be an
exact instruction count for the original C compiler's output. Any
normalization affecting charged operations must have a documented accounting
policy; a costly computation must not disappear behind a free abstraction.

## 3. Reading the estimates

All LOC figures below estimate **additional handwritten code**, including
Lean definitions/proofs, C# implementation, and focused Python/C tests.
They exclude generated output, existing code, documentation, and third-party
compiler/library sources. Ranges include ordinary debugging and test code,
but are not spending limits or upper bounds on unforeseen research work.

Difficulty describes reasoning and integration risk, not merely typing.
Small is roughly under 500 LOC; medium roughly 500-1,500; large above that.
Rows spanning these boundaries are labeled accordingly.

No reliable dollar or AI-credit estimate follows from LOC. In particular,
proof debugging can cost more than writing a larger straightforward parser
adapter. Re-estimate after each gate, rather than treating the total as a
fixed-price promise.

## 4. Steps and estimates

| Step | Deliverable | Difficulty | Size | Additional LOC | Dependencies |
| --- | --- | --- | --- | ---: | --- |
| 1 | Retire legacy code; freeze conventions and executable fixtures (complete) | Easy-medium | Small | 0-150 | Existing spec and experiment |
| 2 | Source-aware C frontend adapter and diagnostic handling (complete) | Medium-hard | Small-medium | 400-900 | 1 |
| 3 | Extract the experiment into reusable DSL/proof modules (complete) | Medium | Small-medium | 350-750 | 1 |
| 4 | Translate the bounded-loop C examples automatically (complete) | Hard | Medium | 600-1,400 | 2, 3 |
| 5 | One-command output, input descriptions, and safe proof-file generation (complete) | Medium | Small-medium | 250-600 | 4 |
| 6 | Typed scalar expressions, marked locals and the existing size parameter (complete) | Hard | Medium-large | 900-2,000 | Gate A |
| 7 | Mutable control flow: general loops, switch, break/continue, return (complete for supported slice) | Very hard | Medium-large | 1,100-2,500 | 6 |
| 8 | Arrays, structs, pointers, typed memory, and marked array elements/fields (complete for supported slice) | Very hard | Medium-large | 1,400-3,200 | 6 |
| 9 | Functions, call frames, function pointers, and marked parameters/returns (complete for supported dialect) | Hard | Medium-large | 800-1,800 | 7, 8 |
| 10 | Recursion semantics and compositional cost-proof support (complete for supported dialect) | Very hard | Medium-large | 900-2,400 | 9 |
| 11 | `double` execution semantics and conversions (complete for supported dialect) | Hard-very hard | Medium-large | 600-2,000 | 6, 8 |
| 12 | Project-provided `malloc`, `free`, and allocation rules (complete for supported dialect) | Hard | Small-medium | 450-1,100 | 8, 9 |
| 13 | General proof ergonomics and reusable bound rules (complete) | Hard | Medium-large | 600-1,600 | 7-12 |
| 14 | Integrated regressions, fresh-example evaluation, and documentation (complete) | Medium-hard | Medium-large | 800-1,800 | 13; tests also accompany every earlier step |

### Summary

| Milestone | Steps | Estimated additional LOC | What it establishes |
| --- | --- | ---: | --- |
| A: automatic elementary workflow | 1-5 | 1,600-3,800 | C bubble sort/prefix sum become generated DSL with small completed proofs |
| B: general control and memory | 6-8 | 3,400-7,700 | Broader expressions, mutable loops, arrays, structs, and pointer model |
| C: calls, recursion, floating point, allocation | 9-12 | 2,750-7,300 | Remaining major requested language/runtime constructs |
| D: usability and integration | 13-14 | 1,400-3,400 | Broader proof support and practical acceptance evaluation |
| Original total estimate | 1-14 | **9,150-22,200** | Full proposed scope, subject to the gates below |

The LOC ranges are the original pre-implementation estimates, not measured
remaining work. Moving marked array/field and function-boundary obligations
from Step 6 into Steps 8-9 has not been separately re-estimated; row totals
are therefore not a new allocation of effort. The higher-risk rows may need
architectural rework and exceed these estimates; upper estimates are not
guarantees.

### Marked-index sequencing

The original Step 6 mixed scalar semantics with constructs introduced later.
The revised order retains all requirements:

1. Step 6 finishes scalar fixed-width and marked-expression semantics,
   including the already-supported marked size parameter and marked locals.
2. Step 7 adds general control flow and mutable loop bounds/counters,
   including marked counters where relevant.
3. Step 8 carries marked values through typed array elements and struct
   fields and allows supported marked expressions as array indices.
4. Step 9 carries marked values and their mathematical interpretation
   across function parameters and returns.

Step 6 is complete for its scalar scope; Steps 7 and 8 are complete for their
supported slices. Steps 9 and 10 cover marked values across nonrecursive
and recursive calls, respectively. The cross-stage checks cover memory and
call effects separately from the scalar-only Step 6 tests.

## 5. Detailed work and acceptance checks

### Step 1: retire legacy code and freeze conventions/fixtures (complete)

Remove the old implementation before writing its replacement, preserving
the successful experiment, agreed requirements, history, and installed
dependencies. Reset the library root and public run instructions.

The selected defaults are in `docs\CONVENTIONS.md`: wasm32-freestanding C17
layout, fixed-width ordinary integers, signed conversion policy, strict
binary64 target, and a separately documented marked-index abstraction.

The `examples\c\*.refine.json` fixtures specify entry functions, the marked
size parameter, array/size relationships, and supplied growth functions.
The same document defines the generated/program-proof file split and
ownership rules. Metadata parsing, AST inspection, generated Lean output,
and the proof workflow were delivered in subsequent steps.

Bubble sort and prefix sum retain their existing C reference. Increment-all
is the fresh elementary loop fixture. The focused acceptance test compiles
and executes all three, checks target-layout assertions, and covers empty
inputs, duplicates, reverse order, and unsigned wraparound. It is distinct
from the preserved Lean proof/C-comparison test.

### Step 2: obtain and inspect a typed source tree (complete)

Invoke a real C parser in C17 mode. Preserve declaration IDs, typedef names,
types, scopes, source spans, casts, expression side effects, and diagnostics.
Check that `refine_index` remains identifiable through declarations and
references; type aliases must not disappear during normalization.

**Check:** parse the fixtures, identify entry points and marked variables,
and report unsupported nodes with source locations. No silent skipping.
Confirm compiler availability and Windows invocation before writing a large
adapter. A compiler AST is not itself the final DSL.

**Delivered:** a new net8.0 executable with no third-party packages, strict
version-1 metadata validation, pinned compiler selection (`--zig`,
`REFINE_ZIG`, or PATH), and a typed-source-only JSON report. It preserves
Clang source structure and normalizes declaration/reference IDs, records
lexical scopes, and adds UTF-8 byte spans. Actual typedef chains identify
marked declarations and casts; broader marked-expression propagation is
addressed across Steps 6-9.

**Verified:** all three fixtures, aliased marked types, shadowed locals,
casts, compound assignments, prefix/postfix increments, macro expansion
locations, empty `for` slots, unchanged-input determinism, source-relative
metadata paths and paths with spaces/Unicode. Negative cases cover invalid
C/metadata, wrong entry signatures, missing annotations/compiler, included
declarations, and unsupported statements/declarations. Production AST
invocation is checked against target ABI constraints.

Command:
`python -B -m unittest discover -s tools\source -p "test_*.py" -v`
(after the documented one-time project restore).

### Step 3: package the working proof core (complete)

Separate syntax, evaluator, unit-cost policy, bounds, and examples.
Preserve the working experiment as a regression reference.

Keep cost functions separate from program syntax. Supply general lemmas
that keep unit-cost proofs simple without embedding a separate copy of the
algorithm in the proof. Defer extra cost-model instances until the single
initial model works end to end.

The experiment uses `Nat` indices; the specification uses marked `Int`.
Keep the initial recognized examples explicitly nonnegative. Scalar signed
marked semantics begins in Step 6 and integrates with control flow, memory,
and functions in Steps 7-9. Do not silently interpret negative C arithmetic
as truncated natural-number subtraction.

**Check:** the same two complexity proofs still kernel-check, including
their transitive axiom dependencies. No existing admitted loop lemma may
replace a proof.

**Delivered:** `Syntax.lean`, `CostModel.lean`, `Semantics.lean`, and
`Bounds.lean` under `Refine\HighLevel`, with a small aggregate import.
`Examples.lean` is a separate manual library client and `Tests.lean`
checks it against the unchanged experiment. Neither is imported by the
library root.

`CostModel.charge` takes the input size and a primitive operation. Unit
cost is the only supplied production policy; a test-only size-priced load
checks the separation. General budget soundness is proved for any such
nonnegative policy. Operand-value-dependent pricing is not implemented,
and must not be inferred from this interface.

`run_cost_le_budget` bounds actual interpreter cost for all states;
`complexity_of_budget` turns a proved budget bound into uniform eventual
complexity. Bounds are conclusions, not assumptions disguised as results.
The same small bubble-sort and prefix-sum proofs compile using these
generic rules without importing the experiment.

**Verified:** `lake build Refine Refine.HighLevel.Examples`, six transitive
axiom audits, primitive/branch/empty/nested-loop charge guards, size-aware
pricing, and 254 exact prototype output/cost comparisons. The full
`tools\feasibility` suite passes, including the original completed proofs
and compiled-C checks. These concrete comparisons are engineering
regressions; the complexity theorems quantify over arbitrary input sizes.

### Step 4: first automatic source-to-DSL translation (complete)

Handle the declarations, array access, arithmetic, assignments, conditionals,
and canonical nested loops used by the fixtures. Map declaration identities,
not textual names alone, to local variables and loop binders.

Recognize range-like loops only when the initializer, test, increment,
bound stability, and absence of conflicting writes make that valid.
Be conservative about aliasing and function side effects. Counter mutation,
changing bounds, early exits, and effectful tests must not be silently
normalized as the simple range form.

Generate names and program definitions deterministically without checking
for an algorithm named "bubble sort". Test an independently written loop
example as well as the original fixtures.

**Check:** compiled C and generated DSL agree on test inputs. Fill in the
actual generated complexity proofs without editing the generated program
or adding algorithm-specific axioms. The proofs should stay comparably
small; exact identifier names and numerical coefficients may change.

**Implemented:** `LeanEmitter.cs` checks canonical ranges and supported
effects before lowering. `Affine.cs` normalizes signed affine expressions
and conservatively checks index nonnegativity from enclosing loop facts.
It rejects when its real-inequality check cannot establish the integer
claim; it never assumes the requested complexity. `Cmd.account` and
`eventWork` retain primitive charges, with interpreter/budget soundness
extended by a proved case. The compiler mapping is engineering-tested,
not itself a formally verified compiler.

**Verified:** the actual generated modules and all three small complexity
proofs kernel-check; transitive axiom audits exclude admissions; generated
execution agrees with compiled C for the fixtures and fresh-source cases.
Frontend tests, the unchanged prototype/reference suite, formatting, and
whitespace checks pass. The supported lowering boundaries and conservative
cost policy are documented in `docs\CONVENTIONS.md`.

### Step 5: usable command and proof-file ownership (complete)

Expose the source-aware path through a clean command in the new executable.
Use standard C# process and file APIs; do not migrate the old Wasm command
path. Backward compatibility is not a requirement for the revised product.

Generate an imported program module and a user-owned proof file with one
complexity theorem and all necessary supporting input definitions. Never
overwrite a proof on regeneration. Use stable names, clear failure messages,
and atomic output replacement so failure does not look like a fresh success.

Keep annotations and metadata understandable for an ordinary C programmer.
The theorem claims the bound; it must not assume the same bound as a premise.

**Gate A:** complete the automatic bubble-sort and prefix-sum workflows,
plus a fresh small example. If their proofs become difficult, stop language
expansion and repair or reconsider the design first.

**Implemented:** the `generate`/`check` commands and thin PowerShell
launcher; multiline Lean command layout; initial-state/input execution
helpers; atomic generated writes and exclusive new-proof publication;
snapshot freshness checks; exact theorem-type and transitive axiom checks.
Regeneration preserves proof bytes and timestamps and does not claim that
a preserved proof remains valid. Inspection/stdout modes remain available.

**Verified:** the generated bubble-sort, prefix-sum, and increment-all
programs pass the full workflow with their completed 7/4/4-line proofs.
Focused tests reject direct/helper admissions, custom axioms, unrelated
claims, stale source/generated files, invalid names, unowned files, and
output-directory conflicts. Failed translation preserves old outputs.
Launcher stdout remains machine-readable. Existing frontend/translation
regressions, formatting, and whitespace checks pass. This satisfies Gate A,
not the later language-feature acceptance requirements.

### Step 6: typed scalar expressions and marked locals (complete)

Cover selected fixed-width integer types, literals, arithmetic, comparisons,
bit operations, casts, boolean tests, short-circuiting, and side-effecting
expressions over supported scalar locals and the existing input interface.
Preserve C's evaluation and sequencing requirements; document a valid
choice where C leaves evaluation order open. Unsupported constructs must
still be rejected, not silently approximated.

Complete `refine_index` propagation through scalar expressions and marked
locals, including the existing marked size parameter. Specify and implement
mixed marked/fixed-width conversions, including conversion back to ordinary
integers. Cases where C conversions make branch behavior differ must be
explicit. The broader propagation requirements remain in Steps 8-9 below.

**Completion check:** exercise each supported scalar width, signedness,
operation and conversion at boundaries; test defined scalar side effects
and short-circuiting, including that skipped effects do not occur. Compare
C and DSL where the marked and concrete interpretations agree; separately
test intentionally different marked behavior. Preserve the existing
completed elementary complexity proofs and demonstrate a small proof for
a generated program using the new scalar semantics. Operation support must
have execution semantics and cost accounting, not only parse successfully.

The scalar path implements the target's `_Bool` and 8-, 16-, 32-, and
64-bit signed and unsigned local types, integer conversions, scalar
operators, and local assignment/increment/decrement expressions. It
preserves short-circuit and conditional evaluation, sequences comma
expressions, and chooses left-to-right evaluation where C leaves operand
order unspecified. Marked locals use mathematical integers; conversions
to ordinary types use the target's fixed-width rules. Scalar execution
has a conservative cost budget and participates in the generic soundness
theorem. `docs\CONVENTIONS.md` lists current boundaries.

**Verified:** boundary, conversion, sequencing, and short-circuit tests
compare generated execution with C where the interpretations agree.
Separate abstract tests cover negative and beyond-64-bit marked values and
intentional differences from C unsigned promotion. A generated scalar
program has a completed, admission-free complexity proof through the
`generate`/`check` workflow. The original generated programs are unchanged,
and the user's BubbleSort proof still passes `check`. Marked arrays/fields
and marked parameters/returns are covered separately in Steps 8 and 9.

### Step 7: general control flow (complete)

Add ordinary mutable `while`, `for`, and `do while`, `switch` fall-through,
`break`, `continue`, and `return`. Model the associated control outcomes
explicitly. Support mutable marked counters and bounds under the marked
integer rules; their values and effects must not be collapsed to immutable
natural ranges. Step 9 supplies function frames and value-carrying returns.

General loops cannot all use the experiment's structurally recursive range
interpreter. Use an inductive execution semantics and/or a fuelled runner,
with proved connections and reusable invariant/iteration-bound rules.
Interpreter fuel must not become the asymptotic cost or an input-size cap.

Termination may remain an explicit input assumption. That does not justify
assuming the desired cost bound. Keep the simple range-proof interface as
a proved specialization rather than forcing every proof through low-level
interpreter steps.

**Gate B1:** translating a loop with a mutable bound, including a marked
bound or counter, must preserve its behavior, while ordinary bounded
examples retain short proofs. If the general semantics destroys elementary
proof usability, stop and repair it.

**Completed:** A separate fuelled `Flow` evaluator and source-lowering path
cover mutable loop bounds/counters and structured control transfers, including
switch fall-through and labels nested inside conditionals or loops.
Decreasing-rank rules cover normal, control-transfer, and unconditional
loops. Fuel stability, result uniqueness, and the bounded-DSL embedding
are proved. A generated mutable loop has an admission-free complexity proof,
and concrete mutable-loop and nested-label executions agree with C. The
original bounded examples retain their short proofs. General-flow bounds
concern successful executions and do not prove termination. Gate B1 passes
for this supported slice. Mutable array indices and marked memory were
delivered in Step 8; Step 9 adds nonrecursive function frames and
value-carrying returns.

### Step 8: memory, arrays, structs, and pointers (complete for supported slice)

Use unbounded abstract allocation identities/offsets or addresses, with
typed values able to store fixed-width data, marked integers, and pointers.
Specify pointer arithmetic, field/array offsets, aliasing, local lifetimes,
and aggregate assignment. Copying an aggregate incurs per-cell work.

This is more than changing the address type from `BitVec` to `Nat`.
Unbounded marked values and pointers cannot simply be represented as
ordinary bounded C byte strings in every context. Document the abstraction
and test ordinary C correspondence where applicable.

Validate a struct containing an index and pointer, arrays of structs,
mutation through aliases, and address-taking. Byte-level reinterpretation
of marked values is a separate unresolved boundary; do not silently claim
all pointer casts work. If satisfying an expected basic use requires a
restriction, identify it before expanding the implementation further.

Implement and test `refine_index` array elements and struct fields,
including propagation through reads, writes, assignments, and supported
array indices, including mutable marked locals. Preserve mathematical
integer values rather than encoding them as fixed-width C bytes in the
abstract model. Test negative and beyond-64-bit marked values abstractly,
and compare concrete C where the interpretations agree. Cover expression
side effects involving supported memory operations, with C sequencing
preserved. Coordinate marked mutable-loop tests with Step 7.

**Gate B2:** C/DSL memory effects agree for the accepted cases, including
marked-value aliases where the concrete interpretation agrees; abstract
negative and large values survive memory operations. A completed generated
complexity proof exercises marked memory, and the typed heap does not
make the bubble-sort proof impractical.

**Completed for the supported slice:** Typed memory, local arrays and named structs, pointer
aliases, aggregate copies, mutable indices, and marked array/field values
are implemented. Gate B2 passes: generated marked-memory and typed-input
complexity proofs, concrete C comparisons, abstract large-value tests, and
the existing BubbleSort proof all pass.
The heap uses disjoint input and local allocation identities and assumes
well-defined C lifetimes and valid, correctly typed accesses. Cross-type
pointer casts and marked byte reinterpretation are rejected. Variable-length
arrays are limited to the entry function's unshadowed size parameter;
other bounds are rejected rather than losing their effects. See
`docs\CONVENTIONS.md` for the supported slice and its limitations.

### Step 9: functions and function pointers (complete)

Implement parameters, local scopes, stack frames, value/pointer/struct
arguments as supported by the dialect, returns, and indirect calls through
valid internal function references. Preserve effects and charge the body,
not just a unit call instruction.

Preserve `refine_index` marking and mathematical values through function
parameters, arguments, and returns, including explicit mixed-type
conversions and aliases. Test negative and beyond-64-bit abstract values,
and concrete C where interpretations agree. Cover sequencing and side
effects involving calls. Recursive propagation remains part of Step 10.

Provide a reusable interface for a proved callee bound. Callers should not
unfold every callee's interpreter definition.

**Check:** direct and indirect calls propagate marked parameters and
returns; cover callbacks, calls mutating an array, nested calls, and passing
function pointers through structs. Compare results and memory effects with
C where the interpretations agree, preserve declaration identity across
scopes, and complete a generated complexity proof involving a marked call.

**Delivered:** Nonrecursive internal direct and indirect calls, scalar,
pointer and struct parameters and returns, marked values, callbacks, and
call sequencing. Matching uses the structure of the C signature rather
than machine sizes, including nested callbacks, typedefs, and pointed-to
qualifiers. Refine checks marked annotations separately. The regression
tests compare C and Lean execution, including callbacks written through an
alias, and exercise rejection of incompatible marked annotations.

Step 9 used guarded dispatch for possible indirect cycles. Step 10 replaces
that path with recursive frames and leaves acyclic lowering unchanged.
Generated caller proofs reuse callee bounds. Arbitrary external calls remain
unsupported; Step 12 adds two project runtime primitives. See
`docs\CONVENTIONS.md`.

### Step 10: recursion (complete)

Extend the execution semantics and runner to recursive and mutually
recursive calls without introducing a finite model-wide depth limit.
Supply induction/recurrence-style cost rules parameterized by input size.

Do not promise an automatic Master Theorem solution for arbitrary recursion.
It only applies to appropriate recurrences, and proving a recurrence
describes the program is separate work.

**Recommended risk check:** complete one small recursive complexity example
through the supplied interface, not just a recursive execution test.
This checks the proof design; it does not add a promise of easy automatic
proofs for every recursive algorithm.

**Delivered:** The generated finite function table describes bodies, not
a finite stack. Each invocation gets fresh storage, with pointers to live
caller objects still valid. The runner supports direct, mutual, and indirect
recursion, including calls back to the entry function. Cost rules account
for call overhead, parameter/result copies, and body work. Induction on a
problem rank supports reusable callee bounds across the table.

**Verified:** C/Lean comparisons exercise mutual recursion with live
caller-local pointers, repeated recursive calls, and recursive callbacks.
The indirect-dispatch batch checks sixteen additional forms. A separate
Lean execution checks recursive marked values beyond 64 bits. The generated
countdown checks a linear bound through `refine check`, not a termination
claim. The existing mutable-loop proof still passes through the same CLI
without changes.

### Step 11: `double` (complete)

Model binary64 operations and comparisons, conversions, and relevant
NaN/infinity/signed-zero behavior. Do not replace C `double` silently with
mathematical real numbers.

Assess existing Lean floating-point facilities before implementing a new
representation. Document any native runtime trusted for concrete execution.
Data-independent cost bounds can often be proved without unfolding the
arithmetic's numerical internals, but its observable branch behavior must
still be modeled and tested.

**Check:** arithmetic and comparison edge cases, integer conversions, and
an array/struct example using `double`. If available facilities are
insufficient, re-estimate before attempting a large floating-point library.
The estimate assumes substantial reuse, not a newly verified IEEE library.

**Delivered:** Reuses Lean's logical `Float.Model` for binary64, rather
than real numbers or host floating-point arithmetic. Typed memory and calls
preserve binary64 values. Integer conversions, rounding behavior, and
operation costs are explicit. See `docs\CONVENTIONS.md` for the target
and trust boundary.

**Verified:** Compiled C and generated Lean agree on NaN, infinities,
signed zero, subnormals, round-to-nearest ties-to-even, separate
multiply/add rounding, and integer conversion edge cases. The array/struct
fixture checks results bit-for-bit and exercises aliases, updates, and calls.
`refine check` also verifies a constant bound for a generated binary64
multiply/add update without evaluating the floating-point result.

### Step 12: allocation (complete)

**Delivered:** Include `refine_alloc.h` for direct `malloc` and `free`.
Reservation returns a fresh, nonnull pointer to uninitialized storage
and records its byte size separately from user cells. `free` releases a
live block through its base pointer; `free(0)` is a no-op. Each operation
charges one primitive event in addition to argument work. This does not
bound a native allocator's runtime.

Valid requests are assumed to succeed, and a successful run is assumed to
release every block it allocated before returning. Refine does not check
for leaks, invalid frees, use after free, or out-of-bounds and uninitialized
accesses. See `docs\CONVENTIONS.md` for the size, lifetime, and conversion
rules. `calloc` and `realloc` remain out of scope; zeroing and copying
would incur per-cell work.

**Verified:** Compiled C and generated Lean agree on a dynamically allocated
array and a recursively built linked list, including initialization and
mutation. The Lean fixtures check allocation counts and that every block
is released, with separate model checks for freshness, uninitialized
storage, zero-size reservations, and sizes beyond the target width.
`refine check` verifies a constant 22-step bound for a generated
`malloc`/`free` program regardless of the requested byte count, including
argument work. It also rejects a stale allocation-header snapshot.

### Step 13: make the broader proofs usable (complete)

**Delivered:** `simp [refine_cost]` normalizes modeled costs, and a proved
static summary handles atomic commands, sequences, branches, and inline
calls without unfolding the evaluator. `Flow.BoundFrom` rules compose
preconditions, bound pre-tested atomic loops from a decreasing rank, and
reuse table-callee bounds. Memory preservation lemmas cover writes,
reservation, and release. Algorithm-specific invariants and growth
inequalities remain in the user proof.

The optional `Refine.HighLevel.BigO` import proves equivalence with
Mathlib's `IsBigO` via a uniform eventual cost summary, for both `Cmd`
and `Flow`. The core and ordinary generated proofs do not import Mathlib.
See `docs\GETTING-STARTED.md` for usage.

**Gate C passed:** Freshly generated bubble sort, prefix sum, and
increment-all all passed `refine check`, including transitive axiom
audits. Checks also passed for the shorter mutable countdown, binary64,
and allocation proofs, and the core's 254 reference comparisons.

### Step 14: integration and first-version acceptance (complete)

Keep separate tests for source parsing/lowering, DSL execution, cost
accounting, generated Lean checks, and completed complexity proofs.

Differential tests compare C and DSL observable behavior on representative
valid inputs. Tests for costs check the DSL's specified primitive charges;
they do not compare modeled work to wall-clock time.

Verify the complete marked-index requirement across scalar expressions,
mutable control flow, array elements and indices, struct fields, and
function arguments and returns. Include a cross-stage generated-program
execution and completed complexity proof, plus concrete C/DSL comparisons
where the interpretations agree and abstract negative/large-value cases
where concrete C cannot represent the values.

Ask for fresh basic C examples or use previously unshipped ones to check
that the frontend is general rather than tailored to the demonstrations.
Record any annotations or proof help required. Document the supported
dialect and genuine limitations.

**Final acceptance:** the user can write a basic C algorithm, run the
translator, and complete its complexity proof themselves or with AI.
Bubble sort's generated complexity proof must actually be completed;
runtime comparisons cover all promised major C features. Occasional
prototype bugs are acceptable, unsupported behavior must not be hidden,
and no formal C-to-DSL equivalence proof is required.

**Fresh examples:** The running maximum uses an unsigned array and a
marked length and loop counter; its proof uses the shared range budget
to establish a linear bound. The endpoint spread uses a marked input
array, local array elements and subscripts, a struct field, and marked
helper arguments and result. A branch mutates the marked slot selector,
and the proof uses the shared static budget to establish a constant bound.
Both tests generate the program unchanged and use only ordinary metadata
and the `refine_index` typedef. The
[proof guide](docs/GETTING-STARTED.md#reproduce-the-fresh-acceptance-examples)
gives the commands to reproduce their checks.

**Verified:** Both new examples passed `refine check` and matched compiled
C on all ten corresponding inputs. Three additional Lean-only spread
cases checked values outside signed 64 bits and a sparse input of length
`2^80 + 2`; the write at the true high index left the low-address sentinel
unchanged. The existing user-owned BubbleSort proof passed unchanged.

The acceptance regression covers generated-artifact identity, separate
modeled cost checks, 381 elementary C/Lean executions, and concrete
comparisons for general control flow, typed memory and aliases, internal
calls, callbacks, recursion, binary64, and project allocation. The CLI
also rejected admissions (including through helpers), custom axioms,
a wrong theorem type, and stale inputs or generated files. This accepts
the documented dialect, not general C17; the formal proofs concern the
modeled execution cost, not termination or C-to-Lean equivalence.

## 6. Work limits and stop conditions

This plan does not authorize implementation by itself. When implementation
is requested, proceed milestone by milestone, report the gate result, and
do not use a failing milestone as a reason to expand scope.

Stop and report before the next expansion if:

- The frontend cannot preserve annotations or the chosen loop structure.
- The generated elementary proofs require hand-editing the program or
  inventing major new proof infrastructure per algorithm.
- Pointer/index abstractions require a change to the user's expected
  ordinary C behavior.
- A mandatory feature requires substantial unestimated foundational work.
- A completed proof depends on the very cost bound it claims, a hidden
  admitted cost theorem, or vacuous input conditions.

Do not silently remove requested constructs to make a gate pass. Do not
spend effort maintaining or salvaging the old Wasm path. Legacy sources
and build/test entry points were retired in Step 1; keep the successful
feasibility baseline available for comparison.

The project is feasible enough to justify Milestone A on the present
evidence. The experiment does not justify promising equal proof simplicity
for recursion, arbitrary data-dependent loops, and all other basic C
programs. Those are the highest-risk areas in this plan.
