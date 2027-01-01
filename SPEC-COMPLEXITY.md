# Refine: Complexity Analysis Goal and Feasibility

This document is the authoritative specification for the clean rewrite.
It records the desired project, not a claim that the current repository
implements it. The original scaffold and its implementation have been
retired; they remain recoverable through Git history.

## 1. Goal

Take any self-contained C algorithm, including programs using structs,
arrays, pointers, variables, conditionals, `for`, `while`, and `do while`
loops, functions, recursion, and `double`, and represent it in Lean using a
pre-existing RAM model. The user selects the model; the proof of concept
needs only one fixed-width model. The tool does not need to create a new
RAM model for each algorithm.

The user writes C, the translator produces a DSL program, and proofs are
written in Lean about that program's executions. The DSL provides explicit
operations whose costs are defined by the RAM semantics. Alternative cost
models may be possible later; changing costs does not automatically prove a
new bound, and changing only uniformly comparable positive constant costs
does not change asymptotic complexity.

The project expects to own the target DSL and its translation mapping.
Reusing a C parser or frontend is compatible with that ownership and is an
implementation choice. The user need not choose the internal translation
architecture. The retired implementation used Wasm. The new source-aware
pipeline must preserve marked-index information; its implementation
remains to be established.

The implementation decision is a clean rewrite of the core and source
translator, not an adaptation of the legacy Wasm architecture. Preserve the
successful feasibility experiment as an acceptance reference and retain
working toolchain setup. Legacy source retirement was completed in Step 1;
see `IMPLEMENTATION-PLAN.md`. Concrete target conventions and the initial
input/output contract are specified in `docs\CONVENTIONS.md`.

### Proposed C feature scope

The user's proposed scope includes structs, functions and function pointers,
`if`/`else`, `for`, `while`, `do while`, `switch`, variable declarations and
assignments, and allocation through `malloc`. Arrays, ordinary pointers,
recursion, `double`, and custom types are explicitly required. Custom types
include typedef aliases and user-defined structs; other type forms still
need to be enumerated rather than silently included or excluded.

Printing, pragmas, and arbitrary external library imports are excluded.
`malloc` is an explicit permitted runtime facility despite being a C library
function. The project must provide its declaration and integration without
requiring arbitrary library imports from the user's algorithm.
`free` releases a block through the same project interface. `calloc` and
`realloc` are optional additions if straightforward, not requirements for the
first implementation.

This is a feature list, not yet a complete C dialect specification or a
demonstrated support guarantee. Expression rules, supported pointer
operations and casts, and valid function-pointer targets still need precise
definitions. The allocation cost and success policy are specified below;
`docs\CONVENTIONS.md` records byte-size arithmetic and target layout.
`malloc` must not silently provide zeroed
contents; reading uninitialized storage is outside the valid-input contract
unless its semantics is separately defined. If optional `calloc` or
`realloc` support is added, account for zero-initialization or preservation
and copying of existing contents, respectively.

### Intended use case

The intended use case is to take a theoretical algorithm from a research
paper, implement it in C using operations supported by the project, and
prove its complexity for the selected RAM model. The project should supply
the model and reusable proof support, so the user can focus on the
implementation's complexity proof. High-level data-structure operations
are ordinary C implementations, not special primitives assigned the
complexity claimed by a paper.

### Valid-input assumptions

The source language is C17 with the documented marked-index abstraction.
Programs are assumed to be well behaved on the inputs under consideration:
no out-of-bounds accesses, invalid or null-pointer dereferences, use after
free, reads of uninitialized storage, memory leaks, or other undefined
behavior. These are input assumptions, not additional properties the tool
must prove. They do not assert functional correctness or supply a
complexity proof.

The allocation model interprets no leaks as releasing every block allocated
during a successful execution before returning. It assumes allocation
succeeds for valid requests.
This is an additional model assumption, not a consequence of the user's
no-null-dereference condition. Target-specific numeric and layout rules
must still be documented.

The user supplies the complexity bound; inferring it automatically is not
required. The tool may leave the bound and termination as clearly identified
assumptions while the proof is unfinished. An assumed bound is not a
verified bound. Computing an exact operation count or reporting a numerical
cost for a concrete execution is not required. Functional correctness of
the whole algorithm, such as proving that bubble sort actually sorts, is
also not required.

The desired model has fixed-width data words and may have unbounded abstract
addresses. The user is willing to mark lengths and indices or use a custom C
type that is bounded in ordinary C but interpreted as unbounded in the Lean
model. These unbounded quantities are distinct from the fixed-width data
words. The initial rule is specified below.

The intended usability is:

- A complete bubble-sort complexity analysis should be trivial or at least
  simple for a user to produce and understand, with proof work reasonably
  comparable to a direct Lean formalization rather than made substantially
  harder by the translation.
- For bubble sort, an AI given one request to complete the generated proof
  must be able to finish it without the user repairing the framework or
  supplying missing proof infrastructure. A generated theorem that remains
  practically unprovable does not meet the acceptance requirement.
- A research algorithm of roughly 50 lines should be challenging but
  feasible to analyze with AI assistance.
- Users should not have to understand generated low-level Lean code merely
  to perform routine analyses.

The user can supply information reasonably available from the paper or its
C implementation, including the claimed Big-O bound, entry function, and
input-size description or annotations. The project must provide the
reusable proof interface; merely providing a proof entry point is not
sufficient if using it makes elementary proofs impractical.

These are desired outcomes, not guarantees already demonstrated by the
repository. Source-line count is not by itself a bound on analysis difficulty.
The user prefers a strongly supported commitment to a less ambitious scope
over an uncertain promise to deliver the entire goal. Any narrower scope
must be proposed explicitly and agreed rather than silently substituted.

### Marked index rule

The user permits the implementer to choose this rule:

1. In C, write `typedef long long refine_index;` and use `refine_index` for
   lengths, indices, and related variables. An explicit cast to
   `refine_index` can mark an expression. In an ordinary C build this is
   the target's bounded `long long`; it is not truly unbounded in C.
2. In the Lean model, marked values are mathematical integers (`Int`) and
   do not overflow. Input lengths are required to be nonnegative. Ordinary,
   unmarked C integers remain fixed-width values.
3. If an integral arithmetic or comparison expression has a marked operand,
   interpret its integral operands as mathematical integers. Arithmetic
   results remain marked; comparisons produce the usual C truth values.
   Addition, subtraction, multiplication, increments, and decrements are
   unbounded. Division and remainder follow C's rounding toward zero;
   division by zero is invalid. Conversions back to ordinary fixed-width
   types follow the selected C target's conversion rules.
4. The abstract memory has unbounded addresses. Array accesses use the
   mathematical index and require a valid, nonnegative resulting address.
   Marked integers are represented separately from ordinary fixed-width
   data words. Each supported index arithmetic or comparison operation, and
   each memory access, costs one unit even for arbitrarily large integers.

The tool must recognize the annotation from source or preserved metadata;
an ordinary C typedef is generally erased before Wasm translation.
Precise handling of operations not covered above, including bit operations
and byte-level aliasing of marked values, remains to be specified. This rule
does not silently claim support for those cases.

The abstract and concrete programs agree only under an appropriate
correspondence condition. In particular, concrete `long long` arithmetic,
conversions, and addresses must behave like their abstract counterparts for
the operations used. Signed overflow is undefined in C, and mixed signed
and unsigned conversions can differ from the abstract rules even without
overflow. For input lengths beyond what C can represent, a theorem applies
to the abstract program, not to a literal execution of the original C
program.

Unbounded addresses alone do not define dynamic allocation or linked lists.
The model must also specify pointer representation and allocation,
initialization, and deallocation semantics before claiming support for
dynamically allocated structures. The costs are given below and the
representation and lifetime rules are documented in `docs\CONVENTIONS.md`.

## 2. Meaning of complexity and modeled work

A complexity statement needs a mathematical definition of what work is
counted and how the work of an execution relates to the operations it
performs. A cost model specifies those rules; it does not have to predict
wall-clock time. Exact numerical counts for individual executions need not
be calculated or exposed to the user.

For complexity, the analysis must identify:

1. The input-size measure, for example the number `n` of array elements.
2. The allowed input and initial-state conditions.
3. The cost model, including how operation costs can depend on values or
   input size.
4. Whether the claim is worst-case, best-case, or about a particular input
   or input distribution.
5. Whether the result is an upper bound, a lower bound, or a tight bound.
6. Whether termination and freedom from relevant traps are proved or merely
   assumed.

For example, the user could state that the modeled work of every completed
execution on a valid input of size `n` is O(n^2), while assuming normal
termination. Neither claim has to be proved. An
O(n^2) upper bound, even if proved, does not by itself establish Theta(n^2).

Assumptions must be clear in the output. Lean hypotheses can record them;
the user also permits `sorry` placeholders, which must be identified as
unproved. A successful Lean check of a declaration containing `sorry` does
not verify that declaration. The proposed deliverable and remaining
questions are recorded in `FEASIBILITY-QUESTIONS.md`.

Different computational models can yield different complexity bounds, but
only one model is required for this proof of concept. Its operations and
costing rules are separate from the DSL program.

### First model's basic cost rules

The user has delegated the choice of initial costs to the implementer.
Choose a unit-cost model:

- Each supported scalar arithmetic, comparison, or conversion operation,
  including `double` and marked-index/address operations, costs one unit.
- Each variable read/write, single-cell memory read/write, and primitive
  control transfer costs one unit. Composite expressions pay for their
  evaluated subexpressions as well as their own primitive operations.
- Calls and returns have unit overhead each. Argument evaluation, parameter
  binding, and execution of the function body incur their own operations.
- Loops, recursion, array/struct copying, initialization, and data structures
  incur the operations executed, not a single charge for the whole construct.
  Aggregate transfers are accounted for cell by cell, not as one scalar move.
- Reserving a fresh, disjoint, uninitialized memory block is a unit-cost
  allocation primitive. Valid allocations are assumed to succeed in the
  abstract model, which has no fixed memory-capacity limit. This primitive
  models `malloc`; it does not analyze a particular system allocator.

Allocation does not initialize or copy cells. If optional `calloc` or
`realloc` is implemented, zeroing or copying must incur per-cell work; it
must not be hidden in the allocation primitive. Releasing a block through
`free` is a separate unit-cost primitive; its argument work is counted too.

These are theoretical machine choices, including unit-cost operations on
unbounded indices, not wall-clock guarantees for real hardware. They are
design decisions for the revised model, not claims about the retired
translator's allocator behavior. Exact lowering must consistently account
for every executed primitive under these rules.

These are model defaults, not immutable rules in the DSL syntax.
Cost functions should be configurable in code by operation, with charges
allowed to depend on explicitly available operands or model parameters.
For example, a later model could assign charge `n^2` to each scalar
arithmetic operation, provided `n` is defined and passed as a fixed input-size
parameter for the execution. A charge is a mathematical function, not the
notation `O(n^2)` itself. Supporting input-size-dependent costs requires
making that parameter available explicitly; it is not automatically inferred
from an operation's operands.

Changing the cost model changes the statement to prove; an existing
complexity proof does not automatically transfer. Only the unit-cost model
is required as the initial proof of concept.

### Operations used in research algorithms

The requirement to provide a special catalog of research-paper operations
with overridden costs has been abandoned. Users implement lists, queues,
and other structures in supported C. Their operations are translated and
charged through the same RAM semantics as other code, not recognized by
name and replaced with a fixed-cost exemption.

For example, a list append that traverses the list incurs the work of that
traversal. An implementation maintaining a tail pointer may instead use
constant work, subject to the allocator's modeled cost. A resizing array
incurs its copying work; any amortized bound must account for that work.
The C implementation need not retain the complexity stated in the paper.

Reusable lemmas about actual implementations remain compatible with this
decision, but a dedicated data-structure library is no longer a requirement.
The primitive costs above apply to their implementations, including
allocation and initialization as specified there. This decision does not
remove support for C structs, pointers, functions, or recursion.

## 3. Desired workflow

1. Implement the paper's algorithm in C using supported operations, identify
   its entry point, and select a pre-existing model.
2. Identify the size of the input and mark unbounded lengths and indices as
   required by the input convention in `docs\CONVENTIONS.md`.
3. Translate the program into a Lean representation using that model.
4. Take the complexity bound supplied by the user and generate a single
   user-facing complexity theorem with one proof placeholder to fill in.
   Supply the translated program and supporting definitions, including
   the input description, rather than leaving undefined names for the user.
   Clearly identify the claim as unproved until its proof is completed and
   identify any termination, safety, and input assumptions.
5. The user or AI completes the complexity proof using the supplied reusable
   facts. The user may instead leave the theorem as a clearly marked
   assumption; an assumed theorem is not a verified result. For simple
   algorithms, completing the proof should be simple.
6. Clearly report what is assumed, what is proved, and how the representation
   relates to the C program.

The complexity bound is the generated theorem's claim, not also a hypothesis
that makes the theorem trivial. One user-facing proof target is the agreed
interface, not a guarantee of a short proof or the absence of user-written
helper lemmas. The model and general complexity definitions are library
facilities; program-specific definitions are generated from the source and
the supplied input description or annotations.

The model and reusable proof support should be provided beforehand, not
recreated for each algorithm. User-written data structures are part of the
C implementation being analyzed. The
theorem may refer to a generated representation of the algorithm; that
representation is not a new RAM model. Supporting definitions needed by
the theorem should be supplied so the user does not have to discover and
invent missing declarations. Section 5 records the verified implementation
scope of this workflow.

Running representative inputs and inspecting their modeled costs is optional
and may help with debugging. The system must distinguish any such measurements from general proofs:
counting operations for a particular run does not establish an asymptotic
bound for all inputs. The report must say which model operations are counted.

Templates, examples, and error messages should guide users through required
inputs and assumptions. An unfinished proof, an unsupported feature, an
assumption, or an AI-generated conjecture must not be presented as a verified
result. In particular, a theorem using `sorry` is not a completed proof.

## 4. Correctness and trust boundaries

The project is about complexity rather than proving the algorithm's intended
output or measuring individual execution costs. However, a complexity
theorem about generated Lean code applies to the C program only to the extent
that the translation and compilation are justified.
The result must identify which of these are formally proved and which are
trusted assumptions:

- The semantics of the relevant C implementation, including its target,
  integer widths, memory, pointer behavior, and floating-point rules.
- The behavior of any compiler and intermediate representation, including
  optimizations that may change the operations being counted.
- The connection between the translated program and the input program.
- The modeled cost of each operation and the cost of any compiler-generated
  checks, initialization, runtime support, or allocation.
- The Lean definitions, proof-checking kernel, and any additional axioms.

### Translation fidelity requirement

A formal proof that the translated program is equivalent to its C source
is not required. The translator is a trusted implementation component,
but it must preserve the program's behavior under the documented
abstraction and valid-input conditions. Wrong results, lost side effects,
or incorrect control flow are bugs, not acceptable approximations.
For example, a translated bubble sort must produce the same sorted array
as its C implementation on corresponding supported inputs.

The required assurance is practical prototype confidence, not a guarantee
of zero bugs. The user accepts occasional translation bugs in short programs
provided the implementation is reasonably expected to work. The user's
example of failure in "1%" of random short programs is illustrative, not a
measured reliability claim or a statistical acceptance threshold; no random
program distribution or measurement procedure has been defined. A
recognized mismatch remains a bug, not an intended semantic difference.

The permitted differences are the explicit model choices, such as unbounded
marked indices and addresses and abstract allocation, not arbitrary changes
to the algorithm. Cost accounting must also follow the selected DSL
semantics; agreement of outputs alone does not establish correct complexity
accounting.

Validation should compare concrete C executions with executions of their
translated DSL programs on corresponding inputs, including outputs and
observable memory updates. Tests should cover the supported constructs,
their interactions, and boundary cases where correspondence is intended.
DSL-level checks must separately exercise primitive costs and control-flow
accounting. Such tests provide engineering assurance, not a universal proof
of equivalence. The user need not prove translation fidelity per algorithm.

The input contract must address undefined behavior and describe any relevant
implementation-defined behavior. "No imports" does not by itself settle C
version, target, external functions, compiler-provided builtins, headers,
resource limits, or undefined behavior. These must be specified rather than
silently assumed.

If translation is through WebAssembly, counting the compiled program is not
automatically the same as counting source-level operations or RAM primitives.
The selected compilation settings and the cost-preservation claim must be
explicit. Using a different intermediate representation or a C-level
frontend is allowed if it better serves the goal; the desired goal does not
require the retired Wasm route.

## 5. Asymptotic meaning

Ordinary Big-O refers to arbitrarily large input sizes. Fixed-width **data
words** do not prevent an unbounded analysis: the model can have unbounded
addresses and separately represented unbounded lengths and indices.

The concrete C/Wasm test target has finite addresses and finite-width
lengths. The abstract model must say how its unbounded quantities relate to
the C program, including where the C execution would overflow or run out of
address space. The marked unbounded-integer interpretation can differ from
fixed-width C arithmetic and conversions. Any correspondence applies only
under its stated conditions; making the model's memory unbounded alone does
not make a fixed-width C length unbounded.

The machine-input workflow keeps ordinary C sizes fixed-width and checks
pointwise cost budgets, not asymptotic statements over that finite domain.
A machine budget cannot use a threshold to exclude the entire domain.

## 6. Repository status

- The legacy C/Wasm translator, low-level Lean core, unfinished supporting
  proofs, and obsolete examples/documentation were removed in Step 1.
  Their historical implementation is recoverable through Git.
- Step 3's active Lean library root imports the reusable high-level
  syntax, cost policy, runner, and bound proofs. Algorithm examples and
  the preserved experiment are separate clients, not root dependencies.
  Both complexity proofs and their shared cost rules check without
  admissions; output and exact unit-cost regressions match the experiment.
- Concrete target conventions, the initial metadata format, and the planned
  generated-file contract are frozen in `docs\CONVENTIONS.md`.
- Bubble sort, prefix sum, and increment-all have executable C acceptance
  fixtures and input/complexity metadata. Target ABI checks and 381 C
  acceptance runs pass, separately from the 254 C/DSL comparison pairs.
- Step 2's source-aware frontend validates metadata and produces a typed
  Clang AST report using pinned Zig 0.17.1. Nine integration tests check
  fixtures, source/typedef/declaration preservation, target properties,
  and unsupported-source/failure diagnostics.
- Step 4 connects that frontend to the bounded DSL through `--emit-lean`.
  The three acceptance programs are actual generated artifacts with
  completed O(n^2)/O(n)/O(n) proofs in 7/4/4 proof lines. Transitive axiom
  checks exclude admissions, and compiled-C comparisons exercise generated
  executions plus fresh source examples. Canonical-range checks reject
  changing bounds/counters and effects; explicit primitive events retain
  source work removed by normalization under a conservative cost policy.
- Step 5 exposes the usable `generate`/`check` workflow: readable generated
  modules, never-overwritten user proofs, atomic generated-file replacement,
  versioned input snapshots, and checks for exact theorem type, transitive
  admissions/custom axioms, and stale inputs. All three acceptance proofs
  pass this workflow. The user's separate bubble-sort proof is also
  completed and checked; newly generated proof templates start unfinished.
- Step 6 is complete for its revised scalar scope.
  The scalar path covers the target's fixed-width local integer types,
  conversions, local side effects, and mathematical marked locals.
  Marked arrays/fields and marked parameters/returns are explicitly
  scheduled in Steps 8 and 9, respectively. The marked-index rule above
  remains a full requirement, not a feature-scope reduction.
  See `docs\CONVENTIONS.md` for current boundaries.
- Step 7 is complete for the supported control-flow slice: a separate fuelled
  general-control path supports mutable loops, structured transfers, and
  switch labels nested in conditionals or loops. Fuel stability and
  invariant-based bounds are proved, and a generated mutable-loop proof
  passes. General-flow bounds do not establish termination.
- Step 8 adds typed abstract memory, local arrays and named structs,
  pointers and aliases, mutable indices, and marked elements and fields.
  C/DSL comparisons and generated marked-memory proofs cover the supported
  cases. Byte reinterpretation of marked values and cross-type pointer casts
  are not supported; variable-length array bounds are restricted as
  documented in `docs\CONVENTIONS.md`.
- Step 9 supports nonrecursive internal direct and indirect calls, including
  marked arguments and returns, callbacks, and struct values, for the
  documented dialect. Generated proofs can reuse callee bounds.
- Step 10 supports recursive and mutually recursive internal calls, including
  recursion through function pointers, with fresh activation frames and no
  fixed model-wide depth limit. The recursive countdown workflow proves a
  linear bound by induction on its marked argument. Successful-execution
  bounds still do not establish termination.
- Step 11 models `double` as IEEE-754 binary64, including arithmetic,
  comparisons, default rounding, and integer conversions in the supported
  dialect. Compiled C and Lean reference checks cover edge cases and
  `double` values in arrays and structs.
- Step 12 adds the project `malloc` and `free` interface, with fresh
  uninitialized blocks, explicit byte sizes, and disjoint identities.
  The model assumes valid requests succeed; it does not verify absence
  of leaks or other invalid memory behavior.
- Step 13 supplies certified static cost summaries and reusable rules
  for composing bounds, reasoning about loops and calls, and preserving
  memory facts. An optional import connects the natural-cost bounds
  to Mathlib's `IsBigO`. The three freshly generated elementary proofs
  pass the workflow's transitive axiom audit.
- Step 14 passes first-version acceptance for the documented dialect.
  Fresh running-maximum and endpoint-spread programs pass generation,
  C/Lean comparisons, and the audited proof workflow. Separate Lean-only
  runs verify that marked values and array indices survive beyond the
  concrete C widths. This is practical validation, not a formal proof
  of translation equivalence.
- The verified workflow now extends beyond the original bounded-loop
  milestone, but does not yet cover the full language described in
  Sections 1 and 3.

## 7. Feasibility of the full goal

The user supplies the complexity bound and permits it and termination to
remain unproved. Inferring or automatically proving a bound is not required,
so limitations on automatic complexity inference do not rule out the
revised goal.

However, leaving an arbitrary user's theorem unproved is different from
passing the project's usability benchmark: the bubble-sort acceptance case
requires an actual completed complexity proof. That proof must not depend
on hidden, unproved algorithm-specific cost lemmas or assume the very bound
being claimed.

The user-facing requirements are now settled sufficiently for technical
design and implementation validation. Initial model costs, marked indices,
the feature list, output interface, and practical assurance requirements
are recorded above. Precise lowering, floating-point and memory semantics,
and reusable proof support still need implementation and validation.
The retired translator did not retain ordinary C typedef information in
Wasm and did not support Wasm floating-point instructions. Selecting and
validating the revised source-aware pipeline is the implementer's task.

The revised goal does not require universal compiler verification or zero
bugs. It does require actual evidence that ordinary user algorithms can be
translated and proved without repairing the framework. The bounded-loop experiment below demonstrates a limited instance of that
workflow, not the complete pipeline. Accepting an assumed complexity claim
does not verify that claim.

## 8. Discussion and acceptance

The ordered questions and evidence needed before making a defensible
feasibility commitment are recorded in `FEASIBILITY-QUESTIONS.md`. The user
has not accepted an automatic-bound-only subset or a restriction to simple
loop forms. The requirements discussion is complete enough to proceed;
technical details should not become another round of user questions unless
they materially affect the agreed scope or workflow.

At minimum, acceptance requires a completed Lean-checked bubble-sort
complexity proof satisfying the usability requirements above, not just
templates or example runs. Runnable C-versus-DSL comparisons must exercise
the other promised features, including recursion, function pointers,
structs, arrays, `double`, and `malloc`; all those feature examples need not
have completed complexity proofs for the first version.

The practical success criterion is that a user can write a basic algorithm,
run the tool, and complete its complexity proof themselves or with AI.
Ordinary invented algorithms must be supported by the same general
translation and proof interface, not just hard-coded demonstration cases.
The user considers the completed bubble-sort proof and feature comparisons
sufficient evidence for a first version, alongside reasonable engineering
confidence in this general workflow.

The user wants ordinary loop forms, functions, and recursion supported, not
just a bounded-loop subset. The earlier bounded-loop proposal does not
cover the requested scope. Meeting the elementary bubble-sort benchmark
does not establish that proofs for arbitrary research algorithms will be
easy or that AI will always complete them.

### First feasibility result

On 2026-12-30, `Refine\Experiments\Feasibility.lean` demonstrated completed
execution-complexity proofs for manually encoded bubble sort (O(n^2)) and
prefix sum (O(n)), using the same executable high-level DSL and proved
budget rules. Neither proof depends on `sorryAx`. The regression command
`python -B tools\feasibility\test_feasibility.py -v` passed, checking the
proofs and comparing 254 C/DSL execution pairs.

This is a positive result for bounded, index-controlled loop proofs. It
does not constitute an automatic translator or finish the agreed language
features. The experiment uses natural-number indices and pure loop bounds,
not the complete proposed marked-`Int` C semantics. Its Big-O predicate is
the standard eventual uniform bound stated directly over natural costs,
rather than Mathlib's notation. Full details and limitations are recorded
in `FEASIBILITY-QUESTIONS.md`.
