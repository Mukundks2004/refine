# Refine: Decisions and Evidence Needed for a Feasibility Commitment

This is an ordered discussion list. We can settle one item at a time and
record the agreed requirements in `SPEC-COMPLEXITY.md`. An answer to a
question is not, by itself, proof that the implementation is feasible or
that it already exists.

**Discussion status:** the user-facing questions are settled sufficiently
to proceed to technical design and implementation validation. Remaining
compiler/model details are the implementer's responsibility, except where
a choice materially changes the agreed scope or user workflow. Finishing
this discussion does not mean the acceptance demonstrations already pass.

**Rewrite status:** the legacy implementation was retired at the start of
Step 1. References below to the old translator and generated examples
describe the historical evidence, not available commands. The successful
experiment is preserved; see `IMPLEMENTATION-PLAN.md` for current progress
and `docs\CONVENTIONS.md` for the frozen target/input defaults.

## Already agreed

- The goal concerns theoretical complexity, not proving functional
  correctness or computing exact costs for individual runs.
- C17 is selected. Programs are assumed well behaved on valid inputs,
  without memory errors, out-of-bounds accesses, invalid/null-pointer
  dereferences, leaks, or other undefined behavior. Proving those safety
  assumptions is not required.
- The intended workflow is to implement an algorithm from a research paper
  in supported C and prove the implementation's complexity under the chosen
  RAM model. It need not match the paper's stated complexity.
- Special cost overrides for high-level operations such as list append
  have been dropped. Data-structure operations are analyzed through their
  C implementations; a dedicated operation catalog is not required.
- The user supplies the complexity bound and may assume it and termination,
  including using `sorry`. An assumed bound is not a proved result; automatic
  complexity inference is not required. Completing the complexity proof is
  the intended use case.
- The user selects a pre-existing RAM model; one is enough for the proof of
  concept. A new RAM model is not needed for every input algorithm.
- Data words are fixed-width; the abstract model may have unbounded addresses.
- The user is willing to mark lengths and indices or use a custom C type
  that is bounded in ordinary C but unbounded in the Lean model.
- The user has delegated the choice of index rules to the implementer. The
  initial `refine_index` rule is recorded in `SPEC-COMPLEXITY.md`.
- Bubble sort should be simple; a roughly 50-line research algorithm should
  be feasible with AI assistance.
- If the full goal cannot be strongly supported, the user prefers a strong
  commitment to a less ambitious scope over an uncertain, broader promise.

The original ambition remains any self-contained C algorithm, including
variables, `if`, `for`, `while`, `do while`, structs, functions, recursion,
and `double`. The user has explicitly asked for these basic constructs; a
bounded-loop-only subset excluding recursion does not meet that request.

## Questions to discuss

### 1. What exactly must the tool produce?

**Discussed; proposed deliverable:** Given C, a selected, pre-existing
model, and a user-supplied complexity bound, produce one user-facing Lean
statement of that bound. The tool may assume the bound rather than prove it.
If output as an unproved theorem, it should contain a clearly identified
placeholder that a person or AI can complete. The proof should be simple
for simple algorithms if the user chooses to pursue it. Supporting
definitions should be provided rather than left for the user to discover.

The program may need its own Lean representation, but the system should not
recreate the RAM model for each program. The user suggested loop counting
and recurrence techniques as possible automation, not as guaranteed
methods for every program.

**Still to settle:** the exact theorem interface and assumptions. Question 8
covers how the proof status and assumptions are presented.

### 2. What does the guarantee cover?

Specify whether the commitment is to translate every well-defined
self-contained C program for a named target, or a separately agreed subset.
If any source requires features the tool does not support, decide whether an
explicit rejection is acceptable. Do not silently narrow the original
ambition.

**Discussion so far:** The earlier bounded-loop-only proposal excluded
recursion and does not meet the user's request. The user now supplies the
complexity bound, so automatically finding a bound is not required. The
proposed feature scope includes structs, functions, function pointers,
`if`/`else`, all three ordinary loop forms, `switch`, variable assignment,
and `malloc`. Arrays, ordinary pointers, recursion, `double`, and custom
types are explicitly required. Custom types include typedef aliases and
user-defined structs; other type forms remain to be enumerated. Printing,
pragmas, and arbitrary external library imports are excluded.

This is the working feature list, not a complete language specification.
The exact expression and pointer rules and the translation guarantee still
require agreement or explicit implementer-selected defaults.

### 3. What counts as a valid C input?

**Agreed:** C17, assuming well-behaved programs without memory errors,
out-of-bounds accesses, invalid/null-pointer dereferences, leaks, or other
undefined behavior. These are assumptions, not verification obligations.
They do not require proving the algorithm's intended output.

Target-specific numeric and layout rules can be proposed as implementation
defaults; choices materially affecting the use case must be made explicit.

The user corrected the required allocation operation to `malloc`, an explicit
exception to the no-library-imports rule. Its declaration and integration
should be project-provided. The initial model assumes successful reservation
of fresh uninitialized storage, charged as specified under Question 5;
size arithmetic and precise memory semantics remain to be defined. `calloc` and `realloc`
are optional if straightforward, not first-implementation requirements.
Support for `free` remains open. The retired translator statically linked
allocator code; the proposed source-level workflow does not yet have an
allocator design.

The no-leak assumption does not select a deallocation interface. Allocation
success is an explicit assumption of the chosen abstract model, not a
consequence of the no-null-dereference condition.

### 4. How are lengths, indices, and addresses marked?

**Initial rule chosen:** use the C typedef `refine_index`, interpreted as
an unbounded integer in the model, with source-aware propagation through
arithmetic and comparisons. The full initial rule, unit-cost index
operations, and C correspondence conditions are in `SPEC-COMPLEXITY.md`.

**Remaining implementation details:** validate that annotations survive
through functions, structs, casts, and any selected translation path; define
bit operations, byte-level aliasing, and other not-yet-covered operations.
The user does not need to choose among index representations.

### 5. What does the single RAM model count?

**Costs selected by the implementer under user delegation:** unit-cost
scalar operations (including `double`, conversions, and marked indices),
variable and single-cell memory access, and primitive control transfers.
Calls and returns have unit overhead; argument evaluation, parameter
binding, and bodies incur their own operations. Aggregate copying and
initialization pay per-cell work.

`malloc` uses a unit-cost primitive reserving fresh uninitialized storage,
with successful allocation assumed for valid requests in the abstract model.
This does not model a particular real allocator's running time. Optional
`calloc` or `realloc` must additionally account for zeroing/copying work.

The user wants costs changeable in code later. Keep the DSL program separate
from configurable cost functions; operand-dependent or explicitly
parameterized input-size-dependent charges can define other models. Only
the initial unit-cost model is required for the proof of concept.

The full rules are in `SPEC-COMPLEXITY.md`. Data widths, numerical behavior,
pointer storage and layout, deallocation, the input-size measure, and kind
of complexity claim still need implementation defaults or decisions; the
initial primitive cost policy is no longer an open user question.

### 6. How closely must the model match C?

**Agreed:** no formal translation-equivalence proof is required, but the
translator must faithfully preserve supported C behavior under the documented
abstraction and valid-input conditions. A translated bubble sort that no
longer sorts is broken, not an acceptable consequence of skipping a proof.

Treat the translator as trusted code, validated by comparisons between C
and DSL executions, including results, observable memory updates, feature
interactions, and boundary cases. Separately test DSL cost accounting.
Tests do not establish universal equivalence, but fidelity remains an
implementation requirement. Users need not prove it per algorithm.

**Assurance clarified:** practical prototype confidence is sufficient.
Occasional bugs are acceptable; zero-defect or formally verified compilation
is not required. The user's illustrative "1%" failure rate on random short
programs is not a measured guarantee or defined statistical acceptance
criterion. A short translation looking faithful is useful inspection
evidence, not a proof of behavior on every input.

The deliberate unbounded-index/address and abstract-allocation choices
remain explicit exceptions to literal finite-machine identity, not
permission for unrelated behavioral changes. Details of the correspondence
conditions are implementation work.

### 7. How do source annotations reach Lean?

**Responsibility:** the implementer should recommend and validate the
architecture, not require the user to select compiler internals. The agreed
workflow is C to the project's DSL, with Lean proofs about the generated
program. Owning the DSL and its mapping does not prohibit reusing a C parser.

Evaluate source-aware translation or sufficiently preserved metadata. An
ordinary C typedef is generally lost in Wasm; the retired Wasm-only
translator could not simply infer it in every case. Compiler optimizations and
changes to program structure must be accounted for rather than assumed
harmless. No new pipeline has yet been implemented or demonstrated.

### 8. How are assumptions presented and checked?

**Agreed:** generate one user-facing complexity theorem with a proof
placeholder to fill in. Supply the translated program and supporting
definitions, including the input description and mathematical complexity
statement, rather than asking the user to invent missing declarations.
The RAM model and reusable complexity definitions belong to the library.

The supplied complexity bound is the theorem's claim, not also a hypothesis
that makes the proof trivial. Input conditions and assumed safety or
termination must be explicit. Leaving `sorry` means the claim remains
unproved; accepting the file is not proof of the complexity claim. The
user may introduce helper lemmas inside or alongside the proof if needed;
one generated proof target does not guarantee a one-line proof.

### 9. What makes the workflow simple enough?

**Agreed usability requirement:** the user can provide C and information
reasonably available from the algorithm's paper or implementation, including
the entry function, input-size description or annotations, and claimed
Big-O. The project supplies the translation and supporting proof interface.

An elementary example such as bubble sort must be easy for a human to prove,
reasonably comparable to direct Lean reasoning. An AI asked once to complete
the bubble-sort complexity proof must be able to finish without requiring
the user to repair the framework or invent missing infrastructure. Merely
generating a theorem with `sorry` is not a successful usability demonstration.
No hidden, unproved algorithm-specific bound may stand in for the proof.

This is an acceptance requirement, not a capability already demonstrated.
Research examples should still be selected to exercise the promised
features; success on bubble sort alone does not guarantee easy proofs for
arbitrary short programs.

### 10. What evidence is sufficient for the promised guarantee?

**Agreed:** success is the practical workflow: write a basic C algorithm,
run the tool, then write its complexity proof or ask AI to complete it,
without repairing the framework. This should work for ordinary, invented
examples as well as shipped demonstrations, not only a hard-coded bubble
sort special case.

The user accepts the proposed evidence: a completed bubble-sort complexity
proof meeting Question 9's usability requirement, and runnable comparisons
of C and DSL behavior for the other promised features, including recursion,
function pointers, structs, arrays, `double`, and `malloc`. Those feature
examples do not all need completed complexity proofs for the first version.

Reasonable confidence in the workflow is sufficient; a formal compiler
equivalence proof or zero-bug guarantee is not required. These examples
support practical confidence, not a universal proof that every short
program will be easy to verify.

### 11. Which research operations must be supported?

**Resolved: special operation catalog dropped.** High-level data structures
are written in supported C and analyzed as ordinary code. There is no
requirement to override list append or another high-level operation with a
fixed cost, or to reproduce a paper's complexity regardless of its C
implementation.

Reusable facts about implementations remain useful but do not require
special translation exemptions. Initial allocation and primitive costs are
selected under Question 5; precise pointer and lifetime semantics remain
implementation details.

## Evidence needed after the decisions

Before making a strong commitment, we need at least:

1. A precise, internally consistent specification of the accepted input,
   model, annotations, assumptions, and promised output.
2. A technically credible translation design that preserves or explicitly
   interprets the marked information and defines its relationship to C.
3. An end-to-end bubble-sort demonstration meeting the agreed usability
   criteria, with assumed facts clearly labeled.
4. A demonstration using the agreed struct, `double`, and research
   examples, plus checks for the agreed language features and edge cases.
5. The agreed translation-assurance evidence and an explicit account of
   remaining trusted assumptions and unsupported cases.

These are checkpoints for evaluating feasibility, not a promise that
passing a few examples proves support for arbitrary C. Absolute guarantees
about unbuilt software, tools, hardware, and AI are not available; the
meaning and scope of any strong conditional commitment must be stated.

The bubble-sort benchmark requires a completed Lean-checked complexity
proof without hidden algorithm-specific admissions. Individual users may
leave their own claims unproved, but an unfinished bubble-sort proof does
not meet the project's usability acceptance requirement.

## Bounded feasibility experiment: result

**2026-12-30: PASS for a high-level bounded-loop proof interface.** This is
not a completed C frontend or evidence that every agreed feature is ready.

The self-contained experiment is `Refine\Experiments\Feasibility.lean`.
It defines an executable DSL with unbounded natural-number addresses and
lexical loop indices, 32-bit data words, loads/stores, scalar locals,
branching, and finite-range loops. A shared, proved budget theorem bounds
the interpreter's actual accumulated work for arbitrary initial states.
No special bubble-sort or prefix-sum operation exists in the language.

The manually encoded examples have completed Lean proofs:

- Bubble sort: cost is at most `40 * n^2` for every `n >= 1`.
- Prefix sum: cost is at most `20 * n` for every `n >= 1`.

These are conservative upper bounds. The user-facing theorem declarations,
including their proofs, are 9 and 6 lines respectively (7 and 4 proof lines).
Their transitive axiom reports contain only `propext` and `Quot.sound`,
not `sorryAx`. The experiment imports only `Std`, not the existing
repository's admitted loop lemmas.

`HasComplexity` uses the ordinary natural-number definition of a uniform
Big-O upper bound: there exist a constant and threshold such that every
initial state's execution cost is bounded thereafter. This experiment
does not import Mathlib's `IsBigO`; it also does not merely prove that a
proposed polynomial is quadratic without connecting it to execution.

Validation:

```powershell
python -B tools\feasibility\test_feasibility.py -v
```

This requires Lean and Node on PATH and Zig on PATH or in `REFINE_ZIG`.
The passing run kernel-checked the proofs and matched 254 compiled-C/DSL
execution pairs. Cases cover all arrays of length at most four over
`[0, 1, 2]`, plus six additional boundary/examples, for each algorithm.
The C reference implementations are in `examples\c\feasibility.c`.
The passing combined suite took 13.8 seconds; a preceding standalone Lean
check took 5.9 seconds once standard-library loading was warm. Earlier
Lake/Mathlib startup attempts were stopped after prolonged loading; no
dependency installation or full-project rebuild was performed.

**Interpretation:** manually written structured DSL programs can have small
execution-complexity proofs using reusable infrastructure. That resolves
the immediate risk for this bounded-loop slice, rather than the old
low-level Wasm translation.

**Not established:** automatic C-to-DSL translation, usability of the
retired generated `BubbleSortWorked.lean`, configurable model costs,
allocation, floating point, functions/function pointers, recursion,
arbitrary data-dependent loops, or equally easy proofs for every short
algorithm. Loop bounds in this experiment are pure input/index expressions
evaluated once, and loop indices are lexical and immutable inside the body.
General C loop lowering must justify using that form or provide other
proved rules. C/DSL correspondence is tested, not formally proved.

The next stage, if authorized, should connect this proof-friendly shape to
a narrowly scoped C frontend before expanding language coverage. This
result supports that next stage; it is not a full-project delivery guarantee.
