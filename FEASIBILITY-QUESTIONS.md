# Refine: Decisions and Evidence Needed for a Feasibility Commitment

This is an ordered discussion list. We can settle one item at a time and
record the agreed requirements in `SPEC-COMPLEXITY.md`. An answer to a
question is not, by itself, proof that the implementation is feasible or
that it already exists.

## Already agreed

- The goal concerns theoretical complexity, not proving functional
  correctness or computing exact costs for individual runs.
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

Select the C version and target behavior, and define "no imports": for
example, whether headers, compiler builtins, linked helper code, and
allocation are allowed. Specify treatment of undefined behavior,
implementation-defined behavior, resource exhaustion, and external
environment dependencies.

The user corrected the required allocation operation to `malloc`, an explicit
exception to the no-library-imports rule. Its declaration and integration
should be project-provided; allocation failure, uninitialized contents, size
arithmetic, and allocator costs remain to be defined. `calloc` and `realloc`
are optional if straightforward, not first-implementation requirements.
Support for `free` remains open. The existing translator statically links
allocator code; the proposed source-level workflow does not yet have an
allocator design.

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

Fix the data-word width and operation rules, including fixed-width overflow,
memory access, branching, arithmetic, `double`, and unbounded index/address
operations. State whether unbounded address arithmetic is charged as
unit-cost. Define input size and whether the assumed complexity is
worst-case, best-case, or another notion.

Specify how unbounded pointers can be stored, including in struct fields,
and which allocation and zero-initialization operations exist and how they
are charged. For example, zeroing each of `n` cells costs O(n), whereas a
unit-cost zeroed-allocation primitive is a different modeling choice.

### 6. How closely must the model match C?

Specify the required relationship between the abstract program and the
original C program, including where fixed-width C lengths or indices would
overflow and where addresses would not fit. Decide which correspondence
conditions can be user assumptions. Distinguish the fidelity of translation
from proving that the algorithm produces the intended output.

### 7. How do source annotations reach Lean?

Choose an approach after evaluating the alternatives: for example,
translate a C syntax tree directly, or preserve sufficient annotations
alongside compiled code. An ordinary C typedef is generally lost in Wasm;
the existing Wasm-only translator cannot simply infer it in every case.
Compiler optimizations and changes to program structure must be accounted
for rather than assumed harmless.

### 8. How are assumptions presented and checked?

Decide whether generated output uses explicit Lean hypotheses, `sorry`,
or both, and what a successful check means. At minimum, the output must
identify unproved termination and complexity claims; Lean accepting a
`sorry` is not a proof of the claim. Decide which translation and modeling
assumptions must also be visible.

### 9. What makes the workflow simple enough?

Agree on measurable acceptance criteria: what the user must write, which
commands are run, how much generated Lean they must inspect or edit, and
what assistance can be assumed. Select the bubble-sort example and
representative research algorithms, including at least one with structs and
`double`. A line count alone does not ensure similar difficulty.

### 10. What evidence is sufficient for the promised guarantee?

Agree which properties need formal proofs, which toolchain components may
be trusted, and which behaviors can be supported by tests. Define the
required coverage and resource constraints. Tests on examples can establish
that those examples work; they cannot establish correctness for all C
programs. A proof is also conditional on its formal specification and
trusted tools.

### 11. Which research operations must be supported?

**Resolved: special operation catalog dropped.** High-level data structures
are written in supported C and analyzed as ordinary code. There is no
requirement to override list append or another high-level operation with a
fixed cost, or to reproduce a paper's complexity regardless of its C
implementation.

Reusable facts about implementations remain useful but do not require
special translation exemptions. Allocation, pointer representation, and
primitive RAM costs remain open under Questions 3 and 5.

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

If ease of completing proofs remains an acceptance criterion, a completed
Lean-checked bubble-sort complexity proof without hidden algorithm-specific
admissions would provide useful evidence. The revised deliverable itself
does not require that the user-supplied complexity bound be proved.
