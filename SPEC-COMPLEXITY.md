# Refine: Complexity Analysis Goal and Feasibility

This document records the desired project, not a claim that the current
repository implements it. It supersedes neither the original scaffold request
in `src\spec.md` nor any existing implementation contract.

## 1. Goal

Take any self-contained C algorithm, including programs using structs,
arrays, pointers, variables, conditionals, `for`, `while`, and `do while`
loops, functions, recursion, and `double`, and represent it in Lean using a
pre-existing RAM model. The user selects the model; the proof of concept
needs only one fixed-width model. The tool does not need to create a new
RAM model for each algorithm.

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
`calloc` and `realloc` are optional additions if straightforward, not
requirements for the first implementation. Support for `free` remains open.

This is a feature list, not yet a complete C dialect specification or a
demonstrated support guarantee. Expression rules, supported pointer
operations and casts, and valid function-pointer targets still need precise
definitions. The failure behavior, size arithmetic, and modeled work of
allocation must be specified. `malloc` must not silently provide zeroed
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
  simple for a user to produce and understand.
- A research algorithm of roughly 50 lines should be challenging but
  feasible to analyze with AI assistance.
- Users should not have to understand generated low-level Lean code merely
  to perform routine analyses.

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
The model must also specify pointer representation and any allocation,
initialization, and deallocation operations and costs before claiming
support for dynamically allocated structures. These decisions remain open.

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
costing rules, including the treatment of unbounded addresses and indices,
remain to be specified.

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
The RAM's primitive costs and the treatment of allocation and initialization
still need to be specified. This decision does not remove support for C
structs, pointers, functions, or recursion.

## 3. Desired workflow

1. Implement the paper's algorithm in C using supported operations, identify
   its entry point, and select a pre-existing model.
2. Identify the size of the input and mark unbounded lengths and indices as
   required by the eventually selected input convention.
3. Translate the program into a Lean representation using that model.
4. Take the complexity bound supplied by the user and generate a single
   user-facing statement of it. Clearly identify it as assumed and identify
   any termination and input assumptions.
5. The user or AI completes the complexity proof using the supplied reusable
   facts. The user may instead leave the theorem as a clearly marked
   assumption; an assumed theorem is not a verified result. For simple
   algorithms, completing the proof should be simple.
6. Clearly report what is assumed, what is proved, and how the representation
   relates to the C program.

The model and reusable proof support should be provided beforehand, not
recreated for each algorithm. User-written data structures are part of the
C implementation being analyzed. The
theorem may refer to a generated representation of the algorithm; that
representation is not a new RAM model. Supporting definitions needed by
the theorem should be supplied so the user does not have to discover and
invent missing declarations. This is a proposed deliverable, not yet an
implemented or demonstrated workflow.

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
require the current Wasm route.

## 5. Asymptotic meaning

Ordinary Big-O refers to arbitrarily large input sizes. Fixed-width **data
words** do not prevent an unbounded analysis: the model can have unbounded
addresses and separately represented unbounded lengths and indices.

The current C/Wasm target instead has finite addresses and finite-width
lengths. The abstract model must say how its unbounded quantities relate to
the C program, including where the C execution would overflow or run out of
address space. The marked unbounded-integer interpretation can differ from
fixed-width C arithmetic and conversions. Any correspondence applies only
under its stated conditions; making the model's memory unbounded alone does
not make a fixed-width C length unbounded.

## 6. Current repository, as observed

- The C-to-Wasm-to-Lean path handles many integer operations and control-flow
  constructs, and can execute translated examples on selected inputs.
- Wasm floating-point instructions, including those needed for `double`,
  are currently unsupported. Other parts of C and Wasm are also outside the
  implemented subset.
- The current cost model charges generated Refine operations, not one charge
  per Wasm instruction. One Wasm instruction can produce several modeled
  operations.
- The bubble-sort example has concrete execution checks and a proved
  Big-O fact about a proposed bound, but the general termination and program
  cost-bound theorems remain `sorry`.
- The existing interpreter soundness theorem is proved, but interpreter
  completeness and general translation correctness are not. Some proof
  rules, including a loop-cost rule, are unfinished.
- Generated programs currently use fixed-width words and Wasm addresses;
  they do not provide the unbounded addresses and marked indices described
  in Section 5.

This is a prototype with useful components, not yet the easy complexity
verifier described in Sections 1 and 3.

## 7. Feasibility of the full goal

The user supplies the complexity bound and permits it and termination to
remain unproved. Inferring or automatically proving a bound is not required,
so limitations on automatic complexity inference do not rule out the
revised goal.

A strong guarantee is still not established: the C-to-model relationship,
marked-index abstraction, complete supported C scope, floating-point
semantics, model operations, and expected output have not been settled or
demonstrated. The current translator does not retain ordinary C typedef
information in Wasm and does not support Wasm floating-point instructions.
Reading C source directly is a possible alternative, not a settled design.

No evidence currently establishes that the complete desired implementation
can be delivered or that every self-contained C program can be supported.
Accepting an assumed complexity claim also does not verify that claim.

## 8. Discussion and acceptance

The ordered questions and evidence needed before making a defensible
feasibility commitment are recorded in `FEASIBILITY-QUESTIONS.md`. The user
has not accepted an automatic-bound-only subset or a restriction to simple
loop forms. Decisions and acceptance criteria will be added to this spec as
they are discussed.

At minimum, the intended goal includes a simple bubble-sort workflow and a
representative example using structs and `double`, as well as a research-style
example using a data structure implemented in supported C. What those workflows
must produce, how usability will be measured, which operations and C
constructs are covered, and how much translation assurance is required are
still open.

The user wants ordinary loop forms, functions, and recursion supported, not
just a bounded-loop subset. The earlier bounded-loop proposal does not
cover the requested scope. The required ease of optional proofs for this
broader scope remains to be determined.
