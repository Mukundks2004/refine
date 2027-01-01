# Rewrite conventions and first acceptance contract

This freezes the implementation defaults from Step 1 and documents the
Step 2 typed-source frontend, Step 3 reusable bounded DSL, Step 4 automatic
bounded-loop lowering, and Step 5's usable file/proof workflow. The full
requested C semantics are not implemented.

Stage 6 is complete for its revised scalar scope. The additional expression
support and its remaining boundaries are described below.
`SPEC-COMPLEXITY.md` remains authoritative for the intended scope.

## Concrete C target

Use the Clang-compatible `wasm32-freestanding` C17 target for concrete
reference executions and source layout. Zig 0.17.1 is the pinned reference
compiler. The source-tree adapter uses the same pinned compiler and target.

The target flags are:

```text
-target wasm32-freestanding -std=c17 -fsigned-char -fno-fast-math -ffp-contract=off
```

For AST extraction, the pinned Zig driver has a distinct invocation:

```text
zig -cc1 -triple wasm32-unknown-unknown-unknown -std=c17 -ffreestanding -ffp-contract=off -fsyntax-only -ast-dump=json SOURCE
```

This calls its embedded Clang, whose defaults on that triple are signed
`char` and no fast math. The frontend integration suite checks target
widths, alignment, byte order, and binary64 properties through this actual
invocation. The ordinary `zig cc ... -ast-dump=json` route was tested but
exited nonzero trying to move an object file that AST dumping does not
produce. The frontend does not accept a failed compiler invocation merely
because it emitted JSON. This direct entry point is tied to Zig 0.17.1;
version mismatches are rejected rather than silently changing the parser.

Wasm is only the portable concrete-test execution format, run with Node.js.
It is **not** an intermediate representation for the new translator.
The translation path consumes typed C source information.

| C type | Size / alignment in bytes | Interpretation |
| --- | --- | --- |
| `_Bool` | 1 / 1 | C truth value. |
| `char`, `signed char`, `unsigned char` | 1 / 1 | 8-bit; plain `char` is signed. |
| `short`, `unsigned short` | 2 / 2 | 16-bit. |
| `int`, `unsigned int` | 4 / 4 | 32-bit. |
| `long`, `unsigned long` | 4 / 4 | 32-bit, not the host machine's `long`. |
| `long long`, `unsigned long long` | 8 / 8 | 64-bit. |
| data pointer | 4 / 4 | Concrete target only, not the abstract address limit. |
| `double` | 8 / 8 | IEEE-754 binary64, not mathematical reals. |

A byte has eight bits; byte order is little-endian. Integers use two's
complement representation. Ordinary integer promotions and usual arithmetic
conversions follow C17 on this target. Unsigned arithmetic reduces modulo
2^width; signed overflow is outside the valid-input contract. An
out-of-range conversion to a signed integer keeps the destination-width low
bits and interprets them as two's complement, matching this target.
Signed right shift is arithmetic. Integer division truncates toward zero;
division by zero and unrepresentable signed division are invalid.
Shift counts outside the operand width and undefined signed left shifts
are invalid, not silently masked.

For ordinary structs, use the compiler's target record layout: align each
field, include padding, and round total size to the struct alignment.
Arrays have `sizeof(element)` stride. Do not pack fields or assume one byte
per field. Packed records, bit-fields, unions, variadic functions, and
cross-type byte reinterpretation have not been added to the accepted
dialect by this document. The frontend must report unimplemented forms
rather than discard them.

`double` uses round-to-nearest, ties-to-even, with separate multiply/add
operations (no implicit contraction or fast-math reassociation). Dynamic
rounding environments and floating-point exception observation are not part
of the target contract. The model preserves subnormals, infinities and
signed zeros. NaN comparisons are unordered (`!=` is true); NaN is true in
conditions. Neither NaN payloads nor signaling distinctions are observable
in the supported dialect.

Execution uses Lean's logical `Float.Model`, not native floating-point
arithmetic on the Lean host. Translation uses Clang's rounded binary64
literal values and parses its round-trip decimal spelling with .NET's
invariant parser before emitting bits. Compiled Wasm provides the separate
concrete reference. Integer-to-`double` conversions round to binary64,
including conversion from unbounded marked integers. `double`-to-integer
conversion truncates toward zero; a nonfinite source or an unrepresentable
truncated result is outside the fixed-width C contract. In the abstract
model a finite value can be truncated to a marked `Int` with no width limit.
Conversion to `_Bool` instead tests nonzero, so both zeros are false.

## Abstract indices and memory are different

`typedef long long refine_index;` marks mathematical `Int` quantities.
The propagation rules in the specification override ordinary fixed-width
integral arithmetic/conversions where a marked operand is involved.
Input lengths are nonnegative. They are not bounded by the concrete
64-bit representation in the eventual theorem.

Abstract pointers/addresses are unbounded, typed model values, not wasm32
integers. Concrete byte layouts describe ordinary C reference execution;
they do not authorize representing an unbounded marked field as eight
abstract bytes or permitting arbitrary byte casts of it. The typed memory
stores fixed-width integers, mathematical marked integers, and pointers in
distinct cells. An address consists of an unbounded allocation identity and
signed byte offset. Array indexing and pointer arithmetic use the wasm32
element stride; struct fields use the wasm32 alignment and padding above.
Aggregate assignment copies a snapshot of its leaf cells and charges a load
and store per cell.

The configured input array begins at `Address.input 0 0`; other externally
supplied objects use distinct `Address.input` identities. Generated local
objects use `Address.local` identities, disjoint from every input identity.
Dynamic blocks use a third, disjoint namespace, `Address.allocated`.
Use these constructors rather than depending on raw allocation numbers.
One local allocation site may be reused on repeated entry to its scope; valid
executions must respect C object lifetimes and must not read uninitialized
storage. The interpreter does not dynamically enforce lifetime, bounds,
alignment, initialization, or pointer provenance. Pointer subtraction and
ordering require the corresponding well-defined C relationship.

For `u32` input, `State.mem` remains the compatibility representation and
allocation zero is bridged to its 32-bit cells. For typed input,
`inputIsWord := false` selects `State.heap`. Supplied heaps must contain
properly typed, canonical values at valid addresses and use the input
allocation namespace for external objects. Invalid or incorrectly typed reads
are not runtime errors and do not establish C correspondence.

Concrete C/DSL comparisons apply where the concrete source execution is
defined and its conversions/addresses agree with the marked abstraction.
They do not prove correspondence for unrepresentable input lengths.

The feasibility prototype currently uses `Nat` indices and truncated
subtraction. Initial canonical-loop lowering may use that representation
only when its executed bounds, indices, and arithmetic agree with the
documented `Int` interpretation. For example, bubble sort's outer test is
false for n = 0 in C; a normalized empty range must remain empty. A negative
intermediate or mutable bound must not silently acquire a different meaning.
Signed marked scalar expressions, array elements, fields, and supported
function arguments and returns retain their mathematical values.

## Entry and input metadata

Each acceptance configuration is a UTF-8 `*.refine.json` file beside its C
source. Paths are relative to the metadata file, not to the invoking shell.
Without `input_model`, the original single-array and marked-size contract
continues to work:

```json
{
  "version": 1,
  "source": "feasibility.c",
  "entry": "feasibility_bubble_sort",
  "size_parameter": "n",
  "arrays": {
    "values": {
      "length_parameter": "n",
      "element_type": "u32",
      "access": "read_write"
    }
  },
  "model": "unit",
  "complexity": {
    "kind": "worst_case_upper",
    "growth": { "kind": "power", "exponent": 2 }
  }
}
```

`input_model: "machine"` uses declared fixed-width C types without
requiring any source annotations. `input_model: "marked"` opts into the
unbounded `refine_index` interpretation and requires that type for the
primary `size_parameter`. With either explicit model:

- List other size parameters in `size_parameters`, and ordinary scalar
  parameters in `scalar_parameters`. Size parameters must be integral
  and nonnegative. In `machine` mode the primary size may also be omitted;
  a scalar-only or parameterless entry does not need invented inputs.
- Use `arrays` for zero or more buffer views. Each has a `length_parameter`
  naming a size and `element_type` describing the pointed-to C type. Use
  `pointers` with the same element and access fields but without a length
  for non-array views such as a pointer to a linked-list node. Integral
  element types include `u32` for `unsigned int` and `i32` for `int`; use
  C spellings for other supported integer types, `double`, and `struct Name`.
- All binding names are actual C parameter identifiers and have to cover
  the signature exactly. Use `read_only` for `const` pointees and
  `read_write` for non-`const` pointees. A read-only view may observe writes
  through a mutable alias if the underlying C object permits them.
  Logical buffer extent is distinct from physical allocation capacity.
- Scalar arguments and results may be supported integers or `double`.
  Object pointer results and pointer tables are supported; for a table
  use a pointer C spelling such as `"const int *"` as `element_type`.
  Aggregate entry arguments and results and direct function pointer entry
  bindings are not currently supported. Pointers and function pointers
  inside named structures can be modeled.

`growth` describes n^exponent for a nonnegative integer exponent: 0 means
constant, 1 linear, 2 quadratic, when `growth.kind` is `"power"`.
Alternatively use `"growth": { "kind": "lean" }` to define a custom
growth function and input domain in the generated workspace's user-owned
`Claim.lean`. This works with `worst_case_upper`, `worst_case_tight`,
`amortized_upper`, `amortized_tight`, `expected_upper`, and `expected_tight`.
Growth is a proposed conclusion, not automatic inference. `unit` selects
the specification's first cost policy; it is not a source-supplied
arbitrary expression. `machine` requires the Lean form: it asks for a
pointwise `BoundedClaim.budget`, not Big-O or Theta as input size tends to
infinity. It has no threshold and needs at least one actual completed
valid observation. See the [custom claim guide](GETTING-STARTED.md#use-a-custom-complexity-claim).

The frontend rejects unknown/duplicate/missing required fields, unknown
versions, absent entry definitions, mismatched parameter types, and
unsupported growth forms. Typedef aliases are accepted; ordinary
`long long` stays fixed width and is not an unbounded annotation. This
validates the signature, not program safety or the claimed complexity.

| Metadata file in `examples\c` | Entry | Claimed growth |
| --- | --- | --- |
| `bubble_sort.refine.json` | `feasibility_bubble_sort` | n^2 |
| `prefix_sum.refine.json` | `feasibility_prefix_sum` | n |
| `increment_all.refine.json` | `increment_all` | n |
| `linear_search.refine.json` | `linear_search` | n |

Bubble sort and prefix sum retain the existing manually encoded Lean
reference and its completed complexity proofs. Increment-all is a fresh
elementary C input, including unsigned wraparound. It deliberately has no
handwritten DSL implementation: Step 4 translates it generically.
The C acceptance test checks these inputs against independent expected
outputs; that is distinct from a generated-program or complexity proof.

## Typed-source report (Step 2)

The CLI accepts `[--zig PATH] INPUT.refine.json` and emits JSON on stdout.
Compiler/metadata/source diagnostics use stderr and a nonzero exit; no
partial report is emitted on failure. Compiler processes have a 60-second
timeout. This is an inspection interface, not the final Lean output CLI.

The report includes the target, compiler version, source path, selected
entry/size/array declaration IDs, power exponent or Lean claim kind,
declaration table, and typed Clang AST. Explicit input models also include
`inputModel` and `entryBindings` in C declaration order, with each binding's
role and its length parameter if applicable. Declaration IDs and references are remapped
from compiler memory addresses to deterministic IDs for unchanged input.
Function, compound-statement, and `for` scopes remain distinct; shadowed
declarations are not merged by name. `previousDecl` and type-alias links
are preserved as well.

Clang's `qualType`, available `desugaredQualType`, casts, operator opcodes,
postfix/prefix flags, and empty `for` child slots are retained. The added
`type.isIndexTypedef` flag identifies an actual source typedef chain
ending in `refine_index`; it is **not** complete marked-expression domain
propagation or execution semantics by itself. Scalar and memory lowering
propagate marked values, including across supported function boundaries.

Each source-bearing node has an absolute-file `span`: UTF-8 byte offsets
(end exclusive), 1-based lines, and byte columns. Macro nodes use expansion
locations for that span and retain original spelling/expansion information
in Clang's `range` and `loc` fields. Type-only metadata may have a null span.

The adapter accepts declarations, `for`/`while`/`do`/`switch`/`if` statements,
array indexing, integer literals, operators, and casts needed for the
first workflow, including named structs, fields, and calls. It inspects the entire
input translation unit, not just the selected entry body. Unsupported node
kinds are reported with source locations rather than skipped.
Globals, static/extern locals, variadic and volatile forms,
and declarations from included files other than Refine's allocator header
are also currently rejected.
Ordinary macros in the single source file retain their locations.

These are temporary implementation boundaries, not removals from the
agreed final C scope. Later steps extend the AST/lowering support together.
Parsing a loop does not establish that it is canonical, terminates, or can
use a fixed-range DSL; the lowering mode checks those conditions separately.

## Checked C-to-DSL lowering (Step 4)

`[--zig PATH] --emit-lean INPUT.refine.json` emits a complete Lean module
to stdout, or a source-located error to stderr with nonzero exit and empty
stdout. The default JSON-report mode is unchanged. The generated namespace
is `Refine.Generated.F_<entry>` with `program : Cmd` for bounded ranges
or `program : Flow` for general control. Power metadata emits
`growth n := n ^ exponent`; Lean claim metadata leaves growth in the
user-owned `Claim.lean` for workspaces. Changing growth does not change
`program`. The source identity hashes UTF-8
text with CRLF normalized to LF, making artifacts checkout-independent.

Current statements include compound/null statements, scalar local
declarations and expressions, branches, direct writes to the configured
u32 array, general loops, `switch`, `break`, `continue`, and `return`.
Switch labels may be nested inside conditionals or loops; dispatch enters
the selected label without evaluating skipped conditions or loop initialization.
Declaration IDs distinguish shadowed locals and lexical counters.

Stage 6 additionally supports pure u32 subtraction, multiplication,
division/remainder, bitwise AND/OR/XOR/NOT, and shifts. Division by zero
and out-of-range shift counts are outside the well-behaved-C input
contract. Pure conditions support equality/inequality, nonzero tests,
logical NOT, AND and OR. Evaluation short-circuits logical AND/OR;
their static cost budget conservatively charges both operands, including
source-index/conversion events, even when one is not evaluated.

The scalar path covers `_Bool`, signed and unsigned 8-, 16-, 32-, and
64-bit integer locals, integer and character literals, arithmetic, bitwise
operations, comparisons, and target-width conversions. It supports local
assignments, compound assignments, prefix/postfix increments/decrements,
comma and conditional expressions, and scalar effects inside expressions.
It preserves C sequencing and evaluates operands left-to-right where C
leaves their order unspecified. Conditional and logical expressions
evaluate only the selected operands; their static cost is conservative.

Binary64 also supports decimal and hexadecimal literals, arithmetic `+ - * /`,
comparisons, casts, assignments and updates, and use in conditions. It is
available in locals, arrays, structs, and function arguments and returns.
`float`, `long double`, floating-point library calls, and byte reinterpretation
are not included. Costs use distinct binary64 arithmetic, comparison, and
literal events; cost proofs can use these events without evaluating the
floating-point result. In typed input heaps, use `.binary64 bits` cells at
byte offsets `8 * i` for a `double` array.

Marked locals use a separate Lean `Int` store. Their arithmetic and
comparisons remain mathematical, including mixed integral operands;
conversions back to ordinary types use the target's fixed-width rules.
Division and remainder round toward zero. The normal well-behaved-C
contract excludes division by zero and undefined signed arithmetic.
Bitwise operations on marked integers remain unspecified and are rejected.

Memory lowering supports local arrays and named structs, marked elements and
fields, mutable indices, address-taking, pointer aliases, and supported
memory operations within expressions. It preserves sequencing for defined C
executions; operand order is fixed where C leaves it unspecified. Cross-type pointer
casts and byte-level reinterpretation of marked values are rejected. Local
variable-length arrays are accepted only in the entry function, with its
unshadowed size parameter as their one-dimensional bound; other bounds are
rejected because Clang's JSON does not expose their evaluation. Shadowed
struct and typedef names in memory lowering are also rejected.

Function lowering supports internal direct calls and indirect calls through
compatible function pointers, including pointers in structs, and scalar,
pointer, and struct arguments and returns. Acyclic call graphs use distinct
allocation sites per function, which can be reused after return. Potentially
cyclic call graphs use a finite table of function bodies and fresh,
frame-relative storage for each invocation, including parameters, locals,
temporaries, and results. Pointers into live caller frames keep their
original addresses. Pointers to expired automatic storage are outside the
well-defined C contract; the model does not check lifetimes.
Function identities are distinct abstract pointer values. Indirect dispatch
requires a valid internal target; a function pointer in a supplied heap must
use that generated target's identity, not an external-object address.
Generated identities may change when the source changes.
Arbitrary external calls and variadic calls are unsupported. Direct, mutual, and indirect
recursion use the same frame mechanism. Evaluation fuel can be increased
without a fixed model-wide call-depth limit and is not charged as work.
The checker bounds successful modeled executions and does not establish
termination. When the input array has scalar elements, dispatch
only includes functions whose addresses are taken in the source; for
structured inputs it also includes possible supplied targets. Incompatible
marked annotations among compatible targets are rejected. Signature matching
uses C type structure, not machine size; it preserves qualifiers below the
top level of a parameter and distinguishes nested callback signatures.
In programs with calls,
pointer and callback initialization, assignment, arguments, and returns
cannot change marked annotations in their types.

Arguments are evaluated in the selected order, with logical and conditional
short-circuiting and comma sequencing preserved. Parameter binding, return
values, aggregate copies, call/return overhead, and the callee body contribute
to modeled work. `Flow.call_cost_le` and `Flow.CostBound` allow a caller's
proof to reuse a proved callee bound without unfolding its execution.
For recursive calls, `Flow.invoke_cost_le` accounts for argument binding,
body work, result copying, and call overhead. `Flow.recurrence_cost_le`
lets a proof assume bounds for any table target at strictly smaller
problem ranks, so it supports direct recursion, mutual recursion, and
multiple recursive calls without unrolling the interpreter. The rank is
chosen by the proof and is independent of evaluator fuel.

### Dynamic allocation

Include `refine_alloc.h` to use Refine's direct `malloc(size_t)` and
`free(void *)` calls. The translator finds the project header in `include`;
for a separate C build, add that directory to its include path and link a
concrete allocator. `size_t` is the target's unsigned 32-bit byte count.
`sizeof(type)` and `sizeof expression` are available for supported,
fixed-size types, using the target layout without evaluating the operand.
A typical declaration is `struct Node *p = malloc(count * sizeof *p);`.
An explicit cast of a fresh `malloc` result to an object pointer also
works. This does not enable general `void *`-mediated type changes or
calling the allocator through a function pointer.

The model assumes that valid requests succeed. It records the requested byte
count and returns a fresh, nonnull pointer, even for a zero-byte reservation
that cannot be dereferenced. Ordinary size arithmetic follows C conversions;
marked arithmetic can supply a nonnegative byte count beyond machine width.
Reservation does not initialize or copy cells. Reads need an in-bounds,
appropriately typed cell initialized by the program. Metadata is separate
from user cells and is not available to C expressions.

`free` releases a live block when passed its original base pointer;
`free(0)` does nothing. Released identities are not reused. Invalid frees,
use after free, and bounds/initialization violations are outside the
well-behaved-input contract, not dynamically diagnosed. The no-leak
assumption requires a successful run to release each block it allocated
before returning; Refine does not prove this automatically.

Reservation and release each charge one primitive event in the unit-cost
model, separate from their argument work and from any cell reads, writes,
or copies. This is not a bound on a C runtime allocator. `calloc` and
`realloc` are not supported.

The compiler JSON parser accepts AST nesting up to 512 levels; deeper input
is rejected. The original compact u32/range path is retained for previously
supported examples, while broader scalar expressions use the scalar path.
General control uses `Flow`; its input-size parameter is copied into mutable
state, while costs and growth retain the original input size. Array indices
that refer to mutable values use the memory path when the simpler paths
cannot represent them.

Legacy typed-input workspaces expose `initialState (heap : Memory)` and
`executeInput (fuel n : Nat) (heap : Memory)`. With a scalar parameter or
result, `u32` workspaces use `executeInput (fuel : Nat) (values : List (BitVec 32))`.
In both cases, scalar arguments are appended as `Int` binders in metadata
order and converted to their C types on entry. Integral return values are
exposed by `returnValue (r : Flow.Result)`, which returns `Option Int` or
`Option Bool` for `_Bool`. `none` means the result does not contain a
scalar return; `executeInput` itself returns `none` when the fuel runs
out. The original runners for `void` entries without scalar arguments
keep their signatures.

With an explicit `input_model`, the generated `initialState` and
`executeInput` take a `Memory` and arguments in C declaration order.
Integers use `Int`, binary64 arguments and returned values use raw `UInt64`
bits, and pointers use `Option Address` (`none` for null). A pointer
`returnValue` distinguishes an absent result from a null pointer. Use
`Address.input allocation byteOffset` for input objects; equal allocation
identifiers and overlapping offsets describe aliases. Store values at
their typed byte offsets, including the target's struct padding and
alignment. The heap can store pointer cells linking those objects.
Parameter slots are initialized separately from caller objects, before
execution. Machine `inputFits` checks integer ranges, nonnegative lengths,
and pointer view alignment and extent limits. It does not check heap
contents, lifetime, per-object bounds, alias validity, or total wasm memory;
the C input contract still assumes defined execution. For a proof, relate
`claim.valid` to `inputFits` and the corresponding `initialState`, and
include the initialized heap/layout assumptions. Machine `executeInput`
uses `0` as the model's separate size argument, not as a C length; C
lengths are the actual typed parameters in that state. The marked runner
supplies the primary marked size separately.

A compact range must declare one initialized marked counter, have a nonnegative
constant lower bound, test `counter < bound`, and increment by `++`.
Bounds/indices allow affine addition/subtraction of constants, size, and
active outer counters. They cannot read mutable word locals or the current
counter in its own bound. Size and active counters cannot be assigned in
the body. Side effects, pointer aliases, non-unit increments, and unsupported
casts are not approximated as a range; compatible cases use general control.

Signed affine expressions are collected before conversion to `Index`;
subtraction is applied only once to the complete positive/negative sums.
Thus `(n-2)+2` becomes n, not truncated subtraction followed by addition.
A negative upper bound clamps to zero, preserving an empty range for a
nonnegative lower bound. Array indices must be proved nonnegative from
n >= 0 and enclosing range inequalities by a conservative real-inequality
elimination check. Failure or the solver's constraint-resource limit
rejects translation; neither imposes an input-size bound. This is a
compiler-side check, not a Lean-verified compiler-equivalence theorem.

`Cmd.account events body` preserves the body's state transformation and
adds `eventWork model n events` to its execution and budget costs. Events
retain original index evaluations, conversions, loop initialization,
repeated condition evaluation, and counter updates. Ordinary normalized
DSL expression/range work remains charged too, so counts intentionally
overestimate rather than claim an exact count of C instructions. Events
are primitive categories, not embedded prices; unit pricing remains the
only production policy. The generic budget-soundness theorem covers this
constructor as well.

`Refine\Generated\{BubbleSort,PrefixSum,IncrementAll}.lean` are stored CLI
outputs, never hand-edited. Separate `Refine\Proofs` clients prove 200*n^2,
80*n, and 40*n bounds for n >= 1 using 7/4/4 proof lines. The theorems
quantify over arbitrary natural sizes and all initial states and audit
without admissions. Actual generated execution is compared with compiled
C for the three fixtures and fresh shadowing/affine/branch examples.

## Reusable bounded DSL (Step 3)

Import `Refine` or `Refine.HighLevel`; declarations live in
`Refine.HighLevel`. Modules are:

| Module under `Refine\HighLevel` | Responsibility |
| --- | --- |
| `Memory.lean` | Typed cells, disjoint allocation namespaces, addresses, and heap operations. |
| `Syntax.lean` | State, primitive categories, and the `Index`, `Word`, `Test`, `Cmd` types. |
| `CostModel.lean` | Pricing interface, expression/event work, `unitCost`. |
| `Semantics.lean` | Expression evaluation and executable `run`/`runRange`. |
| `Bounds.lean` | Lexical index caps, conservative budgets, soundness and complexity theorems. |
| `Flow.lean` | General control-flow execution and cost bounds. |
| `Examples.lean` | Separate manually encoded programs and the small completed complexity proofs. |
| `Tests.lean` | Separate kernel/runtime checks and comparisons with the preserved prototype. |

`run model n env program state` returns final state and natural-number
cost. The compact word operations use `BitVec 32` and natural-number cell
indices. Their lexical indices use `Nat`, pure bounds are evaluated once,
and subtraction is truncated. This compact path is only for the initial
nonnegative, canonical-loop specialization. The same state and command
syntax also provide the typed heap and signed marked-`Int` operations
described above. The frontend must check compact lowering rather than use
natural subtraction for arbitrary signed expressions.

`CostModel.charge n primitive` gives a nonnegative operation price. The
syntax contains no prices; the same program can be evaluated under a
different policy. The only production instance is `unitCost` (price 1).
The interface supports input-size/operation-dependent prices, but not yet
operand-value-dependent prices. No additional cost models or Big-O
preservation claims for changing models are supplied.

Expression work charges evaluated literal/read/arithmetic/comparison/load
nodes recursively. A local assignment or store adds its write charge;
`ite` charges its test, branch overhead, and only the taken body.
Sequencing sums costs; `skip` costs zero. A range charges both bounds
once, a check and range-step charge for each executed body, and one final
check. Unit pricing exactly preserves the prototype's counts, including
empty loops. This specifies the bounded DSL's range machinery, not a
literal count of every C loop operation. The lowering policy above
validates normalization and explicitly retains source-work events.

`budget model n caps program` conservatively bounds `run` for all states
when the lexical environment fits `caps`. `run_cost_le_budget` proves
that connection for every pricing policy supported by this interface.
`complexity_of_budget` turns a proved budget inequality into
`HasComplexity model program growth`: there exist a coefficient and
threshold uniform over all sizes at/above the threshold and all initial
states. A test set is not part of this theorem's quantification.

Both example proofs use these rules under `unitCost`, retain their
40*n^2 and 20*n execution-cost bounds, and have 7 and 4 proof lines.
They depend only on standard logical axioms, not admissions. The library
does not import the prototype. Its tests import the unchanged prototype
to compare outputs and exact costs, including wraparound cases.

General control uses `Flow.execute`, whose fuel bounds interpreter evaluation
only. `none` means the supplied fuel did not produce a result; it is not an
execution result or a modeled cost. `Flow.HasComplexity` bounds the cost of
every successful execution at every fuel, uniformly over states and sizes.
It does not establish termination. `Flow.loop_cost_le` supplies an invariant
and decreasing-rank rule for loops whose body and step complete normally.
`Flow.loop_control_cost_le` also handles loop control transfers, and
`Flow.loop_unconditional_cost_le` covers loops without a test. Their
`_withFunctions` variants apply the same rules under a linked function table.
The `Flow.execute_more` and `Flow.execute_deterministic` theorems establish
fuel stability and uniqueness of successful results, and
`Flow.atom_complexity_iff` connects the existing bounded DSL to `Flow`.

General-loop conditions charge their conservative scalar work and a
`rangeCheck`; continuing iterations also charge `rangeStep`. A `switch`
charges its test, branch overhead, and one `wordEq` per arm, conservatively
including the default arm. Each explicit `break`, `continue`, and `return`
charges one branch event. Fuel itself is never charged.

## Generated-file ownership and theorem (Step 5)

From the project root:

```powershell
.\refine.ps1 generate examples\c\bubble_sort.refine.json --name BubbleSort
.\refine.ps1 check BubbleSort
```

The launcher builds without restore/dependency rebuilds, then calls the C#
executable. Successful build chatter does not contaminate stdout inspection
reports. The executable also accepts `generate INPUT [--name NAME] [--zig
PATH]` and `check NAME` directly inside this Lake project. Default name:
`F_<entry>`. Names begin with A-Z and contain only ASCII letters/digits/_.

The workspace is `Refine\Workspace\<name>`:

- `Generated.lean` contains the formatted program, growth for power metadata,
  `initialState`, and `executeInput`. It imports the shared library, not
  copied proof infrastructure. Its namespace is `Refine.Workspace.<name>`.
  The header records the generator format, pinned compiler/target/model,
  normalized source identity, and metadata identity.
- `Claim.lean` is created only for Lean claim metadata. It is user-owned and
  declares the asymptotic size domain, valid workloads, and growth function.
- `Proof.lean` declares one user-facing `complexity` theorem. For power metadata
  it imports the generated module and uses
  `complexity : HasComplexity unitCost program growth` theorem for `Cmd`,
  or `Flow.HasComplexity unitCost program growth` for `Flow`, uniformly over
  sizes and initial states. For Lean claim metadata it imports `Claim.lean`
  and uses the selected predicate for that claim and generated program.
  It starts with an explicitly unfinished `sorry`. The proposed bound is
  a conclusion, never a premise. No reference solution is imported.
- `generation.json` records project-relative input paths, generator/target
  versions, and normalized source/metadata/generated-program hashes.

Existing claim and proof files are never opened for writing or replaced, even
if a new source or claim makes their proof invalid. New user files are staged and
published without overwrite; generated files are flushed to same-directory
temporary files and atomically renamed into place. The snapshot is committed
last. Multi-file publication is not a single filesystem transaction:
an I/O failure/interruption can leave a mixed snapshot, which `check`
rejects. Compiler/lowering failures publish nothing; temporary files are
cleaned on normal error paths. Unowned program files are not overwritten.

`check` rejects missing/stale/modified generation snapshots, builds the
actual proof, kernel-checks its type against the generated program and exact claim,
and audits transitive axioms. Only `propext`, `Quot.sound`, and
`Classical.choice` are allowed. Direct or helper admissions, custom axioms,
and a theorem of a different type cannot pass. It rechecks source identity
and claim/proof/snapshot stability before printing `VERIFIED`. Nonzero exit means
no completed/current proof was confirmed. Merely generating files or
successfully building a `sorry` does not verify a bound.

The well-behaved-C assumption above remains explicit; input helpers do not
prove memory safety or source equivalence. The bounded runner itself
terminates. The checker explicitly reports that general-flow termination
has not been established.

Gate A is exercised by generating all three acceptance programs, importing
them into separate completed 7/4/4-line proof clients, and passing `check`.
The original C/generated-DSL comparisons remain regression tests. The
user's bubble-sort proof is now completed separately from these reference
solutions. New proof templates are deliberately unfinished. See
`GETTING-STARTED.md` for the hands-on guide.
