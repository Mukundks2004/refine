# Task: scaffold a Lean 4 project skeleton called `Refine`

You are setting up the initial structure of a research project. The goal right now is a
**skeleton that demonstrates the architecture**, not a finished system. Every file should exist,
have a clear module docstring, contain the key type and function signatures, and state the main
theorems with `sorry` proofs. The project must build with `lake build`: warnings for `sorry`
are fine, errors are not.

## What the project is

Refine is a Lean 4 framework, built on Mathlib, for proving the **running time** of real
programs on a **word RAM**. Every value is a w-bit word, and every primitive operation costs 1
by default.

Planned pipeline (only the Lean side is built in this task):

```
C or Rust source ──clang/rustc──▶ integer-only WebAssembly ──translator──▶ Lean file in Refine
                                                                          │
                     user writes precondition, spec, cost bound, loop     │
                     invariants, and proves: correctness, exact cost,  ◀──┘
                     big-O cost
```

The translator's output must be a program in **Refine's own language and semantics**, not
another project's. The translator itself is out of scope for this task (see "Placeholders").

## Fixed design decisions (follow these)

- **Word size `w : ℕ` is a parameter**, not fixed to 64. Values are `BitVec w`, so arithmetic
  wraps modulo 2^w, matching Wasm. Theorems will assume w is large enough to address all the
  memory a program uses. Provide a predicate for this, e.g. `WordFits w S := S ≤ 2 ^ w`.
- **One language**, shaped like WebAssembly's structured control flow, with no arbitrary jumps.
  Statements: `skip`, `set` (local := expr), `store` (M[e₁] := e₂), `seq`, `ite`, `block`,
  `loop`, `br n` (exit to the n-th enclosing block, or restart the n-th enclosing loop, as in
  Wasm), `brIf e n`, `call f args`, `ret`. Do not name anything `while`. A while loop is
  written `block (loop (brIf (¬c) 1; body; br 0))`.
- Expressions: `const (c : BitVec w)`, `get` (a local), `bin op e₁ e₂`, `load e` (M[e]).
- `BinOp` holds Wasm's integer binary operations, using `BitVec`'s definitions: `add sub mul
  divU remU divS remS and or xor shl shrU shrS`, plus comparisons returning 0 or 1: `eq ne ltU
  ltS leU leS gtU gtS geU geS`. Shifts take the amount mod w, as in Wasm. Division by zero uses
  `BitVec`'s result (theorems will assume it never happens). Wasm's unary operations (`eqz`,
  `clz`, `ctz`, `popcnt`) and rotations: include them if `BitVec` makes it straightforward;
  otherwise list them as TODO in DECISIONS.md.
- State: `locals : Local → BitVec w` (with `Local := ℕ`) and `mem : BitVec w → BitVec w`,
  all zero initially. One word per address in v1 (Wasm's bytes are an open question).
  Function calls run with a fresh set of locals.
- `Outcome`: finished normally with state σ, broke out n levels with σ, or returned an optional
  value with σ.
- **The cost model is a parameter** of the semantics:
  `structure CostModel` saying which operations are allowed, and a cost for each operation as a
  function of its operands' values (`ℕ → ℕ → ℕ` on `toNat`), so that log-cost variants can be
  expressed. Also give costs for const, get, set, load, store, branches and calls. Provide three
  instances:
  - `baseModel`: every operation allowed, every cost 1.
  - `minimalModel`: only `add sub mul ltU eq`, cost 1.
  - `logCostModel`: every operation allowed; costs by bit length, for comparison experiments.
    With ℓ x = max 1 (Nat.size x): add/sub/compare/bitwise cost ℓ a + ℓ b; mul/div/rem cost
    ℓ a * ℓ b; shifts cost ℓ a + ℓ k; load/store cost ℓ addr + ℓ value.
- **Semantics**: a big-step inductive relation carrying the cost,
  `Exec (cm : CostModel) : Stmt w → State w → Outcome w → ℕ → Prop`, plus a fuel-based
  interpreter `run (cm) (fuel : ℕ) : Stmt w → State w → Option (Outcome w × ℕ)`, with
  `run_sound` and `run_complete` stated (proofs may be `sorry`). Running an operation the cost
  model doesn't allow should get stuck, with no `Exec` derivation.
- Asymptotic statements use Mathlib's `Asymptotics.IsBigO` along `Filter.atTop`. Use Mathlib
  freely in every layer.

## Directory layout to create

```
Refine.lean                      -- root: imports everything below
Refine/
  Core/
    Ops.lean                     -- BinOp and its BitVec evaluation
    CostModel.lean               -- CostModel structure; baseModel, minimalModel, logCostModel
    Syntax.lean                  -- Expr, Stmt, Func (params, number of locals, body), Program
    State.lean                   -- State, Outcome, initial state
    Semantics.lean               -- expression evaluation with cost; Exec; run; run_sound; run_complete
  Logic/
    Hoare.lean                   -- cost-annotated triples {P} s {Q} with cost ≤ bound; basic rules stated
    LoopRule.lean                -- invariant + variant + per-iteration cost bound ⇒ total cost bound
    VCGen.lean                   -- placeholder: interface for a verification-condition generator
  Lemmas/
    Words.lean                   -- BitVec helper lemmas (toNat of add when there is no overflow, etc.)
    Sums.lean                    -- bounds for sums of per-iteration costs
    Asymptotics.lean             -- helpers from exact bounds to IsBigO, incl. n * Nat.log 2 n forms
    Transfer.lean                -- transfer lemma: a bound in model A gives a bound in model B
  Routines/
    Routine.lean                 -- structure bundling a routine's Func, its spec and its cost lemma
    Div2.lean                    -- ⌊x/2⌋ using only minimalModel operations; correctness and O(w) cost stated
    Alloc.lean                   -- bump allocator (malloc; free does nothing); O(1) cost stated
  Input/
    Shapes.lean                  -- WordFits; ArrayInput (base n σ): σ holds n words at base..base+n
  Examples/
    ArraySum.lean                -- hand-written sum of an array: correctness (sum mod 2^w),
                                 -- exact cost ≤ C*n + C', and IsBigO n
    MergeSort.lean               -- bottom-up merge sort: program may be sorry/TODO; the four target
                                 -- theorems stated (sorted, permutation, comparisons ≤ n*⌈log₂ n⌉,
                                 -- cost O(n log n)), each assuming WordFits w (2*n + c)
examples/
  c/sum.c                        -- the C version of ArraySum
  c/merge_sort.c                 -- the C version of MergeSort (bottom-up, no recursion)
tools/
  translate/README.md            -- placeholder describing the planned Wasm → Refine translator
docs/
  ARCHITECTURE.md                -- the layers (below) and how files map to them
  DECISIONS.md                   -- the fixed decisions above, choices you made, open questions
README.md                        -- what the project is, how to build, the planned user workflow
```

## Architecture (put this in docs/ARCHITECTURE.md and respect it in imports)

Layers, each depending only on the ones below it:

1. **Core model**: Ops, CostModel, Syntax, State, Semantics
2. **Lemma libraries**: Lemmas/*, Routines/*, Input/*
3. **Proof tools**: Logic/*
4. **Per-algorithm work**: Examples/* (in real use: the translator's output, plus the user's spec
   and proofs)

## Requirements for every Lean file

- Start with a `/-! ... -/` module docstring: its purpose, which layer it belongs to, and what is
  implemented vs. TODO.
- Implement data types and simple functions for real: `BinOp.eval`, the cost models, `Expr`,
  `Stmt`, `State`, `Outcome`, expression evaluation. Use `sorry` only for proofs and genuinely
  hard bodies, each marked with a `-- TODO:` saying what is needed.
- Implement `Exec` as a real inductive with one constructor per statement form. If the rules
  for `block`, `loop` and `br` are tricky, write them anyway and note any doubts in DECISIONS.md.
- Implement `run` for real. Add `#eval` checks running ArraySum with w = 8 and w = 64 on a small
  array, showing the result and the total cost under `baseModel` and `logCostModel`.
- Keep names consistent across files and docs. Use the namespace `Refine`.
- Do not add features beyond this list. Where something is ambiguous, pick the simplest option
  and record it in docs/DECISIONS.md under "Choices made during scaffolding".

## Placeholders (do not implement)

- The translator (`tools/translate/`): only a README describing:
  - its input: integer-only `.wasm` from `clang --target=wasm32 -O1 -nostdlib`, or
    `rustc --target wasm32-unknown-unknown` with `#![no_std]`;
  - the mapping: Wasm i64 operations become w-bit operations; i32 operations become w-bit
    operations followed by masking to 32 bits; the operand stack is folded into expressions;
  - its output: a Lean file containing a `Program`, plus theorem stubs with `sorry`;
  - the open question of whether it is written in Lean or as an external tool, and the option
    of reusing an existing Lean Wasm parser (Talos or WasmLean).
- The VC generator: only an interface and a docstring.

## Setup and finish

1. Create the project with `lake new Refine math` (Mathlib dependency), or equivalent.
2. Run `lake exe cache get`, then `lake build`, and fix all errors.
3. At the end, report:
   - the file tree;
   - which definitions are fully implemented;
   - every remaining `sorry`, grouped by file;
   - the `#eval` outputs;
   - anything you put in DECISIONS.md.