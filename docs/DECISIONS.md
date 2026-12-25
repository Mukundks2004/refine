# Decisions

## Fixed decisions

- Word size is a parameter `w : Nat`; values use `BitVec w`.
- Refine uses one structured language with `block`, `loop`, `br`, and `brIf`.
- Memory is a total word-addressed map; each address stores one word.
- Function calls run with fresh locals, share memory, and restore caller locals.
- Costs are parameterized through `CostModel w`.
- Asymptotic claims use Mathlib's `Asymptotics.IsBigO` along `Filter.atTop`.

## Choices made during scaffolding

- Unavailable unary operations and rotations are represented as TODO items rather than additional constructors.
- `block` consumes one break level by converting `broke 0` to `normal`; nested blocks consume levels recursively.
- `loop` treats `broke 0` as a restart; larger break depths are decremented and
  propagated to the enclosing construct. Normal completion exits the loop.
- The interpreter is fuel-based and conservatively returns `none` when fuel is exhausted.
- Traps are explicit outcomes and retain memory changes made before the trap.
- A `Program` is supplied explicitly to both `Exec` and `run`. A missing
  function, mismatched argument count, or branch escaping a call gets stuck.
- `call` discards a return value; `callAssign` requires a returned value and
  stores it in a caller local, charging the local assignment cost.
- Array memory is indexed by `BitVec` addresses and one word stores one array element.
- The experimental Wasm translator uses a different representation: one word
  per byte, with little-endian loads and stores. It checks bounds by default;
  `--assume-in-bounds` omits those checks under a caller-supplied assumption.

## Open questions

- Whether unary Wasm operations should be represented by a dedicated `UnOp` once BitVec APIs are verified.
- Whether function frames belong in `State` or are maintained by a call rule.
- Whether loop break semantics should carry an explicit continuation stack rather than numeric levels.
- The final choice of 32-bit and 64-bit address/masking behavior for generated Wasm translations.
