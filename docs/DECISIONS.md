# Decisions

## Fixed decisions

- Word size is a parameter `w : Nat`; values use `BitVec w`.
- Refine uses one structured language with `block`, `loop`, `br`, and `brIf`.
- Memory is a total word-addressed map; each address stores one word.
- Function calls run with a fresh local namespace, although a full call stack is still TODO.
- Costs are parameterized through `CostModel w`.
- Asymptotic claims use Mathlib's `Asymptotics.IsBigO` along `Filter.atTop`.

## Choices made during scaffolding

- Unavailable unary operations and rotations are represented as TODO items rather than additional constructors.
- `block` consumes one break level by converting `broke 0` to `normal`; nested blocks consume levels recursively.
- `loop` treats `broke 0` as a restart and `broke 1` as a normal loop exit.
- The interpreter is fuel-based and conservatively returns `none` when fuel is exhausted.
- Function calls have fresh locals in the intended semantics, but the skeleton call rule currently executes at a call-site state.
- Array memory is indexed by `BitVec` addresses and one word stores one array element.

## Open questions

- Whether unary Wasm operations should be represented by a dedicated `UnOp` once BitVec APIs are verified.
- Whether function frames belong in `State` or are maintained by a call rule.
- Whether loop break semantics should carry an explicit continuation stack rather than numeric levels.
- The final choice of 32-bit and 64-bit address/masking behavior for generated Wasm translations.
