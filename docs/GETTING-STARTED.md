# Your first complexity proof

Run these commands in PowerShell from the repository root. The installed
Lean, .NET SDK, and Zig toolchains are used; Mathlib is not reinstalled.
On a fresh checkout, restore the frontend project once as described in
the main README.

## Generate bubble sort

```powershell
.\refine.ps1 generate examples\c\bubble_sort.refine.json --name BubbleSortExercise
```

This reads the actual C implementation in `examples\c\feasibility.c` and
its input-size/model/complexity metadata. It creates:

| File under `Refine\Workspace\BubbleSortExercise` | Ownership |
| --- | --- |
| `Generated.lean` | Tool-owned, readable translation and input helpers. |
| `Proof.lean` | Yours. Generated only if missing; never overwritten. |
| `generation.json` | Tool-owned source/metadata/program identity snapshot. |

Open `Generated.lean` to inspect `program`. It is a DSL program, not
machine code or a collection of precomputed executions:

- `.forRange lower upper body` iterates from lower inclusive to upper
  exclusive; `.bound 0` is the innermost counter, `.bound 1` the next outer.
- `.load` and `.store` read/write array cells; `.local 0` is a local slot.
- `.ite` branches, and `.seq` runs statements in order.
- `.account` retains primitive-operation charges removed by normalization.
  The resulting cost is conservative, not an exact C instruction count.

Data uses unsigned 32-bit words. `initialState` embeds an input list;
`executeInput` runs the translated program with that list's length and
returns the final state and cost. `growth n := n ^ 2` comes from your
metadata, not a premise that the program is already quadratic.

## Try your proof

Open `Refine\Workspace\BubbleSortExercise\Proof.lean` and replace `sorry` with your
proof. That is the only file you need to edit. It imports the generated
program and the shared proof library, not the completed reference proof.
Choose a name not already in use: regeneration preserves an existing proof
instead of replacing it with a new template. The existing `BubbleSort`
workspace already contains a completed proof.

The theorem states `HasComplexity unitCost program growth`: some fixed
coefficient and threshold bound the actual modeled execution cost by
`coefficient * n^2`, for every size above the threshold and every initial
state. It is not limited to the concrete regression inputs. The reusable
budget and execution-cost rules are in `Refine\HighLevel\Bounds.lean`.

```powershell
.\refine.ps1 check BubbleSortExercise
```

The check builds your actual proof, verifies its statement against the
generated program/growth, and audits its transitive axiom dependencies.
`VERIFIED` and exit code 0 mean a completed proof. Leaving `sorry`, using an
admitted helper, introducing a custom axiom, or proving a different claim
returns nonzero. Only the standard logical axioms `propext`, `Quot.sound`,
and `Classical.choice` are allowed. A plain `lake build` may accept `sorry`
with a warning; it is not a substitute for this check.

The completed reference solution remains separately in
`Refine\Proofs\BubbleSort.lean`; you do not need to look at it to try.

### Try a function that returns a result

```powershell
.\refine.ps1 generate examples\c\linear_search.refine.json --name LinearSearch
.\refine.ps1 check LinearSearch
```

`int linear_search(const unsigned *values, refine_index n, unsigned key)`
returns `1` on the first hit and `0` on a miss. It does not modify the
array. The metadata names `key` in `scalar_parameters`; the generated Lean
runner accepts it separately. In the generated namespace,
`(executeInput 128 [7, 9] 9).bind returnValue` evaluates to `some 1`.
The completed proof bounds the execution cost for all keys and inputs,
not just the example; early returns require the general `Flow` loop rule.

### Use an ordinary C signature

For `int binary_search(const int arr[], int n, int target)`, use metadata
like this without changing the source:

```json
{
  "version": 1,
  "source": "binary_search.c",
  "entry": "binary_search",
  "input_model": "machine",
  "size_parameter": "n",
  "arrays": {
    "arr": { "length_parameter": "n", "element_type": "i32", "access": "read_only" }
  },
  "scalar_parameters": ["target"],
  "model": "unit",
  "complexity": { "kind": "worst_case_upper", "growth": { "kind": "lean" } }
}
```

The generated `executeInput` takes fuel, a typed heap, then `arr`, `n`,
and `target` in C declaration order. Use `some (Address.input 0 0)` for
the array pointer and `.integer 32 true value` cells at byte offsets
`4*i`; `returnValue` returns an `Option Int`. This is fixed-width
execution. In `Claim.lean`, `Claims.BoundedClaim` uses a `budget : Size →
Nat` on the declared finite input domain: no asymptotic threshold or
implicit coefficient. A tight bounded claim proves the exact worst
budget for each valid size, with a matching execution. For unbounded
asymptotics, choose the explicit marked model instead of silently widening
the `int` in this example.

### Use a custom complexity claim

To request a tight worst-case bound, set this in the metadata and run
`generate`:

```json
"complexity": { "kind": "worst_case_tight", "growth": { "kind": "lean" } }
```

`Claim.lean` and `Proof.lean` are yours; regeneration preserves both. In
`Claim.lean`, replace the placeholder with a definition of `claim`. This
example requests `Θ(1 + log₂ n)` for a family of initialized arrays:

```lean
open Refine.HighLevel

def claim : Claims.Claim Claims.Input where
  Size := Nat
  scale := id
  valid := fun n input => input.length = n ∧
    ∃ values : List (BitVec 32), values.length = n ∧ input.state = initialState values
  cofinal threshold := by
    let values := List.replicate threshold (0 : BitVec 32)
    exact ⟨threshold, ⟨threshold, initialState values⟩, Nat.le_refl _, rfl, values, by simp [values], rfl⟩
  growth := fun n => 1 + Nat.log2 n
```

This example assumes a list-based `initialState` without extra arguments.
Adapt `valid` to the source's actual contract (e.g. sorted inputs,
initialized buffers, and allowed keys). `Size` can be a tuple. For a
graph parameterized by vertices and edges, use a pair, relate both
components to the input, and choose `scale` to say which size region the
eventual bound covers. `cofinal` requires valid inputs at arbitrarily
large scales. It does not prove that the domain models your C correctly.
`growth` is any natural-valued Lean function. For example, opt into Mathlib
and use a ceiling for a real-valued growth rate:

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable def strassenGrowth (n : Nat) : Nat :=
  Nat.ceil ((n : ℝ) ^ (Real.log 7 / Real.log 2))
```

Use `noncomputable def claim` when referring to a noncomputable growth
function. Choosing `growth` does not translate, solve, or weaken the bound.
Edit `Claim.lean` and rerun `check` without regenerating `program`.

`worst_case_upper` bounds the cost of every completed execution from a
valid input above the threshold. `worst_case_tight` additionally needs
an actual completed execution witnessing the lower bound for every
sufficiently large realizable size tuple. It cannot use a lower bound
on a conservative budget instead. `amortized_upper`/`amortized_tight`
bound mean cost per invocation in a nonempty sequence of the entry,
threading each invocation's final state to the next. `expected_upper`/
`expected_tight` take a nonempty finite weighted distribution of inputs
with positive integer weights, require a modeled execution for every
sample of each valid distribution, and bound the weighted mean. For
an expected bound under a specific input distribution, make `valid`
select that distribution, not an unrestricted family. These are finite
input distributions, not implicit randomized C semantics.

The generated `Proof.lean` names the chosen predicate, the unit cost
model, the generated program, and `claim`. `check` checks that exact
theorem, including its transitive assumptions, rather than trusting
its name. A proof for another domain or an upper bound alone does not
pass a tight check. If you migrate a previous power-based workspace,
update your preserved `Proof.lean` to import `Claim.lean` and use the
new theorem type printed in a fresh workspace.

### Reusable proof rules

- For a `Cmd` program such as bubble sort, use `complexity_of_budget`
  and `simp [program, growth, refine_cost]` to expose the cost expression.
  Prove the remaining arithmetic for your algorithm; for example, bubble
  sort uses `n ≤ n * n` when `n ≥ 1`. `refine_cost` is an opt-in simp set
  for cost definitions, not a tactic that proves asymptotic claims.
- For a `Flow` built from atomic commands, sequences, branches, and
  nonrecursive inline calls, `Flow.staticBudget` computes a conservative
  bound without evaluating the program. `Flow.complexity_of_staticBudget`
  needs a proof of that computed summary and a growth inequality. Try
  `rfl` for a concrete summary, or `simp [program, refine_cost]` for a
  symbolic one. If it returns `none`, supply an explicit bound for the
  unsupported control flow instead.
- For explicit bounds, `Flow.complexity_of_boundFrom` combines a
  `Flow.BoundFrom` summary with the growth inequality.
  `Flow.BoundFrom.atom_then` establishes the next command's precondition
  from an atomic command's resulting state. `Flow.BoundFrom.while_atom`
  handles a pre-tested loop with an atomic body and no separate step:
  give an initial rank cap, an invariant, and a decreasing rank per
  iteration. Use `Flow.loop_control_cost_le_withFunctions` when the body
  can break or continue. `Flow.BoundFrom.invoke` reuses a table callee's
  unconditional bound and accounts for argument and result transfer;
  `Flow.invoke_cost_le` accepts a callee precondition.
- `State.readMemory_writeMemory_other`, `State.allocate_read_other`,
  and `State.deallocate_read_other` express which reads are preserved.
  For the legacy u32 input bridge, different byte offsets must also select
  different word indices when both addresses belong to that input.

To use Mathlib, add `import Refine.HighLevel.BigO` to your proof file.
`nat_bound_iff_isBigO` relates an eventual natural-number cost comparison
to `Asymptotics.IsBigO Filter.atTop` after casting to the reals.
`hasComplexity_iff_isBigO_summary` and its `Flow` counterpart relate the
program claim to one summary function that eventually bounds **every**
execution's cost at a given size (every successful execution for `Flow`).
The bridge neither assumes a worst-case execution exists nor proves
termination. Ordinary generated files and proofs need no Mathlib import.

## Change C and regenerate

Rerun the same `generate` command. Generated definitions and their snapshot
are replaced; **your proof is preserved byte for byte**, even if the
changed program means you now need to update the proof yourself.
Generation does not claim that a preserved proof still works.

`check` rejects stale source/metadata, edited generated definitions, and
inputs that change during checking. Regenerate first, then check again.
Compiler/lowering failures return nonzero without replacing previous
outputs. Generated files are published by same-directory atomic renames;
the snapshot is published last, so an interrupted multi-file update
cannot pass the snapshot check as a current translation.

## Other inputs

```powershell
.\refine.ps1 generate examples\c\prefix_sum.refine.json --name PrefixSum
.\refine.ps1 generate examples\c\increment_all.refine.json --name IncrementAll
```

For your own algorithm, copy a metadata file, set `source`, `entry`, array,
size, and claimed growth, then run `generate` on it. Paths inside metadata
are relative to that metadata file. Without `--name`, the workspace is
`F_<entry>`. Names start with an uppercase ASCII letter and contain only
letters, digits, or underscores. Use a distinct name for each exercise.

The launcher resolves paths from the repository root and builds the
frontend without restore or dependency rebuilds. `--zig PATH` overrides
`REFINE_ZIG` and PATH for generation. The original JSON inspection and
`--emit-lean` stdout interfaces remain available through the same launcher.

### Reproduce the fresh acceptance examples

```powershell
$env:PYTHONPATH = (Resolve-Path .\tools\source).Path
python -B -m unittest -v `
  test_workflow.WorkflowTests.test_acceptance_running_maximum `
  test_workflow.WorkflowTests.test_acceptance_marked_spread
```

The running maximum uses an `unsigned` input array and marks the length
and loop index. Its proof uses the shared range budget and a linear
inequality. The endpoint-spread example declares the array element type as
`refine_index` in metadata and uses the same typedef for its array
elements, struct field, and helper arguments and return. Its proof uses
the certified constant-cost summary. Both tests generate their workspaces,
fill in only `Proof.lean`, audit the claim, and compare the generated
runner with compiled C on corresponding inputs. The spread test also
checks Lean-only cases with signed values and a sparse array index outside
the 64-bit C range.

### What acceptance does not establish

This is not the full C17 language. The supported dialect includes mutable
loops and array indices, structs, internal calls, recursion, binary64,
and project-provided `malloc` and `free`. General-flow complexity proofs
bound terminating runs, but do not prove termination, memory safety,
functional correctness, or a native runtime bound. Compiled C comparisons
test the translation; they do not formally prove it equivalent to C.
See [the supported dialect and input assumptions](CONVENTIONS.md) for
the precise boundaries.
