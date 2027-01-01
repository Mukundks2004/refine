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
