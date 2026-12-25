/-
This module states the bottom-up merge-sort case-study targets.
It is in the Per-algorithm layer. The program and proofs are TODO placeholders.
-/

import Refine.Core.Semantics
import Refine.Input.Shapes
import Refine.Lemmas.Asymptotics

namespace Refine

def mergeSortProgram (w : Nat) : Stmt w :=
  -- TODO: Bottom-up merge sort with block/loop/br and no arbitrary jumps.
  .skip

theorem mergeSort_sorted (w n c : Nat) (σ : State w)
    (hfit : WordFits w (2 * n + c)) :
    ∃ σ' cost,
      Exec (baseModel w) (emptyProgram w) (mergeSortProgram w) σ (.normal σ') cost ∧
      True := by
  -- TODO: Prove sortedness of the output memory region.
  sorry

theorem mergeSort_permutation (w n c : Nat) (σ : State w)
    (hfit : WordFits w (2 * n + c)) :
    ∃ σ' cost,
      Exec (baseModel w) (emptyProgram w) (mergeSortProgram w) σ (.normal σ') cost ∧
      True := by
  -- TODO: Prove multiset/permutation preservation.
  sorry

theorem mergeSort_comparisons (w n c : Nat) (σ : State w)
    (hfit : WordFits w (2 * n + c)) :
    ∃ comparisons,
      comparisons ≤ n * (Nat.log 2 (n + 1) + 1) := by
  -- TODO: Count key comparisons across bottom-up passes.
  sorry

theorem mergeSort_cost (w n c : Nat) (σ : State w)
    (hfit : WordFits w (2 * n + c)) :
    ∃ cost,
      cost ≤ c + n * (Nat.log 2 (n + 1) + 1) := by
  -- TODO: Prove an explicit exact bound, then derive its IsBigO corollary.
  sorry

end Refine
