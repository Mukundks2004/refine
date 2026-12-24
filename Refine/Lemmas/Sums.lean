/-
This module contains reusable bounds for sums of iteration costs.
It is in the Lemma library layer.
-/

import Mathlib

namespace Refine

theorem arithmeticSumBound (n c : Nat) :
    (List.range n).foldl (fun acc _ => acc + c) 0 ≤ n * c := by
  -- TODO: Fold range induction and distribute the constant.
  sorry

theorem geometricSumBound (n c : Nat) :
    (List.range n).foldl (fun acc i => acc + c * i) 0 ≤ c * n * n := by
  -- TODO: Bound the finite arithmetic progression.
  sorry

end Refine
