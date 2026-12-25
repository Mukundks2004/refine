/-
This module contains reusable bounds for sums of iteration costs.
It is in the Lemma library layer.
-/

import Std

namespace Refine

theorem arithmeticSumBound (n c : Nat) :
    (List.range n).foldl (fun acc _ => acc + c) 0 ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
      simpa [List.range_succ, List.foldl_append, Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add_right ih c

theorem geometricSumBound (n c : Nat) :
    (List.range n).foldl (fun acc i => acc + c * i) 0 ≤ c * n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      calc
        _ ≤ c * n * n + c * n := Nat.add_le_add_right ih _
        _ ≤ c * (n + 1) * (n + 1) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega

end Refine
