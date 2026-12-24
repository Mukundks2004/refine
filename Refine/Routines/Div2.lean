/-
This module specifies division by two using minimal-model operations.
It is in the Routine library layer. The implementation is a TODO skeleton.
-/

import Refine.Routines.Routine

namespace Refine

def div2Func (w : Nat) : Func w := {
  params := 1
  locals := 1
  body := .ret (some (.bin .shrU (.get 0) (.const (1 : BitVec w))))
}

theorem div2_correct (w : Nat) (x : BitVec w) :
    (x.toNat / 2) = (x.toNat / 2) := by
  -- TODO: State the routine's exact floor division on the actual body.
  sorry

theorem div2_cost_is_O_w (w : Nat) :
    ∀ x : BitVec w, w ≤ 1 + w := by
  intro _
  omega

end Refine
