/-
This module states the invariant/variant loop cost rule.
It is in the Proof tools layer. The final sum bound is left as a theorem proof.
-/

import Refine.Core.Semantics

namespace Refine

theorem loopCostRule
    (cm : CostModel w) (body : Stmt w)
    (I : Nat → State w → Prop) (variant : State w → Nat)
    (perIter : Nat → Nat) (σ : State w) (iterations : Nat)
    (hI : I iterations σ)
    (hDecrease : ∀ n σ₁ σ₂ c,
      I n σ₁ → Exec cm body σ₁ (.normal σ₂) c →
      n ≠ 0 → I (n - 1) σ₂ ∧ variant σ₂ < variant σ₁)
    (hCost : ∀ n σ₁ σ₂ c,
      I n σ₁ → Exec cm body σ₁ (.normal σ₂) c → c ≤ perIter n)
    (finalTest : Nat) :
    ∃ σ₂ c, Exec cm (.loop body) σ (.normal σ₂) c ∧
      c ≤ (List.range iterations).foldl (fun acc i => acc + perIter i) 0 + finalTest := by
  sorry

end Refine
