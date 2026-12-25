/-
This module states the invariant/variant loop cost rule.
It is in the Proof tools layer. The final sum bound is left as a theorem proof.
-/

import Refine.Core.Semantics

namespace Refine

theorem loopCostRule
    (cm : CostModel w) (p : Program w) (body : Stmt w)
    (I : State w → Prop) (variant : State w → Nat)
    (perIter exitCost : Nat) (σ σ' : State w) (cost : Nat)
    (hI : I σ)
    (hStep : ∀ σ₁ σ₂ c,
      I σ₁ → Exec cm p body σ₁ (.broke 0 σ₂) c →
      I σ₂ ∧ variant σ₂ < variant σ₁ ∧ c ≤ perIter)
    (hExit : ∀ σ₁ σ₂ c,
      I σ₁ → Exec cm p body σ₁ (.normal σ₂) c → c ≤ exitCost)
    (hRun : Exec cm p (.loop body) σ (.normal σ') cost) :
    cost ≤ variant σ * perIter + exitCost := by
  -- TODO: Induct on the loop derivation and use the decreasing variant.
  sorry

end Refine
