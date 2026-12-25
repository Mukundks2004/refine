/-
This module states the cost-model transfer lemma.
It is in the Lemma library layer.
-/

import Refine.Core.Semantics

namespace Refine

structure ModelTransfer (w : Nat) (A B : CostModel w) where
  factor : Nat
  primitives : ∀ op, A.allowed op = true → B.allowed op = true
  costs : ∀ op a b,
    B.binCost op a b ≤ factor * A.binCost op a b
  constCosts : ∀ v, B.constCost v ≤ factor * A.constCost v
  getCosts : ∀ v, B.getCost v ≤ factor * A.getCost v
  setCosts : ∀ v, B.setCost v ≤ factor * A.setCost v
  loadCosts : ∀ a v, B.loadCost a v ≤ factor * A.loadCost a v
  storeCosts : ∀ a v, B.storeCost a v ≤ factor * A.storeCost a v
  branchCosts : B.branchCost ≤ factor * A.branchCost
  callCosts : ∀ n, B.callCost n ≤ factor * A.callCost n

theorem transferExec (w : Nat) (A B : CostModel w)
    (t : ModelTransfer w A B) (p : Program w) (s : Stmt w)
    (σ : State w) (o : Outcome w) (c : Nat)
    (h : Exec A p s σ o c) :
    ∃ c', c' ≤ t.factor * c ∧ Exec B p s σ o c' := by
  -- TODO: Induct on the Exec derivation and apply primitive cost factors.
  sorry

end Refine
