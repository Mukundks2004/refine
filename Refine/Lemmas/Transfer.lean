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

theorem transferExec (w : Nat) (A B : CostModel w)
    (t : ModelTransfer w A B) (s : Stmt w)
    (σ : State w) (o : Outcome w) (c : Nat)
    (h : Exec A s σ o c) :
    ∃ c', c' ≤ t.factor * c ∧ Exec B s σ o c' := by
  -- TODO: Induct on the Exec derivation and apply primitive cost factors.
  sorry

end Refine
