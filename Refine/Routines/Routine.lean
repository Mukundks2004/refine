/-
This module bundles a routine function with its specification and cost lemma.
It is in the Lemma/routine library layer.
-/

import Refine.Core.Semantics

namespace Refine

structure Routine (w : Nat) where
  func : Func w
  program : Program w
  spec : State w → State w → Prop
  cost : Nat
  costLemma : ∀ σ σ' c, Exec (baseModel w) program func.body σ (.normal σ') c →
    c ≤ cost ∧ spec σ σ'

end Refine
