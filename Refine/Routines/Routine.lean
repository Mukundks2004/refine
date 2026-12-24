/-
This module bundles a routine function with its specification and cost lemma.
It is in the Lemma/routine library layer.
-/

import Refine.Core.Semantics

namespace Refine

structure Routine (w : Nat) where
  func : Func w
  spec : State w → State w → Prop
  cost : Nat
  costLemma : ∀ σ σ' c, Exec (baseModel w) (.call 0 []) σ σ' c →
    c ≤ cost

end Refine
