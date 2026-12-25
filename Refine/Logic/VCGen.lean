/-
This module is a placeholder verification-condition generator interface.
It is in the Proof tools layer and intentionally does not implement translation or VC solving.
-/

import Refine.Core.Semantics

namespace Refine

structure VCMark (w : Nat) where
  invariant : State w → Prop
  costBound : State w → Nat

def VerificationCondition (w : Nat) : Type :=
  State w → Prop

structure VCGenerator (w : Nat) where
  generate : Stmt w → List (VCMark w) → List (VerificationCondition w)

end Refine
