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

def genVC (p : Stmt w) (_marks : List (VCMark w)) :
    List (VerificationCondition w) :=
  -- TODO: Split CFG-like paths and collect preservation and cost goals.
  []

end Refine
