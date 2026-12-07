/-
This module defines the mutable state and big-step outcomes.
It is in the Core model layer. Memories are total and initially zero.
-/

import Refine.Core.Syntax

namespace Refine

structure State (w : Nat) where
  locals : Local → BitVec w
  mem : BitVec w → BitVec w

inductive Outcome (w : Nat) where
  | normal : State w → Outcome w
  | broke : Nat → State w → Outcome w
  | returned : Option (BitVec w) → State w → Outcome w

def initialState (w : Nat) : State w := {
  locals := fun _ => 0
  mem := fun _ => 0
}

end Refine
