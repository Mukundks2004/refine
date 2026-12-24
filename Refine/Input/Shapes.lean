/-
This module defines memory-safety predicates and array input shapes.
It is in the Lemma/Input support layer.
-/

import Refine.Lemmas.Words
import Refine.Core.State

namespace Refine

def ArrayInput (w : Nat) (base n : Nat) (σ : State w) : Prop :=
  (base + n) ≤ 2 ^ w

theorem arrayInput_implies_wordFits (w base n : Nat) (σ : State w)
    (h : ArrayInput w base n σ) :
    WordFits w (base + n) :=
  h

end Refine
