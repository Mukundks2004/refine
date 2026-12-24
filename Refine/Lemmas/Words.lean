/-
This module collects BitVec word helper lemmas.
It is a Lemma library layer file. Small proven identities are included; overflow lemmas are TODO.
-/

import Mathlib

namespace Refine

def WordFits (w S : Nat) : Prop :=
  S ≤ 2 ^ w

theorem add_lt_of_lt (w : Nat) (a b : BitVec w)
    (h : a.toNat + b.toNat < 2 ^ w) :
    (a + b).toNat = a.toNat + b.toNat := by
  -- TODO: Prove using BitVec.toNat_add and the no-overflow hypothesis.
  sorry

theorem sub_ok (w : Nat) (a b : BitVec w)
    (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  -- TODO: Prove using BitVec subtraction unsigned bounds.
  sorry

end Refine
