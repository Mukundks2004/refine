/-
This module collects BitVec word helper lemmas.
It is a Lemma library layer file. Small proven identities are included; overflow lemmas are TODO.
-/

import Std

namespace Refine

def WordFits (w S : Nat) : Prop :=
  S ≤ 2 ^ w

theorem add_lt_of_lt (w : Nat) (a b : BitVec w)
    (h : a.toNat + b.toNat < 2 ^ w) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem sub_ok (w : Nat) (a b : BitVec w)
    (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  exact BitVec.toNat_sub_of_le h

end Refine
