module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The equivalence between natural cost bounds and Mathlib's real-valued big O. -/

public section

namespace Refine.HighLevel

open Filter Asymptotics

/-- Natural-valued eventual upper bounds use the same notion as Mathlib after casting to `ℝ`. -/
theorem nat_bound_iff_isBigO (cost growth : Nat → Nat) :
    (∃ coefficient threshold : Nat, ∀ n, threshold ≤ n → cost n ≤ growth n * coefficient) ↔
      IsBigO atTop (fun n => (cost n : ℝ)) (fun n => (growth n : ℝ)) := by
  constructor
  · rintro ⟨c, t, h⟩
    apply IsBigO.of_bound (c : ℝ)
    refine eventually_atTop.2 ⟨t, fun n hn => ?_⟩
    have hn' : (cost n : ℝ) ≤ (growth n : ℝ) * (c : ℝ) := by exact_mod_cast h n hn
    simpa [Real.norm_natCast, mul_comm] using hn'
  · intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨t, ht⟩ := eventually_atTop.1 hc
    refine ⟨Nat.ceil c, t, fun n hn => ?_⟩
    have hnc : (cost n : ℝ) ≤ c * (growth n : ℝ) := by
      simpa [Real.norm_natCast] using ht n hn
    have hle := hnc.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg (growth n)))
    have hle' : (cost n : ℝ) ≤ (growth n : ℝ) * (Nat.ceil c : ℝ) := by
      simpa [mul_comm] using hle
    exact_mod_cast hle'

end Refine.HighLevel
