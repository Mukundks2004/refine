import Refine.HighLevel.Flow
import Refine.HighLevel.NatBigO

/-! The optional bridge from Refine's execution bounds to Mathlib asymptotics. -/

namespace Refine.HighLevel

open Filter Asymptotics

private theorem uniform_bound_iff_isBigO_summary (observes : Nat → Nat → Prop)
    (growth : Nat → Nat) :
    (∃ c t : Nat, ∀ n, t ≤ n → ∀ w, observes n w → w ≤ growth n * c) ↔
      ∃ summary : Nat → Nat,
        (∀ᶠ n in atTop, ∀ w, observes n w → w ≤ summary n) ∧
        IsBigO atTop (fun n => (summary n : ℝ)) (fun n => (growth n : ℝ)) := by
  constructor
  · rintro ⟨c, t, h⟩
    refine ⟨fun n => growth n * c, eventually_atTop.2 ⟨t, h⟩, ?_⟩
    exact (nat_bound_iff_isBigO _ _).1 ⟨c, 0, fun _ _ => le_rfl⟩
  · rintro ⟨summary, hsummary, hgrowth⟩
    obtain ⟨t₁, h₁⟩ := eventually_atTop.1 hsummary
    obtain ⟨c, t₂, h₂⟩ := (nat_bound_iff_isBigO _ _).2 hgrowth
    exact ⟨c, max t₁ t₂, fun n hn w hw =>
      (h₁ n ((le_max_left _ _).trans hn) w hw).trans (h₂ n ((le_max_right _ _).trans hn))⟩

theorem hasComplexity_iff_isBigO_summary (model : CostModel) (program : Cmd)
    (growth : Nat → Nat) :
    HasComplexity model program growth ↔ ∃ summary : Nat → Nat,
      (∀ᶠ n in atTop, ∀ state, (run model n [] program state).2 ≤ summary n) ∧
      IsBigO atTop (fun n => (summary n : ℝ)) (fun n => (growth n : ℝ)) := by
  have pointwise (n bound : Nat) :
      (∀ w, (∃ state, (run model n [] program state).2 = w) → w ≤ bound) ↔
        (∀ state, (run model n [] program state).2 ≤ bound) := by
    constructor
    · exact fun h state => h _ ⟨state, rfl⟩
    · rintro h _ ⟨state, rfl⟩
      exact h state
  simpa only [HasComplexity, pointwise] using uniform_bound_iff_isBigO_summary
    (fun n w => ∃ state, (run model n [] program state).2 = w) growth

theorem Flow.hasComplexity_iff_isBigO_summary (model : CostModel) (program : Flow)
    (growth : Nat → Nat) :
    Flow.HasComplexity model program growth ↔ ∃ summary : Nat → Nat,
      (∀ᶠ n in atTop, ∀ fuel state result, execute model n [] fuel program state = some result →
        result.cost ≤ summary n) ∧
      IsBigO atTop (fun n => (summary n : ℝ)) (fun n => (growth n : ℝ)) := by
  have pointwise (n bound : Nat) :
      (∀ w, (∃ fuel state result, execute model n [] fuel program state = some result ∧
        result.cost = w) → w ≤ bound) ↔
      (∀ fuel state result, execute model n [] fuel program state = some result →
        result.cost ≤ bound) := by
    constructor
    · intro h fuel state result he
      exact h _ ⟨fuel, state, result, he, rfl⟩
    · rintro h _ ⟨fuel, state, result, he, rfl⟩
      exact h fuel state result he
  simpa only [Flow.HasComplexity, pointwise] using uniform_bound_iff_isBigO_summary
    (fun n w => ∃ fuel state result, execute model n [] fuel program state = some result ∧
      result.cost = w) growth

end Refine.HighLevel
