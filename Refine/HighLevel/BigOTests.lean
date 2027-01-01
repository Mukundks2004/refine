import Refine.HighLevel.BigO
import Refine.Proofs.PrefixSum

/-! Proof clients of the optional Mathlib bridge. -/

namespace Refine.HighLevel

open Filter Asymptotics

example : ∃ summary : Nat → Nat,
    (∀ᶠ n in atTop, ∀ state, (run unitCost n [] Refine.Generated.F_feasibility_prefix_sum.program
      state).2 ≤ summary n) ∧
    IsBigO atTop (fun n => (summary n : ℝ)) (fun n : Nat => (n : ℝ)) := by
  simpa [Refine.Generated.F_feasibility_prefix_sum.growth] using
    (hasComplexity_iff_isBigO_summary _ _ _).1 Refine.Generated.F_feasibility_prefix_sum.complexity

example : Flow.HasComplexity unitCost (.atom .skip) (fun _ => 0) := by
  apply (Flow.hasComplexity_iff_isBigO_summary ..).2
  refine ⟨fun _ => 0, Eventually.of_forall fun n fuel state result h => ?_, ?_⟩
  · cases fuel <;> simp [Flow.execute] at h
    subst result
    rfl
  · exact IsBigO.of_bound' (Eventually.of_forall fun _ => le_rfl)

#print axioms nat_bound_iff_isBigO
#print axioms hasComplexity_iff_isBigO_summary
#print axioms Flow.hasComplexity_iff_isBigO_summary

end Refine.HighLevel
