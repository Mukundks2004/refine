import Refine.Generated.PrefixSum

namespace Refine.Generated.F_feasibility_prefix_sum

open Refine.HighLevel

theorem complexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 80 1
  intro n hn
  simp [program, growth, budget, Index.upper, Index.work, Word.work, eventWork, unitCost]
  omega

end Refine.Generated.F_feasibility_prefix_sum
