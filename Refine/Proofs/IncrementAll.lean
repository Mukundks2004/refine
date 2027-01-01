import Refine.Generated.IncrementAll

namespace Refine.Generated.F_increment_all

open Refine.HighLevel

theorem complexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 40 1
  intro n hn
  simp [program, growth, refine_cost]
  omega

end Refine.Generated.F_increment_all
