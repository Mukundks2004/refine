-- This file is yours. Regeneration never overwrites it.
import Refine.Workspace.LinearSearch.Generated

namespace Refine.Workspace.LinearSearch

open Refine.HighLevel

theorem complexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 43 1
  intro n hn
  simp [program, growth, refine_cost]
  omega

end Refine.Workspace.LinearSearch
