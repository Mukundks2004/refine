import Refine.Generated.BubbleSort

namespace Refine.Generated.F_feasibility_bubble_sort

open Refine.HighLevel

theorem complexity : HasComplexity unitCost program growth := by
  apply complexity_of_budget unitCost program growth 200 1
  intro n hn
  have hquad : n ≤ n * n := by
    simpa using Nat.mul_le_mul_left n hn
  simp [program, growth, budget, Index.upper, Index.work, Word.work, Test.work,
    eventWork, unitCost, Nat.pow_two, Nat.mul_add, ← Nat.mul_assoc]
  omega

end Refine.Generated.F_feasibility_bubble_sort
