import Refine.HighLevel

/-! Manually encoded library clients. C-to-DSL generation is not implemented yet. -/

namespace Refine.HighLevel.Examples

def previous : Index := .sub (.bound 0) (.const 1)

def swapAdjacent : Cmd :=
  .seq (.set 0 (.load previous))
    (.seq (.store previous (.load (.bound 0)))
      (.store (.bound 0) (.local 0)))

def bubbleSort : Cmd :=
  .forRange (.const 0) (.sub .size (.const 1))
    (.forRange (.const 1) (.sub .size (.bound 0))
      (.ite (.lt (.load (.bound 0)) (.load previous)) swapAdjacent .skip))

def prefixSum : Cmd :=
  .forRange (.const 1) .size
    (.store (.bound 0) (.add (.load previous) (.load (.bound 0))))

theorem bubbleSort_complexity :
    HasComplexity unitCost bubbleSort (fun n => n ^ 2) := by
  apply complexity_of_budget unitCost bubbleSort (fun n => n ^ 2) 40 1
  intro n hn
  have hquad : n ≤ n * n := by
    simpa using Nat.mul_le_mul_left n hn
  simp [bubbleSort, swapAdjacent, previous, budget, Index.upper, Index.work,
    Word.work, Test.work, unitCost, Nat.pow_two, Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem prefixSum_complexity :
    HasComplexity unitCost prefixSum (fun n => n) := by
  apply complexity_of_budget unitCost prefixSum (fun n => n) 20 1
  intro n hn
  simp [prefixSum, previous, budget, Index.upper, Index.work, Word.work, unitCost]
  omega

def inputState (values : List (BitVec 32)) : State :=
  { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }

def observe (c : Cmd) (values : List (BitVec 32)) : List Nat × Nat :=
  let result := run unitCost values.length [] c (inputState values)
  ((List.range values.length).map (fun i => (result.1.mem i).toNat), result.2)

end Refine.HighLevel.Examples
