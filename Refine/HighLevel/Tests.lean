import Refine.HighLevel.Examples
import Refine.HighLevel
import Refine.Experiments.Feasibility

namespace Refine.HighLevel.Tests

open Examples

def localRoundTrip : Cmd :=
  .seq (.set 0 (.const 3))
    (.store (.const 0) (.add (.local 0) (.const 1)))

def emptyRange : Cmd :=
  .forRange (.const 2) (.const 1) (.store (.const 0) (.const 9))

def nestedRanges : Cmd :=
  .forRange (.const 1) (.const 3)
    (.forRange (.const 0) (.bound 0)
      (.store (.add (.bound 0) (.bound 1)) (.const 7)))

def branch (left right : BitVec 32) : Cmd :=
  .ite (.lt (.const left) (.const right))
    (.store (.const 0) (.const 9)) .skip

def copyFirst : Cmd := .store (.const 1) (.load (.const 0))

-- A test-only policy verifies that operation/size pricing is not baked into syntax.
def loadPriced : CostModel where
  charge := fun n op => if op = .load then n + 1 else 1

#guard observe localRoundTrip [0] == ([4], 7)
#guard observe emptyRange [0] == ([0], 3)
#guard (observe nestedRanges [0, 0, 0, 0]).1 == [0, 7, 7, 7]
#guard observe (branch 0 1) [0] == ([9], 7)
#guard observe (branch 1 0) [0] == ([0], 4)
#guard (run unitCost 2 [] copyFirst (inputState [9, 0])).2 == 4
#guard (run loadPriced 2 [] copyFirst (inputState [9, 0])).2 == 6
#guard (run loadPriced 5 [] copyFirst (inputState [9, 0])).2 == 9
#guard ((run loadPriced 5 [] copyFirst (inputState [9, 0])).1.mem 1).toNat == 9
#guard Test.work unitCost 0 (.nonzero (.const 3)) == 2
#guard Test.work unitCost 0 (.and (.nonzero (.const 0)) (.nonzero (.const 1))) == 5

def zeroState : State := { mem := fun _ => 0, locals := fun _ => 0 }

def memoryExample : Cmd :=
  .seq (.scalarEval (.memoryWrite (.address ⟨1, 0⟩) 0 true true (.const (-7))))
    (.seq (.pointerEval (.write (.address ⟨1, 8⟩) (.address ⟨0, 0⟩)))
      (.seq (.memoryCopy (.address ⟨2, 0⟩) (.address ⟨1, 0⟩) [0, 8])
        (.scalarEval (.memoryWrite (.read (.address ⟨2, 8⟩)) 32 false false
          (.memoryRead (.address ⟨2, 0⟩))))))

#guard ((run unitCost 0 [] memoryExample zeroState).1.heap.read ⟨2, 0⟩) ==
  .index (-7)
#guard ((run unitCost 0 [] memoryExample zeroState).1.heap.read ⟨2, 8⟩) ==
  .pointer (some ⟨0, 0⟩)
#guard ((run unitCost 0 [] memoryExample zeroState).1.mem 0).toNat == 4294967289
#guard ((Scalar.memoryRead (.address ⟨3, 0⟩)).eval 0 []
  (zeroState.writeMemory ⟨3, 0⟩ (.index (2 ^ 100)))).2 == 2 ^ 100
#guard (run unitCost 0 [] memoryExample zeroState).2 ==
  budget unitCost 0 [] memoryExample

#guard (Flow.execute unitCost 0 [] 0 (.atom .skip) zeroState).isNone
#guard (Flow.execute unitCost 0 [] 20
  (.loop false none (.atom .skip) (.atom .skip)) zeroState).isNone

def callExample : Flow :=
  .seq (.call (.seq (.atom (.set 0 (.const 7)))
    (.seq .returnFlow (.atom (.set 0 (.const 9))))))
    (.atom (.set 1 (.local 0)))

#guard ((Flow.execute unitCost 0 [] 20 callExample zeroState).map
  (fun r => (r.state.locals 1).toNat)) == some 7
#guard ((Flow.execute unitCost 0 [] 20 callExample zeroState).map
  (fun r => r.cost)) == some 6
#guard (Flow.execute unitCost 0 [] 4 (.call .breakFlow) zeroState).isNone
#guard ((Flow.execute unitCost 0 [] 20
  (.callLazy fun _ => .seq (.atom (.set 0 (.const 7))) .returnFlow) zeroState).map
  (fun r => (r.state.locals 0).toNat)) == some 7
#guard (Flow.execute unitCost 0 [] 4 (.callLazy fun _ => .breakFlow) zeroState).isNone

example (n : Nat) :
    Flow.CostBound unitCost n [] [] (.callLazy fun _ => .returnFlow)
      (unitCost.charge n .branch + unitCost.charge n .branch) := by
  exact .callLazy .returnFlow

example (n : Nat) :
    ∀ fuel state result, 0 ≤ state.indices 0 →
      Flow.execute unitCost n [] fuel
        (.loop false (some (.index (.local 0)))
          (.atom (.setIndex 0 (.sub (.local 0) (.const 1)))) (.atom .skip)) state = some result →
      result.cost ≤ (state.indices 0).toNat * 20 + 20 := by
  have h := Flow.loop_cost_le unitCost n [] (.index (.local 0))
    (.atom (.setIndex 0 (.sub (.local 0) (.const 1)))) (.atom .skip)
    (fun s => 0 ≤ s.indices 0) (fun s => (s.indices 0).toNat) 10 0
    (by
      intro fuel state result hinv ht hexec
      cases fuel with
      | zero => simp [Flow.execute] at hexec
      | succ fuel =>
        simp [Flow.execute, run] at hexec
        subst result
        simp [SignedIndex.work, unitCost])
    (by
      intro fuel state iteration next hinv ht hi hs
      cases fuel with
      | zero => simp [Flow.execute] at hi
      | succ fuel =>
        simp [Flow.execute, run] at hi hs
        subst iteration
        subst next
        simp only [Scalar.eval, SignedIndex.eval, ne_eq] at ht
        simp only [Scalar.eval, SignedIndex.eval]
        simp_all
        omega)
  intro fuel state result hinv hexec
  have cost := h fuel state result hinv hexec
  simp [Scalar.work, SignedIndex.work, unitCost] at cost
  omega

example (n : Nat) :
    ∀ fuel state result,
      Flow.execute unitCost n [] fuel
        (.loop false (some (.const 1)) .breakFlow (.atom .skip)) state = some result →
      result.cost ≤ 10 := by
  have h := Flow.loop_control_cost_le unitCost n [] (.const 1)
    .breakFlow (.atom .skip) (fun _ => True) (fun _ => 0) 1 0
    (by
      intro fuel state result _ _ hexec
      cases fuel with
      | zero => simp [Flow.execute] at hexec
      | succ fuel =>
        simp [Flow.execute] at hexec
        subst result
        simp [unitCost])
    (by
      intro fuel state iteration next _ _ hi hc hs
      cases fuel with
      | zero => simp [Flow.execute] at hi
      | succ fuel =>
        simp [Flow.execute] at hi
        subst iteration
        simp at hc)
  intro fuel state result hexec
  have cost := h fuel state result trivial hexec
  simp [Scalar.work, unitCost] at cost
  omega

example (n : Nat) :
    ∀ fuel state result,
      Flow.execute unitCost n [] fuel
        (.loop false none .breakFlow (.atom .skip)) state = some result →
      result.cost ≤ 10 := by
  have h := Flow.loop_unconditional_cost_le unitCost n []
    .breakFlow (.atom .skip) (fun _ => True) (fun _ => 0) 1 0
    (by
      intro fuel state result _ hexec
      cases fuel with
      | zero => simp [Flow.execute] at hexec
      | succ fuel =>
        simp [Flow.execute] at hexec
        subst result
        simp [unitCost])
    (by
      intro fuel state iteration next _ hi hc hs
      cases fuel with
      | zero => simp [Flow.execute] at hi
      | succ fuel =>
        simp [Flow.execute] at hi
        subst iteration
        simp at hc)
  intro fuel state result hexec
  have cost := h fuel state result trivial hexec
  simp [unitCost] at cost
  omega

def skippedIncrement : Scalar :=
  .and (.const 0) (.increment (.word 0) 32 false false true)

#guard ((skippedIncrement.eval 0 [] zeroState).1.locals 0).toNat == 0
#guard skippedIncrement.work unitCost 0 == 7
#guard scalarCast 8 true 255 == -1
#guard scalarCast 16 false (-1) == 65535
#guard scalarCast 64 false (-1) == 18446744073709551615
#guard scalarCast 1 false 2 == 1
#guard ((Scalar.indexBinary .add (.index .size) (.const 1)).eval
  18446744073709551616 [] zeroState).2 == 18446744073709551617

def indexPriced : CostModel where
  charge := fun _ op => if op = .indexAdd then 7 else 1

#guard Scalar.work indexPriced 0 (.indexBinary .add (.index .size) (.const 1)) == 9
#guard Scalar.work indexPriced 0 (.binary .add (.const 1) (.const 1)) == 3

private def checkAllocation : Bool :=
  let external := Address.input 1 0
  let initial := zeroState.writeMemory external (.index 7)
  let reserve : Cmd := .pointerEval (.allocate (.indexBinary .mul (.index .size) (.const 4)))
  let (reserved, work) := run unitCost (2 ^ 70) [] reserve initial
  let address := Address.allocated 0
  let written := reserved.writeMemory (address.advance 4) (.integer 32 false 42)
  let (released, releaseWork) := run unitCost 0 [] (.deallocate (.address address)) written
  let (next, nextAddress) := released.allocate 0
  decide (reserved.allocations.liveSize address.allocation = some (4 * 2 ^ 70) ∧
    reserved.readMemory (address.advance 4) = .uninitialized ∧
    work = (run unitCost 0 [] reserve initial).2 ∧
    written.readMemory (address.advance 4) = .integer 32 false 42 ∧
    releaseWork = 2 ∧ released.allocations.liveSize address.allocation = none ∧
    released.readMemory (address.advance 4) = .uninitialized ∧
    nextAddress ≠ address ∧ next.allocations.liveSize nextAddress.allocation = some 0 ∧
    next.readMemory external = .index 7)

#guard checkAllocation

example (state : State) (bytes : Nat) (site : Nat) (offset : Int) :
    let (reserved, address) := state.allocate bytes
    ((reserved.writeMemory address (.index 7)).deallocate (some address)).readMemory
      (Address.local site offset) = state.readMemory (Address.local site offset) := by
  have distinct : (Address.local site offset).allocation ≠ (state.allocate bytes).2.allocation := by
    simp [State.allocate, Address.allocated, Address.local]
    omega
  dsimp only
  rw [State.deallocate_read_other _ _ _ distinct,
    State.readMemory_writeMemory_other _ _ _ _ (fun eq => distinct (congrArg Address.allocation eq))
      (by simp [State.allocate, Address.allocated]),
    State.allocate_read_other _ _ _ distinct]

example (n : Nat) :
    Flow.BoundFrom Flow.noFunctions unitCost n []
      (.linked (fun _ => some (.atom (.setIndex 1 .size))) 4
        (.invoke 0 (.setIndex 0 .size) (.setIndex 2 .size))) (fun _ => True) 7 := by
  apply Flow.linked_cost_le
  exact Flow.BoundFrom.invoke (caps := []) rfl (by simp [EnvBound])
    (.atom (.setIndex 1 .size) (caps := []) (by simp [EnvBound]))

def checkReference : IO Unit := do
  let programs :=
    [("bubble_sort", bubbleSort, Refine.Feasibility.bubbleSort),
     ("prefix_sum", prefixSum, Refine.Feasibility.prefixSum)]
  let mut count := 0
  for values in Refine.Feasibility.comparisonInputs do
    for (name, current, reference) in programs do
      let actual := observe current values
      let expected := Refine.Feasibility.observe reference values
      unless actual == expected do
        throw (IO.userError s!"Reference mismatch for {name} on {values}: {actual} != {expected}")
      count := count + 1
  IO.println s!"Matched {count} reusable/reference executions including costs"

#print axioms Index.eval_le_upper
#print axioms runRange_cost_le
#print axioms run_cost_le_budget
#print axioms complexity_of_budget
#print axioms Flow.loop_cost_le
#print axioms Flow.loop_control_cost_le
#print axioms Flow.loop_unconditional_cost_le
#print axioms Flow.seq_cost_le
#print axioms Flow.call_cost_le
#print axioms Flow.invoke_cost_le
#print axioms Flow.recurrence_cost_le
#print axioms Flow.CostBound.sound
#print axioms Flow.CostBound.of_staticBudget
#print axioms Flow.BoundFrom.while_atom
#print axioms Flow.atom_complexity_iff
#print axioms Flow.execute_more
#print axioms Flow.execute_deterministic
#print axioms bubbleSort_complexity
#print axioms prefixSum_complexity
#eval checkReference

end Refine.HighLevel.Tests
