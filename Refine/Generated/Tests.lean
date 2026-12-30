import Refine.Proofs.BubbleSort
import Refine.Proofs.PrefixSum
import Refine.Proofs.IncrementAll

namespace Refine.Generated.Tests

open Refine.HighLevel

def smallInputs : Nat → List (List (BitVec 32))
  | 0 => [[]]
  | depth + 1 => [] :: (smallInputs depth).flatMap (fun tail => [0, 1, 2].map (· :: tail))

def inputs : List (List (BitVec 32)) :=
  smallInputs 4 ++
    [[5, 1, 4, 2, 8], [4294967295, 256, 1, 256], [4294967295, 1, 2],
      [4294967295, 4294967295], [0, 0, 0, 0, 0], [9, 8, 7, 6, 5, 4, 3, 2, 1]]

def cases : IO Unit := do
  for values in inputs do
    let initial : State :=
      { mem := fun i => values[i]?.getD 0, locals := fun _ => 0 }
    for (name, program) in
        [("feasibility_bubble_sort", F_feasibility_bubble_sort.program),
         ("feasibility_prefix_sum", F_feasibility_prefix_sum.program),
         ("increment_all", F_increment_all.program)] do
      let result := run unitCost values.length [] program initial
      let output := (List.range values.length).map (fun i => (result.1.mem i).toNat)
      IO.println s!"GENERATED|{name}|{values.map BitVec.toNat}|{output}|{result.2}"

#print axioms F_feasibility_bubble_sort.complexity
#print axioms F_feasibility_prefix_sum.complexity
#print axioms F_increment_all.complexity
#eval cases

end Refine.Generated.Tests
