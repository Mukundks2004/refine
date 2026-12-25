import Refine.Routines.Div2
import Refine.Routines.Alloc

/-! Executable checks for minimal-model division and bump allocation. -/

namespace Refine.RoutineTest

def div2Result (x : Nat) : Option Nat :=
  let σ : State 8 := { locals := fun i => if i = 0 then BitVec.ofNat 8 x else 0
                       mem := fun _ => 0 }
  match run (minimalModel 8) (emptyProgram 8) 100 (div2Func 8).body σ with
  | some (.returned (some v) _, _) => some v.toNat
  | _ => none

#guard (List.range 256).all (fun n => div2Result n == some (n / 2))

def allocResult : Option (Nat × Nat) :=
  let σ : State 8 := { locals := fun i => if i = 0 then 3 else if i = 1 then 20 else 0
                       mem := fun _ => 0 }
  match run (baseModel 8) (emptyProgram 8) 10 (mallocStmt 8) σ with
  | some (.returned (some v) σ', _) => some (v.toNat, (σ'.locals 1).toNat)
  | _ => none

#guard allocResult == some (20, 23)

end Refine.RoutineTest
