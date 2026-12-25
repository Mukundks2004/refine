/-
This module defines the parameteric operation cost model.
It is in the Core model layer. It provides unit, minimal, and log-cost instances.
-/

import Refine.Core.Ops
import Mathlib.Data.Nat.Bits

namespace Refine

def wordLength (x : Nat) : Nat :=
  max 1 x.size

structure CostModel (w : Nat) where
  allowed : BinOp → Bool
  binCost : BinOp → Nat → Nat → Nat
  constCost : Nat → Nat
  getCost : Nat → Nat
  setCost : Nat → Nat
  loadCost : Nat → Nat → Nat
  storeCost : Nat → Nat → Nat
  branchCost : Nat
  callCost : Nat → Nat

def baseModel (w : Nat) : CostModel w := {
  allowed := fun _ => true
  binCost := fun _ _ _ => 1
  constCost := fun _ => 1
  getCost := fun _ => 1
  setCost := fun _ => 1
  loadCost := fun _ _ => 1
  storeCost := fun _ _ => 1
  branchCost := 1
  callCost := fun _ => 1
}

def minimalModel (w : Nat) : CostModel w := {
  allowed := fun op =>
    match op with
    | .add | .sub | .mul | .ltU | .eq => true
    | _ => false
  binCost := fun _ _ _ => 1
  constCost := fun _ => 1
  getCost := fun _ => 1
  setCost := fun _ => 1
  loadCost := fun _ _ => 1
  storeCost := fun _ _ => 1
  branchCost := 1
  callCost := fun _ => 1
}

def logCostModel (w : Nat) : CostModel w := {
  allowed := fun _ => true
  binCost := fun op a b =>
    let ℓa := wordLength a
    let ℓb := wordLength b
    match op with
    | .add | .sub | .and | .or | .xor | .eq | .ne
    | .ltU | .ltS | .leU | .leS | .gtU | .gtS | .geU | .geS =>
      ℓa + ℓb
    | .mul | .divU | .remU | .divS | .remS => ℓa * ℓb
    | .shl | .shrU | .shrS => ℓa + ℓb
  constCost := fun c => wordLength c
  getCost := fun v => wordLength v
  setCost := fun v => wordLength v
  loadCost := fun addr value => wordLength addr + wordLength value
  storeCost := fun addr value => wordLength addr + wordLength value
  branchCost := 1
  callCost := fun argc => wordLength argc
}

end Refine
