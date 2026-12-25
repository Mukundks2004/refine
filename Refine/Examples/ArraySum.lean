/-
This module contains the hand-written ArraySum case study.
It is in the Per-algorithm layer. Correctness and asymptotic proofs are stated as stubs.
-/

import Refine.Core.Semantics
import Refine.Input.Shapes
import Refine.Lemmas.Asymptotics

namespace Refine

def arraySumProgram (w : Nat) : Stmt w :=
  let sum : Expr w := .get 0
  let i : Expr w := .get 1
  let n : Expr w := .get 2
  let incrementI : Stmt w :=
    .set 1 (.bin .add i (.const 1))
  let addNext : Stmt w :=
    .seq
      (.set 0 (.bin .add sum (.load i)))
      incrementI
  .block (.loop (.ite (.bin .ltU i n) (.seq addNext (.br 0)) (.br 1)))

def arraySumInput (w : Nat) (n : Nat) (values : Fin n → BitVec w) : State w :=
  { locals := fun l =>
      match l with
      | 1 => 0
      | 2 => (n : BitVec w)
      | _ => 0
    mem := fun addr =>
      if h : addr.toNat < n then values ⟨addr.toNat, h⟩ else 0 }

def arraySumResult (w fuel n : Nat) (cm : CostModel w)
    (values : Fin n → BitVec w) : Option (BitVec w × Nat) :=
  match run cm (emptyProgram w) fuel (arraySumProgram w) (arraySumInput w n values) with
  | none => none
  | some (.normal σ, c) => some (σ.locals 0, c)
  | some (.returned v _, c) => some (v.getD 0, c)
  | some (.broke _ σ, c) => some (σ.locals 0, c)
  | some (.trapped _, _) => none
  | some (.thrown _ _ _, _) => none
  | some (.delegated _ _ _ _, _) => none

def sumMod (w n : Nat) (values : Fin n → BitVec w) : BitVec w :=
  (List.ofFn values).foldl (fun acc v => acc + v) 0

theorem arraySum_correct (w n : Nat) (values : Fin n → BitVec w)
    (cm : CostModel w) (hfit : WordFits w (n + 1))
    (hadd : cm.allowed .add = true) (hlt : cm.allowed .ltU = true) :
    ∃ σ c,
      Exec cm (emptyProgram w) (arraySumProgram w) (arraySumInput w n values) (.normal σ) c ∧
      σ.locals 0 = sumMod w n values := by
  -- TODO: Induct over n and prove the loop invariant sum of visited elements.
  sorry

theorem arraySum_exactBound (w : Nat) :
    ∃ C C' : Nat, ∀ n (values : Fin n → BitVec w), WordFits w (n + 1) →
      ∃ σ c,
        Exec (baseModel w) (emptyProgram w) (arraySumProgram w)
          (arraySumInput w n values) (.normal σ) c ∧ c ≤ C * n + C' := by
  -- TODO: Unroll the loop and sum the per-iteration expression costs.
  sorry

theorem arraySum_IsBigO (C C' : Nat) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : Nat => (C : ℝ) * n + C')
      (fun n : Nat => (n : ℝ)) := by
  -- TODO: Derive the asymptotic bound from the affine exact bound.
  sorry

#eval arraySumResult 8 100 3 (baseModel 8)
  (fun i => match i.val with | 0 => 3 | 1 => 1 | _ => 4)
#eval arraySumResult 64 100 3 (baseModel 64)
  (fun i => match i.val with | 0 => 3 | 1 => 1 | _ => 4)
#eval arraySumResult 8 100 3 (logCostModel 8)
  (fun i => match i.val with | 0 => 3 | 1 => 1 | _ => 4)
#eval arraySumResult 64 100 3 (logCostModel 64)
  (fun i => match i.val with | 0 => 3 | 1 => 1 | _ => 4)

end Refine
