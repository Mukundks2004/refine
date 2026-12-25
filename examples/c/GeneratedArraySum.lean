import Refine.Core.Semantics
import Mathlib.Analysis.Asymptotics.Basic

namespace Refine.Generated

def translatedFunction0 : Func 64 := {
  params := 0
  locals := 0
  body := .block (.ret none)
}

def translatedFunction1 : Func 64 := {
  params := 0
  locals := 5
  body := .block (.seq (.seq (.seq (.block (.seq (.seq (.set 0 (.const (BitVec.ofNat 64 0))) (.seq (.ite (.bin .gtU (.bin .add (.bin .add (.get 0) (.const 16777216)) (.const 4)) (.bin .shl (.load (.const 18446744073709551614)) (.const 16))) (.trap) (.skip)) (.set 1 (.bin .or (.bin .or (.bin .or (.bin .or (.const 0) (.bin .shl (.bin .and (.load (.bin .add (.get 0) (.const 16777216))) (.const 255)) (.const 0))) (.bin .shl (.bin .and (.load (.bin .add (.get 0) (.const 16777217))) (.const 255)) (.const 8))) (.bin .shl (.bin .and (.load (.bin .add (.get 0) (.const 16777218))) (.const 255)) (.const 16))) (.bin .shl (.bin .and (.load (.bin .add (.get 0) (.const 16777219))) (.const 255)) (.const 24)))))) (.seq (.seq (.set 2 (.bin .eq (.get 1) (.const 0))) (.brIf (.get 2) 0)) (.seq (.trap) (.skip))))) (.set 3 (.const (BitVec.ofNat 64 0)))) (.seq (.set 4 (.const (BitVec.ofNat 64 1))) (.seq (.ite (.bin .gtU (.bin .add (.bin .add (.get 3) (.const 16777216)) (.const 4)) (.bin .shl (.load (.const 18446744073709551614)) (.const 16))) (.trap) (.skip)) (.store (.bin .add (.get 3) (.const 16777216)) (.bin .and (.bin .shrU (.get 4) (.const 0)) (.const 255)))))) (.seq (.seq (.store (.bin .add (.get 3) (.const 16777217)) (.bin .and (.bin .shrU (.get 4) (.const 8)) (.const 255))) (.store (.bin .add (.get 3) (.const 16777218)) (.bin .and (.bin .shrU (.get 4) (.const 16)) (.const 255)))) (.seq (.store (.bin .add (.get 3) (.const 16777219)) (.bin .and (.bin .shrU (.get 4) (.const 24)) (.const 255))) (.seq (.call 0 []) (.ret none)))))
}

def translatedFunction2 : Func 64 := {
  params := 2
  locals := 16
  body := .block (.seq (.seq (.seq (.set 0 (.bin .and (.get 0) (.const (BitVec.ofNat 64 4294967295)))) (.set 1 (.bin .and (.get 1) (.const (BitVec.ofNat 64 4294967295))))) (.seq (.set 2 (.const 0)) (.set 3 (.const (BitVec.ofNat 64 0))))) (.seq (.seq (.set 2 (.get 3)) (.block (.seq (.seq (.set 4 (.get 1)) (.seq (.set 5 (.const (BitVec.ofNat 64 1))) (.set 6 (.bin .ltS (.bin .shrS (.bin .shl (.get 4) (.const 32)) (.const 32)) (.bin .shrS (.bin .shl (.get 5) (.const 32)) (.const 32)))))) (.seq (.brIf (.get 6) 0) (.seq (.loop (.seq (.seq (.seq (.seq (.set 7 (.get 0)) (.ite (.bin .gtU (.bin .add (.bin .add (.get 7) (.const 0)) (.const 4)) (.bin .shl (.load (.const 18446744073709551614)) (.const 16))) (.trap) (.skip))) (.seq (.set 8 (.bin .or (.bin .or (.bin .or (.bin .or (.const 0) (.bin .shl (.bin .and (.load (.bin .add (.get 7) (.const 0))) (.const 255)) (.const 0))) (.bin .shl (.bin .and (.load (.bin .add (.get 7) (.const 1))) (.const 255)) (.const 8))) (.bin .shl (.bin .and (.load (.bin .add (.get 7) (.const 2))) (.const 255)) (.const 16))) (.bin .shl (.bin .and (.load (.bin .add (.get 7) (.const 3))) (.const 255)) (.const 24)))) (.set 9 (.get 2)))) (.seq (.seq (.set 10 (.bin .and (.bin .add (.get 8) (.get 9)) (.const (BitVec.ofNat 64 4294967295)))) (.set 2 (.get 10))) (.seq (.set 11 (.get 0)) (.set 12 (.const (BitVec.ofNat 64 4)))))) (.seq (.seq (.seq (.set 13 (.bin .and (.bin .add (.get 11) (.get 12)) (.const (BitVec.ofNat 64 4294967295)))) (.set 0 (.get 13))) (.seq (.set 14 (.get 1)) (.set 15 (.const (BitVec.ofNat 64 4294967295))))) (.seq (.seq (.set 16 (.bin .and (.bin .add (.get 14) (.get 15)) (.const (BitVec.ofNat 64 4294967295)))) (.set 1 (.get 16))) (.seq (.brIf (.get 16) 0) (.skip)))))) (.skip)))))) (.seq (.set 17 (.get 2)) (.ret (some (.get 17))))))
}

def initializeModule : Stmt 64 := .ite (.bin .eq (.load (.const 18446744073709551613)) (.const 0)) (.seq (.call 1 []) (.store (.const 18446744073709551613) (.const 1))) (.skip)

def translatedFunction : Func 64 := {
  params := 2
  locals := 1
  body := .seq (initializeModule) (.seq (.callAssign 2 2 [.get 0, .get 1]) (.ret (some (.get 2))))
}

def translatedFunctions : Array (Func 64) := #[translatedFunction0, translatedFunction1, translatedFunction2]

def translatedProgram : Program 64 := {
  funcs := fun index => translatedFunctions[index]?
}

def initialMemory (base : BitVec 64 → BitVec 64) : BitVec 64 → BitVec 64 :=
  fun addr => if addr = 18446744073709551615 then 16777216 else if addr = 9223372041149743104 then 1 else if addr.toNat ≥ 9223372036854775808 ∧ addr.toNat < 9223372041149743104 then 0 else if addr = 18446744073709551613 then 0 else if addr = 18446744073709551614 then 257 else if addr.toNat ≥ 16842752 ∧ addr.toNat < 4294967296 then 0 else base addr

def functionTableSize (state : State 64) : Nat := (state.mem 9223372041149743104).toNat

def functionTableGet (state : State 64) (index : Nat) : Option (Option Nat) :=
  if index < functionTableSize state then
    let value := (state.mem (BitVec.ofNat 64 (9223372036854775808 + index))).toNat
    if value ≤ 3 then some (if value = 0 then none else some (value - 1)) else none
  else none

def functionTableSet (state : State 64) (index : Nat) (reference : Option Nat) : Option (State 64) :=
  let value := (reference.map (fun function => function + 1)).getD 0
  if index < functionTableSize state ∧ value ≤ 3 then
    some { state with mem := fun addr => if addr = BitVec.ofNat 64 (9223372036854775808 + index) then BitVec.ofNat 64 value else state.mem addr }
  else none

def translatedResultCount : Nat := 1

def translatedResultTail (state : State 64) : List (BitVec 64) := []

/- Example definitions written by hand, not generated by the translator.
   They describe only the array [3, 5, 9], not arbitrary arrays. -/
def exampleInput : State 64 :=
  { locals := fun i => if i = 0 then 16 else if i = 1 then 3 else 0
    mem := initialMemory (fun a =>
      if a = 16 then 3 else if a = 20 then 5 else if a = 24 then 9 else 0) }

def inputValid (n : Nat) (initial : State 64) : Prop :=
  n = 3 ∧ initial = exampleInput

-- This example specifies the return value, not the contents of final memory.
def outputCorrect (_n : Nat) (_initial : State 64)
    (result : Option (BitVec 64)) (_final : State 64) : Prop :=
  result = some 17

-- At n = 3 this proposes a cost bound of 420; the example run costs 419.
def costBound (n : Nat) : Nat := 140 * n

def complexity (n : Nat) : ℝ := n

/- Proof template: uncomment and prove these statements. The definitions above
   are a single-input illustration, not a specification for all arrays.

theorem translated_terminates (n : Nat) (initial : State 64)
    (hInput : inputValid n initial) :
    ∃ result final cost,
      Exec (baseModel 64) translatedProgram translatedFunction.body initial
        (.returned result final) cost := by
  sorry

theorem translated_correct (n : Nat) (initial final : State 64)
    (result : Option (BitVec 64)) (cost : Nat)
    (hInput : inputValid n initial)
    (hExec : Exec (baseModel 64) translatedProgram translatedFunction.body initial
      (.returned result final) cost) :
    outputCorrect n initial result final := by
  sorry

theorem translated_cost_bound (n : Nat) (initial final : State 64)
    (result : Option (BitVec 64)) (cost : Nat)
    (hInput : inputValid n initial)
    (hExec : Exec (baseModel 64) translatedProgram translatedFunction.body initial
      (.returned result final) cost) :
    cost ≤ costBound n := by
  sorry

theorem translated_bigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : Nat => (costBound n : ℝ)) complexity := by
  sorry
-/
end Refine.Generated
