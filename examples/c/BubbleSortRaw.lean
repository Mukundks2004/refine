import Refine.Core.Semantics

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
  locals := 34
  body := .block (.seq (.seq (.seq (.set 0 (.bin .and (.get 0) (.const (BitVec.ofNat 64 4294967295)))) (.set 1 (.bin .and (.get 1) (.const (BitVec.ofNat 64 4294967295))))) (.seq (.set 2 (.const 0)) (.set 3 (.const 0)))) (.seq (.seq (.set 4 (.const 0)) (.set 5 (.const 0))) (.seq (.set 6 (.const 0)) (.seq (.block (.seq (.seq (.set 7 (.get 1)) (.seq (.set 8 (.const (BitVec.ofNat 64 2))) (.set 9 (.bin .ltU (.get 7) (.get 8))))) (.seq (.brIf (.get 9) 0) (.seq (.loop (.seq (.seq (.seq (.set 10 (.get 0)) (.seq (.set 2 (.get 10)) (.set 11 (.const (BitVec.ofNat 64 1))))) (.seq (.set 3 (.get 11)) (.seq (.loop (.seq (.seq (.seq (.block (.seq (.seq (.seq (.seq (.set 12 (.get 2)) (.seq (.ite (.bin .gtU (.bin .add (.bin .add (.get 12) (.const 0)) (.const 4)) (.bin .shl (.load (.const 18446744073709551614)) (.const 16))) (.trap) (.skip)) (.set 13 (.bin .or (.bin .or (.bin .or (.bin .or (.const 0) (.bin .shl (.bin .and (.load (.bin .add (.get 12) (.const 0))) (.const 255)) (.const 0))) (.bin .shl (.bin .and (.load (.bin .add (.get 12) (.const 1))) (.const 255)) (.const 8))) (.bin .shl (.bin .and (.load (.bin .add (.get 12) (.const 2))) (.const 255)) (.const 16))) (.bin .shl (.bin .and (.load (.bin .add (.get 12) (.const 3))) (.const 255)) (.const 24)))))) (.seq (.seq (.set 4 (.get 13)) (.set 14 (.get 2))) (.seq (.set 15 (.const (BitVec.ofNat 64 4))) (.set 16 (.bin .and (.bin .add (.get 14) (.get 15)) (.const (BitVec.ofNat 64 4294967295))))))) (.seq (.seq (.seq (.set 5 (.get 16)) (.ite (.bin .gtU (.bin .add (.bin .add (.get 16) (.const 0)) (.const 4)) (.bin .shl (.load (.const 18446744073709551614)) (.const 16))) (.trap) (.skip))) (.seq (.set 17 (.bin .or (.bin .or (.bin .or (.bin .or (.const 0) (.bin .shl (.bin .and (.load (.bin .add (.get 16) (.const 0))) (.const 255)) (.const 0))) (.bin .shl (.bin .and (.load (.bin .add (.get 16) (.const 1))) (.const 255)) (.const 8))) (.bin .shl (.bin .and (.load (.bin .add (.get 16) (.const 2))) (.const 255)) (.const 16))) (.bin .shl (.bin .and (.load (.bin .add (.get 16) (.const 3))) (.const 255)) (.const 24)))) (.set 6 (.get 17)))) (.seq (.seq (.set 18 (.bin .leU (.get 13) (.get 17))) (.brIf (.get 18) 0)) (.seq (.set 19 (.get 2)) (.set 20 (.get 6)))))) (.seq (.seq (.seq (.ite (.bin .gtU (.bin .add (.bin .add (.get 19) (.const 0)) (.const 4)) (.bin .shl (.load (.const 18446744073709551614)) (.const 16))) (.trap) (.skip)) (.seq (.store (.bin .add (.get 19) (.const 0)) (.bin .and (.bin .shrU (.get 20) (.const 0)) (.const 255))) (.store (.bin .add (.get 19) (.const 1)) (.bin .and (.bin .shrU (.get 20) (.const 8)) (.const 255))))) (.seq (.seq (.store (.bin .add (.get 19) (.const 2)) (.bin .and (.bin .shrU (.get 20) (.const 16)) (.const 255))) (.store (.bin .add (.get 19) (.const 3)) (.bin .and (.bin .shrU (.get 20) (.const 24)) (.const 255)))) (.seq (.set 21 (.get 2)) (.set 22 (.const (BitVec.ofNat 64 4)))))) (.seq (.seq (.seq (.set 23 (.bin .and (.bin .add (.get 21) (.get 22)) (.const (BitVec.ofNat 64 4294967295)))) (.set 24 (.get 4))) (.seq (.ite (.bin .gtU (.bin .add (.bin .add (.get 23) (.const 0)) (.const 4)) (.bin .shl (.load (.const 18446744073709551614)) (.const 16))) (.trap) (.skip)) (.store (.bin .add (.get 23) (.const 0)) (.bin .and (.bin .shrU (.get 24) (.const 0)) (.const 255))))) (.seq (.seq (.store (.bin .add (.get 23) (.const 1)) (.bin .and (.bin .shrU (.get 24) (.const 8)) (.const 255))) (.store (.bin .add (.get 23) (.const 2)) (.bin .and (.bin .shrU (.get 24) (.const 16)) (.const 255)))) (.seq (.store (.bin .add (.get 23) (.const 3)) (.bin .and (.bin .shrU (.get 24) (.const 24)) (.const 255))) (.skip))))))) (.set 25 (.get 5))) (.seq (.set 2 (.get 25)) (.seq (.set 26 (.get 1)) (.set 27 (.get 3))))) (.seq (.seq (.set 28 (.const (BitVec.ofNat 64 1))) (.seq (.set 29 (.bin .and (.bin .add (.get 27) (.get 28)) (.const (BitVec.ofNat 64 4294967295)))) (.set 3 (.get 29)))) (.seq (.set 30 (.bin .ne (.get 26) (.get 29))) (.seq (.brIf (.get 30) 0) (.skip)))))) (.set 31 (.get 1))))) (.seq (.seq (.set 32 (.const (BitVec.ofNat 64 4294967295))) (.seq (.set 33 (.bin .and (.bin .add (.get 31) (.get 32)) (.const (BitVec.ofNat 64 4294967295)))) (.set 1 (.get 33)))) (.seq (.seq (.set 34 (.const (BitVec.ofNat 64 1))) (.set 35 (.bin .gtU (.get 33) (.get 34)))) (.seq (.brIf (.get 35) 0) (.skip)))))) (.skip))))) (.ret none)))))
}

def initializeModule : Stmt 64 := .ite (.bin .eq (.load (.const 18446744073709551613)) (.const 0)) (.seq (.call 1 []) (.store (.const 18446744073709551613) (.const 1))) (.skip)

def translatedFunction : Func 64 := {
  params := 2
  locals := 0
  body := .seq (initializeModule) (.seq (.call 2 [.get 0, .get 1]) (.ret none))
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

def translatedResultCount : Nat := 0

def translatedResultTail (state : State 64) : List (BitVec 64) := []

-- Proof template (unfinished):
-- 1. Add `import Mathlib.Analysis.Asymptotics.Basic` at the top of this file.
-- 2. Remove the `/-` and `-/` lines surrounding the template.
-- 3. Replace each `sorry` with your own definition or proof.
-- `n` is an input-size measure you choose; it is not inferred automatically.
-- `sorry` admits an unfinished definition or proof, even if Lean accepts it.
/-
-- Describe which initial states are valid inputs of size n.
def inputValid (n : Nat) (initial : State 64) : Prop := by
  sorry

-- Describe what result and final state are correct for the initial input.
def outputCorrect (n : Nat) (initial : State 64)
    (result : Option (BitVec 64)) (final : State 64) : Prop := by
  sorry

-- Give a proposed upper bound for the modeled cost.
def costBound (n : Nat) : Nat := by
  sorry

-- Choose the growth function to compare against, such as n or n * log n.
def complexity (n : Nat) : ℝ := by
  sorry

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
