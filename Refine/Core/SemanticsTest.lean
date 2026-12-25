import Refine.Core.Semantics

/-! Executable regression checks for control flow, calls, and operation restrictions. -/

namespace Refine.SemanticsTest

def observe (result : Option (Outcome 8 × Nat)) : Option (Nat × Nat × Nat) :=
  match result with
  | some (.normal σ, c) => some ((σ.locals 5).toNat, (σ.mem 0).toNat, c)
  | _ => none

def caller : State 8 :=
  { locals := fun i => if i = 5 then 7 else 0, mem := fun _ => 0 }

def callee : Func 8 :=
  { params := 1, locals := 0,
    body := .seq (.store (.const 0) (.get 5)) (.ret none) }

def program : Program 8 :=
  { funcs := fun i => if i = 0 then some callee else none }

#guard observe (run (baseModel 8) program 10 (.call 0 [.const 9]) caller) =
  some (7, 0, 5)

#guard (run (baseModel 8) program 10 (.call 1 []) caller).isNone
#guard (run (baseModel 8) program 10 (.call 0 []) caller).isNone

def returningCallee : Func 8 :=
  { params := 1, locals := 0,
    body := .seq (.store (.const 0) (.get 0)) (.ret (some (.get 0))) }

def returningProgram : Program 8 :=
  { funcs := fun i => if i = 0 then some returningCallee else some callee }

#guard observe (run (baseModel 8) returningProgram 10 (.callAssign 5 0 [.const 9]) caller) =
  some (9, 9, 7)
#guard (run (baseModel 8) returningProgram 10 (.callAssign 5 1 [.const 9]) caller).isNone

def exitLoop : Stmt 8 :=
  .block (.loop (.seq (.set 5 (.const 8)) (.br 1)))

#guard observe (run (baseModel 8) program 10 exitLoop caller) = some (8, 0, 3)

def continueLoop : Stmt 8 :=
  .block (.loop (.ite (.bin .ltU (.get 5) (.const 9))
    (.seq (.set 5 (.bin .add (.get 5) (.const 1))) (.br 0))
    (.br 1)))

#guard (observe (run (baseModel 8) program 50 continueLoop caller)).map Prod.fst =
  some 9

#guard (run (minimalModel 8) program 10
  (.set 0 (.bin .divU (.const 4) (.const 2))) caller).isNone

def observeTrap (result : Option (Outcome 8 × Nat)) : Option (Nat × Nat) :=
  match result with
  | some (.trapped σ, _) => some ((σ.locals 5).toNat, (σ.mem 0).toNat)
  | _ => none

def trappingCallee : Func 8 :=
  { params := 1, locals := 0,
    body := .seq (.store (.const 0) (.get 0)) .trap }

def trappingProgram : Program 8 :=
  { funcs := fun i => if i = 0 then some trappingCallee else none }

#guard observeTrap (run (baseModel 8) program 10 .trap caller) == some (7, 0)
#guard (run (baseModel 8) program 0 .trap caller).isNone
#guard observeTrap (run (baseModel 8) trappingProgram 20
  (.seq (.call 0 [.const 9]) (.store (.const 0) (.const 10))) caller) == some (7, 9)
#guard observeTrap (run (baseModel 8) trappingProgram 20
  (.block (.loop (.callAssign 5 0 [.const 9]))) caller) == some (7, 9)

example : Exec (baseModel 8) program .trap caller (.trapped caller) 0 :=
  .trap caller

end Refine.SemanticsTest
