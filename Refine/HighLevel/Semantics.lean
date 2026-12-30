import Refine.HighLevel.CostModel

namespace Refine.HighLevel

def Index.eval (n : Nat) (env : List Nat) : Index → Nat
  | .const k => k
  | .size => n
  | .bound k => env[k]?.getD 0
  | .add a b => a.eval n env + b.eval n env
  | .sub a b => a.eval n env - b.eval n env

def Word.eval (n : Nat) (env : List Nat) (s : State) : Word → BitVec 32
  | .const v => v
  | .local k => s.locals k
  | .load i => s.mem (i.eval n env)
  | .add a b => a.eval n env s + b.eval n env s

def Test.eval (n : Nat) (env : List Nat) (s : State) : Test → Bool
  | .lt a b => a.eval n env s < b.eval n env s

def runRange (checkCost stepCost : Nat) (step : Nat → State → State × Nat)
    (start : Nat) : Nat → State → State × Nat
  | 0, s => (s, checkCost)
  | count + 1, s =>
    let first := step start s
    let rest := runRange checkCost stepCost step (start + 1) count first.1
    (rest.1, first.2 + rest.2 + checkCost + stepCost)

def run (model : CostModel) (n : Nat) (env : List Nat) : Cmd → State → State × Nat
  | .skip, s => (s, 0)
  | .set k v, s =>
    ({ s with locals := fun j => if j = k then v.eval n env s else s.locals j },
      v.work model n + model.charge n .localWrite)
  | .store i v, s =>
    ({ s with mem := fun j =>
        if j = i.eval n env then v.eval n env s else s.mem j },
      i.work model n + v.work model n + model.charge n .store)
  | .seq a b, s =>
    let first := run model n env a s
    let rest := run model n env b first.1
    (rest.1, first.2 + rest.2)
  | .ite test yes no, s =>
    let chosen :=
      if test.eval n env s then run model n env yes s else run model n env no s
    (chosen.1, test.work model n + model.charge n .branch + chosen.2)
  | .forRange lo hi body, s =>
    let first := lo.eval n env
    let stop := hi.eval n env
    let result := runRange (model.charge n .rangeCheck) (model.charge n .rangeStep)
      (fun i => run model n (i :: env) body) first (stop - first) s
    (result.1, lo.work model n + hi.work model n + result.2)
  | .account events body, s =>
    let result := run model n env body s
    (result.1, eventWork model n events + result.2)

end Refine.HighLevel
