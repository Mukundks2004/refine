import Refine.HighLevel.Syntax

namespace Refine.HighLevel

inductive Primitive where
  | indexConst | indexRead | indexAdd | indexSub
  | wordConst | localRead | load | wordAdd | wordLt
  | localWrite | store | branch | rangeCheck | rangeStep
deriving Repr, DecidableEq

/-- This initial policy prices primitives by operation and input size, not operand values. -/
structure CostModel where
  charge : (inputSize : Nat) → Primitive → Nat

def unitCost : CostModel where
  charge := fun _ _ => 1

def Index.work (model : CostModel) (n : Nat) : Index → Nat
  | .const _ => model.charge n .indexConst
  | .size | .bound _ => model.charge n .indexRead
  | .add a b => a.work model n + b.work model n + model.charge n .indexAdd
  | .sub a b => a.work model n + b.work model n + model.charge n .indexSub

def Word.work (model : CostModel) (n : Nat) : Word → Nat
  | .const _ => model.charge n .wordConst
  | .local _ => model.charge n .localRead
  | .load i => i.work model n + model.charge n .load
  | .add a b => a.work model n + b.work model n + model.charge n .wordAdd

def Test.work (model : CostModel) (n : Nat) : Test → Nat
  | .lt a b => a.work model n + b.work model n + model.charge n .wordLt

end Refine.HighLevel
