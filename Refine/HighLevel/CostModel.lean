import Refine.HighLevel.Syntax

namespace Refine.HighLevel

/-- This initial policy prices primitives by operation and input size, not operand values. -/
structure CostModel where
  charge : (inputSize : Nat) → Primitive → Nat

def unitCost : CostModel where
  charge := fun _ _ => 1

def eventWork (model : CostModel) (n : Nat) : List Primitive → Nat
  | [] => 0
  | op :: rest => model.charge n op + eventWork model n rest

def Index.work (model : CostModel) (n : Nat) : Index → Nat
  | .const _ => model.charge n .indexConst
  | .size | .bound _ => model.charge n .indexRead
  | .add a b => a.work model n + b.work model n + model.charge n .indexAdd
  | .sub a b => a.work model n + b.work model n + model.charge n .indexSub

def WordOp.primitive : WordOp → Primitive
  | .sub => .wordSub
  | .mul => .wordMul
  | .div => .wordDiv
  | .rem => .wordRem
  | .bitAnd | .bitOr | .bitXor => .wordBit
  | .shiftLeft | .shiftRight => .wordShift

def Word.work (model : CostModel) (n : Nat) : Word → Nat
  | .const _ => model.charge n .wordConst
  | .local _ => model.charge n .localRead
  | .load i => i.work model n + model.charge n .load
  | .add a b => a.work model n + b.work model n + model.charge n .wordAdd
  | .binary op a b => a.work model n + b.work model n + model.charge n op.primitive
  | .bitNot a => a.work model n + model.charge n .wordBit

def SignedIndex.work (model : CostModel) (n : Nat) : SignedIndex → Nat
  | .const _ => model.charge n .indexConst
  | .size | .bound _ | .local _ => model.charge n .indexRead
  | .word a => a.work model n + model.charge n .conversion
  | .add a b => a.work model n + b.work model n + model.charge n .indexAdd
  | .sub a b => a.work model n + b.work model n + model.charge n .indexSub
  | .mul a b => a.work model n + b.work model n + model.charge n .indexMul
  | .div a b => a.work model n + b.work model n + model.charge n .indexDiv
  | .rem a b => a.work model n + b.work model n + model.charge n .indexRem
  | .neg a => a.work model n + model.charge n .indexSub

def Test.work (model : CostModel) (n : Nat) : Test → Nat
  | .lt a b => a.work model n + b.work model n + model.charge n .wordLt
  | .eq a b => a.work model n + b.work model n + model.charge n .wordEq
  | .nonzero a => a.work model n + model.charge n .logic
  | .not a => a.work model n + model.charge n .logic
  | .and a b | .or a b => a.work model n + b.work model n + model.charge n .logic
  | .indexLt a b => a.work model n + b.work model n + model.charge n .indexLt
  | .indexEq a b => a.work model n + b.work model n + model.charge n .indexEq

def ScalarOp.primitive : ScalarOp → Primitive
  | .add => .wordAdd
  | .sub => .wordSub
  | .mul => .wordMul
  | .div => .wordDiv
  | .rem => .wordRem
  | .bitAnd | .bitOr | .bitXor => .wordBit
  | .shiftLeft | .shiftRight => .wordShift
  | .lt | .le | .gt | .ge => .wordLt
  | .eq | .ne => .wordEq

def ScalarOp.indexPrimitive : ScalarOp → Primitive
  | .add => .indexAdd
  | .sub => .indexSub
  | .mul => .indexMul
  | .div => .indexDiv
  | .rem => .indexRem
  | .lt | .le | .gt | .ge => .indexLt
  | .eq | .ne => .indexEq
  | .bitAnd | .bitOr | .bitXor => .wordBit
  | .shiftLeft | .shiftRight => .wordShift

def Scalar.work (model : CostModel) (n : Nat) : Scalar → Nat
  | .const _ => model.charge n .wordConst
  | .word a => a.work model n
  | .index a => a.work model n
  | .local _ => model.charge n .localRead
  | .cast _ _ a => a.work model n + model.charge n .conversion
  | .boolean a | .not a => a.work model n + model.charge n .logic
  | .neg a => a.work model n + model.charge n .wordSub
  | .indexNeg a => a.work model n + model.charge n .indexSub
  | .bitNot a => a.work model n + model.charge n .wordBit
  | .binary op a b => a.work model n + b.work model n + model.charge n op.primitive
  | .indexBinary op a b => a.work model n + b.work model n + model.charge n op.indexPrimitive
  | .and a b | .or a b => a.work model n + b.work model n + model.charge n .logic
  | .sequence a b => a.work model n + b.work model n
  | .select test yes no =>
    test.work model n + model.charge n .branch + max (yes.work model n) (no.work model n)
  | .account events a => eventWork model n events + a.work model n
  | .assign _ a => a.work model n + model.charge n .localWrite
  | .increment _ width _ decrease _ =>
    (if width = 0 then
      model.charge n .indexRead + model.charge n .indexConst +
        model.charge n (if decrease then .indexSub else .indexAdd)
    else model.charge n .localRead + model.charge n .wordConst +
      model.charge n (if decrease then .wordSub else .wordAdd)) +
      model.charge n .conversion + model.charge n .localWrite

end Refine.HighLevel
