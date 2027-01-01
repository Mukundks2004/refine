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

def DoubleOp.primitive : DoubleOp → Primitive
  | .add => .doubleAdd
  | .sub => .doubleSub
  | .mul => .doubleMul
  | .div => .doubleDiv
  | _ => .doubleCompare

mutual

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
  | .memoryRead address => address.work model n + model.charge n .load
  | .memoryWrite address _ _ _ value =>
    address.work model n + value.work model n + model.charge n .store
  | .memoryIncrement address width _ marked decrease _ =>
    address.work model n + model.charge n .load + model.charge n .store +
      model.charge n (if marked then (if decrease then .indexSub else .indexAdd)
        else (if decrease then .wordSub else .wordAdd)) +
      model.charge n (if width = 0 then .indexConst else .wordConst) +
      model.charge n .conversion
  | .memoryModify address op _ _ _ marked _ _ value =>
    address.work model n + model.charge n .load + value.work model n +
      model.charge n (if marked then op.indexPrimitive else op.primitive) +
      model.charge n .conversion + model.charge n .store
  | .doubleConst _ => model.charge n .doubleConst
  | .doubleNeg a => a.work model n + model.charge n .doubleSub
  | .doubleTruth a => a.work model n + model.charge n .doubleCompare
  | .doubleBinary op a b => a.work model n + b.work model n + model.charge n op.primitive
  | .intToDouble a | .doubleToInt _ _ a => a.work model n + model.charge n .conversion
  | .doubleMemoryWrite address value =>
    address.work model n + value.work model n + model.charge n .store
  | .doubleMemoryModify address op format _ value =>
    address.work model n + model.charge n .load + value.work model n +
      model.charge n op.primitive + model.charge n .store +
      (match format with | .binary64 => 0 | .integer .. => 2 * model.charge n .conversion)
  | .pointerNonzero pointer => pointer.work model n + model.charge n .logic
  | .pointerEqual left right =>
    left.work model n + right.work model n + model.charge n .wordEq
  | .pointerCompare _ left right =>
    left.work model n + right.work model n + model.charge n .indexLt
  | .pointerDifference left right _ =>
    left.work model n + right.work model n + model.charge n .indexSub

def Pointer.work (model : CostModel) (n : Nat) : Pointer → Nat
  | .null | .address _ | .frameAddress .. => model.charge n .indexConst
  | .allocate size => size.work model n + model.charge n .allocate
  | .read address => address.work model n + model.charge n .load
  | .write address value =>
    address.work model n + value.work model n + model.charge n .store
  | .advance address offset _ =>
    address.work model n + offset.work model n + model.charge n .indexAdd
  | .increment address _ _ =>
    address.work model n + model.charge n .load + model.charge n .indexAdd +
      model.charge n .store
  | .modify address offset _ =>
    address.work model n + offset.work model n + model.charge n .load +
      model.charge n .indexAdd + model.charge n .store
  | .select test yes no =>
    test.work model n + model.charge n .branch + max (yes.work model n) (no.work model n)
  | .afterScalar left right => left.work model n + right.work model n
  | .afterPointer left right => left.work model n + right.work model n

end

end Refine.HighLevel
