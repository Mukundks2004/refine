import Refine.HighLevel.Memory

/-!
The initial bounded-loop DSL. Indices are naturals, subtraction is truncated,
and range bounds are evaluated once. This is not the full marked-Int C model.
-/

namespace Refine.HighLevel

structure Frames where
  base : Nat := 0
  callee : Nat := 0
  next : Nat := 0
  stride : Nat := 0

structure Allocations where
  next : Nat := 0
  liveSize : Nat → Option Nat := fun _ => none

structure State where
  mem : Nat → BitVec 32
  locals : Nat → BitVec 32
  indices : Nat → Int := fun _ => 0
  scalars : Nat → Int := fun _ => 0
  heap : Memory := {}
  inputIsWord : Bool := true
  frames : Frames := {}
  allocations : Allocations := {}

inductive Primitive where
  | indexConst | indexRead | indexAdd | indexSub | indexLt | conversion
  | indexMul | indexDiv | indexRem | indexEq
  | wordConst | localRead | load | wordAdd | wordLt
  | wordSub | wordMul | wordDiv | wordRem | wordBit | wordShift | wordEq | logic
  | localWrite | store | branch | rangeCheck | rangeStep
  | doubleConst | doubleAdd | doubleSub | doubleMul | doubleDiv | doubleCompare
  | allocate | deallocate
deriving Repr, DecidableEq

inductive Index where
  | const : Nat → Index
  | size : Index
  | bound : Nat → Index
  | add : Index → Index → Index
  | sub : Index → Index → Index
deriving Repr

inductive WordOp where
  | sub | mul | div | rem | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
deriving Repr, DecidableEq

inductive Word where
  | const : BitVec 32 → Word
  | local : Nat → Word
  | load : Index → Word
  | add : Word → Word → Word
  | binary : WordOp → Word → Word → Word
  | bitNot : Word → Word
deriving Repr

inductive SignedIndex where
  | const : Int → SignedIndex
  | size : SignedIndex
  | bound : Nat → SignedIndex
  | local : Nat → SignedIndex
  | word : Word → SignedIndex
  | add : SignedIndex → SignedIndex → SignedIndex
  | sub : SignedIndex → SignedIndex → SignedIndex
  | mul : SignedIndex → SignedIndex → SignedIndex
  | div : SignedIndex → SignedIndex → SignedIndex
  | rem : SignedIndex → SignedIndex → SignedIndex
  | neg : SignedIndex → SignedIndex
deriving Repr

inductive Test where
  | lt : Word → Word → Test
  | eq : Word → Word → Test
  | nonzero : Word → Test
  | not : Test → Test
  | and : Test → Test → Test
  | or : Test → Test → Test
  | indexLt : SignedIndex → SignedIndex → Test
  | indexEq : SignedIndex → SignedIndex → Test
deriving Repr

inductive ScalarTarget where
  | word : Nat → ScalarTarget
  | index : Nat → ScalarTarget
  | scalar : Nat → ScalarTarget
deriving Repr

inductive ScalarOp where
  | add | sub | mul | div | rem | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  | lt | le | gt | ge | eq | ne
deriving Repr

inductive DoubleOp where
  | add | sub | mul | div | lt | le | gt | ge | eq | ne
deriving Repr

inductive DoubleTarget where
  | binary64
  | integer : (width : Nat) → (signed marked : Bool) → DoubleTarget
deriving Repr

mutual

inductive Scalar where
  | const : Int → Scalar
  | word : Word → Scalar
  | index : SignedIndex → Scalar
  | local : Nat → Scalar
  | cast : Nat → Bool → Scalar → Scalar
  | boolean : Scalar → Scalar
  | neg : Scalar → Scalar
  | indexNeg : Scalar → Scalar
  | bitNot : Scalar → Scalar
  | not : Scalar → Scalar
  | binary : ScalarOp → Scalar → Scalar → Scalar
  | indexBinary : ScalarOp → Scalar → Scalar → Scalar
  | and : Scalar → Scalar → Scalar
  | or : Scalar → Scalar → Scalar
  | sequence : Scalar → Scalar → Scalar
  | select : Scalar → Scalar → Scalar → Scalar
  | account : List Primitive → Scalar → Scalar
  | assign : ScalarTarget → Scalar → Scalar
  | increment : ScalarTarget → Nat → Bool → Bool → Bool → Scalar
  | memoryRead : Pointer → Scalar
  | memoryWrite : Pointer → Nat → Bool → Bool → Scalar → Scalar
  | memoryIncrement : Pointer → Nat → Bool → Bool → Bool → Bool → Scalar
  | memoryModify : Pointer → ScalarOp → Nat → Bool → Bool → Bool → Nat → Bool → Scalar → Scalar
  | doubleConst : UInt64 → Scalar
  | doubleNeg : Scalar → Scalar
  | doubleTruth : Scalar → Scalar
  | doubleBinary : DoubleOp → Scalar → Scalar → Scalar
  | intToDouble : Scalar → Scalar
  | doubleToInt : (width : Nat) → (signed : Bool) → Scalar → Scalar
  | doubleMemoryWrite : Pointer → Scalar → Scalar
  | doubleMemoryModify : Pointer → DoubleOp → DoubleTarget → (post : Bool) → Scalar → Scalar
  | pointerNonzero : Pointer → Scalar
  | pointerEqual : Pointer → Pointer → Scalar
  | pointerCompare : ScalarOp → Pointer → Pointer → Scalar
  | pointerDifference : Pointer → Pointer → Int → Scalar
deriving Repr

inductive Pointer where
  | null : Pointer
  | address : Address → Pointer
  | frameAddress : (callee : Bool) → (site : Nat) → (offset : Int) → Pointer
  | allocate : Scalar → Pointer
  | read : Pointer → Pointer
  | write : Pointer → Pointer → Pointer
  | advance : Pointer → Scalar → Int → Pointer
  | increment : Pointer → Int → Bool → Pointer
  | modify : Pointer → Scalar → Int → Pointer
  | select : Scalar → Pointer → Pointer → Pointer
  | afterScalar : Scalar → Pointer → Pointer
  | afterPointer : Pointer → Pointer → Pointer
deriving Repr

end

inductive Cmd where
  | skip : Cmd
  | set : Nat → Word → Cmd
  | setIndex : Nat → SignedIndex → Cmd
  | store : Index → Word → Cmd
  | seq : Cmd → Cmd → Cmd
  | ite : Test → Cmd → Cmd → Cmd
  | forRange : Index → Index → Cmd → Cmd
  | account : List Primitive → Cmd → Cmd
  | scalarEval : Scalar → Cmd
  | scalarStore : Index → Scalar → Cmd
  | scalarIf : Scalar → Cmd → Cmd → Cmd
  | memoryCopy : Pointer → Pointer → List Int → Cmd
  | pointerEval : Pointer → Cmd
  | deallocate : Pointer → Cmd
deriving Repr

end Refine.HighLevel
