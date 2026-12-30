import Std

/-!
The initial bounded-loop DSL. Indices are naturals, subtraction is truncated,
and range bounds are evaluated once. This is not the full marked-Int C model.
-/

namespace Refine.HighLevel

structure State where
  mem : Nat → BitVec 32
  locals : Nat → BitVec 32

inductive Primitive where
  | indexConst | indexRead | indexAdd | indexSub | indexLt | conversion
  | wordConst | localRead | load | wordAdd | wordLt
  | localWrite | store | branch | rangeCheck | rangeStep
deriving Repr, DecidableEq

inductive Index where
  | const : Nat → Index
  | size : Index
  | bound : Nat → Index
  | add : Index → Index → Index
  | sub : Index → Index → Index
deriving Repr

inductive Word where
  | const : BitVec 32 → Word
  | local : Nat → Word
  | load : Index → Word
  | add : Word → Word → Word
deriving Repr

inductive Test where
  | lt : Word → Word → Test
deriving Repr

inductive Cmd where
  | skip : Cmd
  | set : Nat → Word → Cmd
  | store : Index → Word → Cmd
  | seq : Cmd → Cmd → Cmd
  | ite : Test → Cmd → Cmd → Cmd
  | forRange : Index → Index → Cmd → Cmd
  | account : List Primitive → Cmd → Cmd
deriving Repr

end Refine.HighLevel
