/-
This module defines the integer operation set and its real `BitVec` evaluation.
It is in the Core model layer. Unary and all fixed binary cases are implemented;
proof lemmas about signed behaviour and wrapping remain in Lemmas/Words.
-/

import Mathlib

namespace Refine

inductive BinOp where
  | add | sub | mul | divU | remU | divS | remS
  | and | or | xor | shl | shrU | shrS
  | eq | ne | ltU | ltS | leU | leS | gtU | gtS | geU | geS
  deriving Repr, DecidableEq

def bit (p : Prop) [Decidable p] : Bool :=
  decide p

def Bool.toBitVec (w : Nat) (b : Bool) : BitVec w :=
  if b then 1 else 0

def BinOp.eval (w : Nat) : BinOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .divU, a, b => a / b
  | .remU, a, b => a % b
  | .divS, a, b => a.sdiv b
  | .remS, a, b => a.srem b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b.toNat % w)
  | .shrU, a, b => a >>> (b.toNat % w)
  | .shrS, a, b => a.sshiftRight (b.toNat % w)
  | .eq, a, b => Bool.toBitVec w (a == b)
  | .ne, a, b => Bool.toBitVec w (a != b)
  | .ltU, a, b => Bool.toBitVec w (a.toNat < b.toNat)
  | .ltS, a, b => Bool.toBitVec w (a.toInt < b.toInt)
  | .leU, a, b => Bool.toBitVec w (a.toNat ≤ b.toNat)
  | .leS, a, b => Bool.toBitVec w (a.toInt ≤ b.toInt)
  | .gtU, a, b => Bool.toBitVec w (a.toNat > b.toNat)
  | .gtS, a, b => Bool.toBitVec w (a.toInt > b.toInt)
  | .geU, a, b => Bool.toBitVec w (a.toNat ≥ b.toNat)
  | .geS, a, b => Bool.toBitVec w (a.toInt ≥ b.toInt)

end Refine
