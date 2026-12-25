/-
This module defines Refine's structured control-flow language.
It is in the Core model layer. The generated statements are concrete data types;
compilation and translation remain outside this skeleton.
-/

import Refine.Core.Ops

namespace Refine

abbrev Local := Nat

inductive Expr (w : Nat) where
  | const : BitVec w → Expr w
  | get : Local → Expr w
  | bin : BinOp → Expr w → Expr w → Expr w
  | load : Expr w → Expr w
  deriving Repr

mutual
  inductive Stmt (w : Nat) where
    | skip
    | trap
    | set : Local → Expr w → Stmt w
    | store : Expr w → Expr w → Stmt w
    | seq : Stmt w → Stmt w → Stmt w
    | ite : Expr w → Stmt w → Stmt w → Stmt w
    | block : Stmt w → Stmt w
    | loop : Stmt w → Stmt w
    | br : Nat → Stmt w
    | brIf : Expr w → Nat → Stmt w
    | call : Nat → List (Expr w) → Stmt w
    | callAssign : Local → Nat → List (Expr w) → Stmt w
    | ret : Option (Expr w) → Stmt w
    | throw : Nat → List (Expr w) → Stmt w
    | rethrow : Nat → Stmt w
    | tryCatch : Stmt w → List (Nat × List Local × Stmt w) → Option (Stmt w) → Stmt w
    | tryDelegate : Nat → Stmt w → Stmt w
    | resourceDecision : Local → Stmt w
    deriving Repr
end

structure Func (w : Nat) where
  params : Nat
  locals : Nat
  body : Stmt w

structure Program (w : Nat) where
  funcs : Nat → Option (Func w)

def emptyProgram (w : Nat) : Program w := ⟨fun _ => none⟩

end Refine
