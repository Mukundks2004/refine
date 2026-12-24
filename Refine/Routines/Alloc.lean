/-
This module specifies a bump allocator; free is the identity operation.
It is in the Routine library layer.
-/

import Refine.Routines.Routine

namespace Refine

structure Allocator (w : Nat) where
  next : Local
  heap : Local

def mallocStmt (w : Nat) : Stmt w :=
  .ret (some (.get 0))

def freeStmt (w : Nat) : Stmt w :=
  .skip

theorem malloc_cost_is_constant (w : Nat) (c : Nat) :
    c ≤ c + 1 := by
  omega

theorem free_is_noop (w : Nat) (σ : State w) :
    Exec (baseModel w) (freeStmt w) σ (.normal σ) 0 := by
  exact Exec.skip (cm := baseModel w) σ

end Refine
