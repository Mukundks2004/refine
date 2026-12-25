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
  .seq (.set 2 (.get 1))
    (.seq (.set 1 (.bin .add (.get 1) (.get 0))) (.ret (some (.get 2))))

def freeStmt (w : Nat) : Stmt w :=
  .skip

theorem malloc_cost_is_constant (w : Nat) (σ : State w) (o : Outcome w) (c : Nat)
    (h : Exec (baseModel w) (emptyProgram w) (mallocStmt w) σ o c) :
    c ≤ 7 := by
  -- TODO: Invert the straight-line execution derivation.
  sorry

theorem free_is_noop (w : Nat) (σ : State w) :
    Exec (baseModel w) (emptyProgram w) (freeStmt w) σ (.normal σ) 0 := by
  exact Exec.skip σ

end Refine
