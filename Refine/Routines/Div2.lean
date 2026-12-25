import Refine.Routines.Routine

/-!
# Division by two

The routine inspects bits from most to least significant using only operations
available in the minimal model. Correctness and cost proofs remain TODO.
-/

namespace Refine

def div2Step (w i : Nat) : Stmt w :=
  let bit : BitVec w := BitVec.ofNat w (2 ^ i)
  let half : BitVec w := BitVec.ofNat w (2 ^ i / 2)
  .ite (.bin .ltU (.get 1) (.const bit))
    .skip
    (.seq (.set 1 (.bin .sub (.get 1) (.const bit)))
      (.set 2 (.bin .add (.get 2) (.const half))))

def div2Func (w : Nat) : Func w := {
  params := 1
  locals := 2
  body := .seq (.set 1 (.get 0))
    (.seq (.set 2 (.const 0))
      (.seq ((List.range w).reverse.foldr
        (fun i rest => .seq (div2Step w i) rest) .skip)
        (.ret (some (.get 2)))))
}

theorem div2_correct (w : Nat) (σ : State w) :
    ∃ σ' c,
      Exec (minimalModel w) (emptyProgram w) (div2Func w).body σ
        (.returned (some (BitVec.ofNat w ((σ.locals 0).toNat / 2))) σ') c := by
  -- TODO: Prove the bit-by-bit residual and quotient invariants.
  sorry

theorem div2_cost_bound (w : Nat) :
    ∃ C C' : Nat, ∀ σ o c,
      Exec (minimalModel w) (emptyProgram w) (div2Func w).body σ o c →
      c ≤ C * w + C' := by
  -- TODO: Bound each unrolled step and sum over the word width.
  sorry

end Refine
