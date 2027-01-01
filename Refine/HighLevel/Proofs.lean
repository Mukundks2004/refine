import Refine.HighLevel.Flow
import Lean.Elab.Tactic.Simp

register_simp_attr refine_cost

namespace Refine.HighLevel

namespace Flow

/-- A syntax-directed budget for code not needing a loop invariant or a function-table summary. -/
def staticBudget (model : CostModel) (n : Nat) (caps : List Nat) : Flow → Option Nat
  | .atom cmd => some (budget model n caps cmd)
  | .seq a b => do
    return (← staticBudget model n caps a) + (← staticBudget model n caps b)
  | .branch test yes no => do
    return test.work model n + model.charge n .branch +
      max (← staticBudget model n caps yes) (← staticBudget model n caps no)
  | .call body => do
    return model.charge n .branch + (← staticBudget model n caps body)
  | .callLazy body => do
    return model.charge n .branch + (← staticBudget model n caps (body ()))
  | .breakFlow | .continueFlow | .returnFlow => some (model.charge n .branch)
  | _ => none

theorem CostBound.of_staticBudget {model n env caps program cost}
    (henv : EnvBound env caps) (hc : staticBudget model n caps program = some cost) :
    CostBound model n env caps program cost := by
  cases program with
  | atom cmd =>
    cases hc
    exact .atom cmd henv
  | seq a b =>
    cases ea : staticBudget model n caps a <;>
      cases eb : staticBudget model n caps b <;> simp [staticBudget, ea, eb] at hc
    subst cost
    exact .seq (of_staticBudget henv ea) (of_staticBudget henv eb)
  | branch test yes no =>
    cases ey : staticBudget model n caps yes <;>
      cases en : staticBudget model n caps no <;> simp [staticBudget, ey, en] at hc
    subst cost
    exact .branch test (of_staticBudget henv ey) (of_staticBudget henv en)
  | call body =>
    cases e : staticBudget model n caps body <;> simp [staticBudget, e] at hc
    subst cost
    exact .call (of_staticBudget henv e)
  | callLazy body =>
    cases e : staticBudget model n caps (body ()) <;> simp [staticBudget, e] at hc
    subst cost
    exact .callLazy (of_staticBudget henv e)
  | breakFlow => cases hc; exact .breakFlow
  | continueFlow => cases hc; exact .continueFlow
  | returnFlow => cases hc; exact .returnFlow
  | _ => simp [staticBudget] at hc
termination_by structural program

theorem complexity_of_staticBudget {model program growth} (summary : Nat → Nat)
    (coefficient threshold : Nat)
    (hsummary : ∀ n, staticBudget model n [] program = some (summary n))
    (hgrowth : ∀ n, threshold ≤ n → summary n ≤ growth n * coefficient) :
    HasComplexity model program growth :=
  complexity_of_budget model program growth summary coefficient threshold
    (fun n => (CostBound.of_staticBudget (by simp [EnvBound]) (hsummary n)).sound) hgrowth

theorem complexity_of_boundFrom {model program growth} (summary : Nat → Nat)
    (coefficient threshold : Nat)
    (hsummary : ∀ n, BoundFrom noFunctions model n [] program (fun _ => True) (summary n))
    (hgrowth : ∀ n, threshold ≤ n → summary n ≤ growth n * coefficient) :
    HasComplexity model program growth :=
  complexity_of_budget model program growth summary coefficient threshold
    (fun n fuel state result he => hsummary n fuel state result trivial he) hgrowth

theorem BoundFrom.atom_then {functions model n env caps pre post tailBound}
    (cmd : Cmd) (tail : Flow) (henv : EnvBound env caps)
    (hpost : ∀ state, pre state → post (run model n env cmd state).1)
    (htail : BoundFrom functions model n env tail post tailBound) :
    BoundFrom functions model n env (.seq (.atom cmd) tail) pre
      (budget model n caps cmd + tailBound) :=
  BoundFrom.atom_seq cmd tail henv fun state hp fuel next result eq he => by
    subst next
    exact htail fuel _ result (hpost state hp) he

theorem BoundFrom.invoke {functions model n env caps target bindArgs receive body pre bound}
    (hlookup : functions target = some body) (henv : EnvBound env caps)
    (hbody : BoundFrom functions model n env body (fun _ => True) bound) :
    BoundFrom functions model n env (.invoke target bindArgs receive) pre
      (budget model n caps bindArgs + bound + budget model n caps receive + model.charge n .branch) :=
  invoke_cost_le model n env caps functions target bindArgs receive body pre (fun _ => True)
    bound hlookup henv (fun _ _ => trivial) hbody

/-- A pre-tested loop with an atomic body and no separate step command. -/
theorem BoundFrom.while_atom {functions model n env caps test body}
    {pre inv : State → Prop} {rank : State → Nat} {limit : Nat}
    (henv : EnvBound env caps)
    (hinit : ∀ state, pre state → inv state ∧ rank state ≤ limit)
    (hstep : ∀ state, inv state → (test.eval n env state).2 ≠ 0 →
      let next := (run model n env body (test.eval n env state).1).1
      inv next ∧ rank next < rank state) :
    BoundFrom functions model n env (.loop false (some test) (.atom body) (.atom .skip)) pre
      ((test.work model n + model.charge n .rangeCheck) +
        (limit + 1) * (test.work model n + model.charge n .rangeCheck +
          budget model n caps body + model.charge n .rangeStep)) := by
  intro fuel state result hp hexec
  obtain ⟨hinv, hrank⟩ := hinit state hp
  have h := loop_cost_le_withFunctions model n env test (.atom body) (.atom .skip) inv rank
    (budget model n caps body) 0 (functions := functions)
    (by
      intro f s r _ _ he
      cases f <;> simp [execute] at he
      subst r
      exact ⟨rfl, run_cost_le_budget model body henv _⟩)
    (by
      intro f s iteration next hi ht he hs
      cases f <;> simp [execute] at he hs
      subst iteration
      subst next
      exact ⟨rfl, Nat.le_refl _, hstep s hi ht⟩)
    fuel state result hinv hexec
  simp only [Nat.add_zero] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hrank)) _)

end Flow

theorem State.readMemory_writeMemory_other (state : State) (written read : Address)
    (value : MemoryValue) (hne : read ≠ written)
    (hword : written.allocation = 0 → read.allocation = 0 →
      read.offset.toNat / 4 ≠ written.offset.toNat / 4) :
    (state.writeMemory written value).readMemory read = state.readMemory read := by
  by_cases hw : written.allocation = 0 ∧ state.inputIsWord
  · have hw' : written.allocation = 0 ∧ state.inputIsWord = true := hw
    rcases hw' with ⟨ha, hi⟩
    by_cases hr : read.allocation = 0
    · cases value <;> simp [State.writeMemory, State.readMemory, ha, hr, hi]
      split <;> simp_all
    · cases value <;> simp [State.writeMemory, State.readMemory, ha, hr, hi]
      split <;> simp_all
  · simp [State.writeMemory, State.readMemory, hw, Memory.read_write_other, hne]

theorem State.allocate_read_other (state : State) (size : Nat) (address : Address)
    (h : address.allocation ≠ (state.allocate size).2.allocation) :
    (state.allocate size).1.readMemory address = state.readMemory address := by
  simp [State.allocate] at h
  simp [State.allocate, State.readMemory, Memory.read, Memory.forgetAllocation, h]

theorem State.deallocate_read_other (state : State) (released read : Address)
    (h : read.allocation ≠ released.allocation) :
    (state.deallocate (some released)).readMemory read = state.readMemory read := by
  simp only [State.deallocate]
  split
  · simp [State.readMemory, Memory.read, Memory.forgetAllocation, h]
  · rfl

end Refine.HighLevel
