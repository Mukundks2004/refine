import Refine.HighLevel.Semantics

namespace Refine.HighLevel

def Index.upper (n : Nat) (caps : List Nat) : Index → Nat
  | .const k => k
  | .size => n
  | .bound k => caps[k]?.getD 0
  | .add a b => a.upper n caps + b.upper n caps
  | .sub a _ => a.upper n caps

def EnvBound (env caps : List Nat) : Prop :=
  ∀ k : Nat, env[k]?.getD 0 ≤ caps[k]?.getD 0

variable {env caps : List Nat} {n v cap : Nat}

theorem EnvBound.cons (h : EnvBound env caps) (hv : v ≤ cap) :
    EnvBound (v :: env) (cap :: caps) := by
  intro k
  cases k with
  | zero => simpa using hv
  | succ k => simpa using h k

theorem Index.eval_le_upper (h : EnvBound env caps) (a : Index) :
    a.eval n env ≤ a.upper n caps := by
  induction a with
  | const k => exact Nat.le_refl _
  | size => exact Nat.le_refl _
  | bound k => exact h k
  | add a b ha hb => exact Nat.add_le_add ha hb
  | sub a b ha hb => exact Nat.le_trans (Nat.sub_le _ _) ha

def budget (model : CostModel) (n : Nat) (caps : List Nat) : Cmd → Nat
  | .skip => 0
  | .set _ v => v.work model n + model.charge n .localWrite
  | .setIndex _ v => v.work model n + model.charge n .localWrite
  | .store i v => i.work model n + v.work model n + model.charge n .store
  | .seq a b => budget model n caps a + budget model n caps b
  | .ite test yes no =>
    test.work model n + model.charge n .branch +
      max (budget model n caps yes) (budget model n caps no)
  | .forRange lo hi body =>
    let cap := hi.upper n caps
    lo.work model n + hi.work model n + model.charge n .rangeCheck +
      cap * (budget model n (cap :: caps) body +
        model.charge n .rangeCheck + model.charge n .rangeStep)
  | .account events body => eventWork model n events + budget model n caps body
  | .scalarEval e => e.work model n
  | .scalarStore i e => i.work model n + e.work model n + model.charge n .store
  | .scalarIf e yes no =>
    e.work model n + model.charge n .branch +
      max (budget model n caps yes) (budget model n caps no)
  | .memoryCopy destination source offsets =>
    destination.work model n + source.work model n +
      offsets.length * (model.charge n .load + model.charge n .store)
  | .pointerEval pointer => pointer.work model n
  | .deallocate pointer => pointer.work model n + model.charge n .deallocate

theorem runRange_cost_le
    (checkCost stepCost : Nat) (step : Nat → State → State × Nat)
    (start count bound : Nat) (s : State)
    (hstep : ∀ i t, start ≤ i → i < start + count → (step i t).2 ≤ bound) :
    (runRange checkCost stepCost step start count s).2 ≤
      checkCost + count * (bound + checkCost + stepCost) := by
  induction count generalizing start s with
  | zero => simp [runRange]
  | succ count ih =>
    have hfirst := hstep start s (Nat.le_refl _) (by omega)
    have hrest := ih (start + 1) (step start s).1 (by
      intro i t hlo hhi
      apply hstep i t <;> omega)
    simp only [runRange, Nat.add_mul, Nat.one_mul]
    omega

theorem run_cost_le_budget (model : CostModel) (c : Cmd)
    (h : EnvBound env caps) (s : State) :
    (run model n env c s).2 ≤ budget model n caps c := by
  induction c generalizing env caps s with
  | skip => exact Nat.le_refl _
  | set k v => exact Nat.le_refl _
  | setIndex k v => exact Nat.le_refl _
  | store i v => exact Nat.le_refl _
  | scalarEval e => exact Nat.le_refl _
  | scalarStore i e => exact Nat.le_refl _
  | memoryCopy destination source offsets => exact Nat.le_refl _
  | pointerEval pointer => exact Nat.le_refl _
  | deallocate pointer => exact Nat.le_refl _
  | scalarIf e yes no hy hn =>
    simp only [run, budget]
    split
    · exact Nat.add_le_add_left (Nat.le_trans (hy h _) (Nat.le_max_left _ _)) _
    · exact Nat.add_le_add_left (Nat.le_trans (hn h _) (Nat.le_max_right _ _)) _
  | account events body ih => exact Nat.add_le_add_left (ih h s) _
  | seq a b ha hb =>
    exact Nat.add_le_add (ha h s) (hb h (run model n env a s).1)
  | ite test yes no hy hn =>
    simp only [run, budget]
    split
    · exact Nat.add_le_add_left (Nat.le_trans (hy h s) (Nat.le_max_left _ _)) _
    · exact Nat.add_le_add_left (Nat.le_trans (hn h s) (Nat.le_max_right _ _)) _
  | forRange lo hi body ih =>
    have hstop := hi.eval_le_upper h (n := n)
    have hrange := runRange_cost_le
      (model.charge n .rangeCheck) (model.charge n .rangeStep)
      (fun i => run model n (i :: env) body) (lo.eval n env)
      (hi.eval n env - lo.eval n env) (budget model n (hi.upper n caps :: caps) body) s
      (by
        intro i t hlo hhi
        apply ih (h.cons (show i ≤ hi.upper n caps by omega)) t)
    have hcount : hi.eval n env - lo.eval n env ≤ hi.upper n caps :=
      Nat.le_trans (Nat.sub_le _ _) hstop
    simp only [run, budget]
    have hmul := Nat.mul_le_mul_right
      (budget model n (hi.upper n caps :: caps) body +
        model.charge n .rangeCheck + model.charge n .rangeStep) hcount
    omega

def HasComplexity (model : CostModel) (c : Cmd) (growth : Nat → Nat) : Prop :=
  ∃ coefficient threshold : Nat,
    ∀ n, threshold ≤ n → ∀ s, (run model n [] c s).2 ≤ growth n * coefficient

theorem complexity_of_budget (model : CostModel) (c : Cmd) (growth : Nat → Nat)
    (coefficient threshold : Nat)
    (hbound : ∀ n, threshold ≤ n → budget model n [] c ≤ growth n * coefficient) :
    HasComplexity model c growth := by
  refine ⟨coefficient, threshold, ?_⟩
  intro n hn s
  exact Nat.le_trans (run_cost_le_budget model c (fun _ => Nat.le_refl _) s) (hbound n hn)

end Refine.HighLevel
