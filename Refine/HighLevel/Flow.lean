import Refine.HighLevel.Bounds

namespace Refine.HighLevel

inductive Flow where
  | atom : Cmd → Flow
  | seq : Flow → Flow → Flow
  | branch : Scalar → Flow → Flow → Flow
  | loop : Bool → Option Scalar → Flow → Flow → Flow
  | switch : Scalar → List (Option Scalar × Flow) → Flow
  | label : Nat → Flow → Flow
  | switchJump : Scalar → List (Option Scalar × Nat) → Flow → Flow
  | call : Flow → Flow
  | callLazy : (Unit → Flow) → Flow
  | breakFlow | continueFlow | returnFlow

namespace Flow

inductive Control where
  | normal | breakFlow | continueFlow | returnFlow
deriving Repr, DecidableEq

structure Result where
  state : State
  control : Control
  cost : Nat

def Result.addCost (cost : Nat) (result : Result) : Result :=
  { result with cost := cost + result.cost }

def findCase (n : Nat) (env : List Nat) (state : State) (value : Int) :
    List (Option Scalar × Flow) → Option (List (Option Scalar × Flow))
  | [] => none
  | entry :: rest =>
    match entry.1 with
    | none => findCase n env state value rest
    | some key =>
      if (key.eval n env state).2 = value then some (entry :: rest)
      else findCase n env state value rest

def findDefault : List (Option Scalar × Flow) → List (Option Scalar × Flow)
  | [] => []
  | (none, body) :: rest => (none, body) :: rest
  | _ :: rest => findDefault rest

def selectedCases (n : Nat) (env : List Nat) (state : State) (value : Int)
    (cases : List (Option Scalar × Flow)) : List (Option Scalar × Flow) :=
  (findCase n env state value cases).getD (findDefault cases)

def containsLabel (target : Nat) : Flow → Bool
  | .seq a b => containsLabel target a || containsLabel target b
  | .branch _ yes no => containsLabel target yes || containsLabel target no
  | .loop _ _ body _ => containsLabel target body
  | .label id body => id == target || containsLabel target body
  | _ => false

def findTarget (n : Nat) (env : List Nat) (state : State) (value : Int) :
    List (Option Scalar × Nat) → Option Nat
  | [] => none
  | (none, _) :: rest => findTarget n env state value rest
  | (some key, target) :: rest =>
    if (key.eval n env state).2 = value then some target else findTarget n env state value rest

def defaultTarget : List (Option Scalar × Nat) → Option Nat
  | [] => none
  | (none, target) :: _ => some target
  | _ :: rest => defaultTarget rest

def selectedTarget (n : Nat) (env : List Nat) (state : State) (value : Int)
    (cases : List (Option Scalar × Nat)) : Option Nat :=
  (findTarget n env state value cases).orElse fun _ => defaultTarget cases

mutual

def execute (model : CostModel) (n : Nat) (env : List Nat) :
    Nat → Flow → State → Option Result
  | 0, _, _ => none
  | _ + 1, .atom cmd, state =>
    let result := run model n env cmd state
    some ⟨result.1, .normal, result.2⟩
  | fuel + 1, .seq a b, state => do
    let first ← execute model n env fuel a state
    if first.control = .normal then
      let second ← execute model n env fuel b first.state
      some (second.addCost first.cost)
    else some first
  | fuel + 1, .branch test yes no, state => do
    let tested := test.eval n env state
    let result ← execute model n env fuel
      (if tested.2 ≠ 0 then yes else no) tested.1
    some (result.addCost (test.work model n + model.charge n .branch))
  | fuel + 1, .loop first test body step, state => do
    let tested := if first then (state, (1 : Int)) else
      match test with
      | none => (state, 1)
      | some e => e.eval n env state
    let testCost := if first then 0 else
      (match test with | none => 0 | some e => e.work model n) +
        model.charge n .rangeCheck
    if tested.2 = 0 then
      some ⟨tested.1, .normal, testCost⟩
    else
      let iteration ← execute model n env fuel body tested.1
      let spent := testCost + iteration.cost
      match iteration.control with
      | .breakFlow => some ⟨iteration.state, .normal, spent⟩
      | .returnFlow => some (iteration.addCost testCost)
      | .normal | .continueFlow =>
        let next ← execute model n env fuel step iteration.state
        let spent := spent + next.cost + model.charge n .rangeStep
        match next.control with
        | .breakFlow => some ⟨next.state, .normal, spent⟩
        | .returnFlow => some ⟨next.state, .returnFlow, spent⟩
        | .normal | .continueFlow =>
          let rest ← execute model n env fuel (.loop false test body step) next.state
          some (rest.addCost spent)
  | fuel + 1, .switch test cases, state => do
    let tested := test.eval n env state
    let result ← executeCases model n env fuel (selectedCases n env tested.1 tested.2 cases) tested.1
    let control := if result.control = .breakFlow then Control.normal else result.control
    some ⟨result.state, control,
      test.work model n + model.charge n .branch +
        cases.length * model.charge n .wordEq + result.cost⟩
  | fuel + 1, .label _ body, state => execute model n env fuel body state
  | fuel + 1, .switchJump test cases body, state => do
    let tested := test.eval n env state
    let cost := test.work model n + model.charge n .branch +
      cases.length * model.charge n .wordEq
    match selectedTarget n env tested.1 tested.2 cases with
    | none => some ⟨tested.1, .normal, cost⟩
    | some target =>
      let result ← enter model n env fuel target body tested.1
      let control := if result.control = .breakFlow then Control.normal else result.control
      some ⟨result.state, control, cost + result.cost⟩
  | fuel + 1, .call body, state => do
    let result ← execute model n env fuel body state
    match result.control with
    | .breakFlow | .continueFlow => none
    | .normal | .returnFlow =>
      some ⟨result.state, .normal, model.charge n .branch + result.cost⟩
  | fuel + 1, .callLazy body, state => do
    let result ← execute model n env fuel (body ()) state
    match result.control with
    | .breakFlow | .continueFlow => none
    | .normal | .returnFlow =>
      some ⟨result.state, .normal, model.charge n .branch + result.cost⟩
  | _ + 1, .breakFlow, state =>
    some ⟨state, .breakFlow, model.charge n .branch⟩
  | _ + 1, .continueFlow, state =>
    some ⟨state, .continueFlow, model.charge n .branch⟩
  | _ + 1, .returnFlow, state =>
    some ⟨state, .returnFlow, model.charge n .branch⟩

def executeCases (model : CostModel) (n : Nat) (env : List Nat) :
    Nat → List (Option Scalar × Flow) → State → Option Result
  | 0, _, _ => none
  | _ + 1, [], state => some ⟨state, .normal, 0⟩
  | fuel + 1, (_, body) :: rest, state => do
    let first ← execute model n env fuel body state
    if first.control = .normal then
      let next ← executeCases model n env fuel rest first.state
      some (next.addCost first.cost)
    else some first

def enter (model : CostModel) (n : Nat) (env : List Nat) :
    Nat → Nat → Flow → State → Option Result
  | 0, _, _, _ => none
  | fuel + 1, target, .label id body, state =>
    if id = target then execute model n env fuel body state
    else enter model n env fuel target body state
  | fuel + 1, target, .seq a b, state => do
    if containsLabel target a then
      let first ← enter model n env fuel target a state
      if first.control = .normal then
        let second ← execute model n env fuel b first.state
        some (second.addCost first.cost)
      else some first
    else if containsLabel target b then
      enter model n env fuel target b state
    else none
  | fuel + 1, target, .branch _ yes no, state =>
    if containsLabel target yes then enter model n env fuel target yes state
    else if containsLabel target no then enter model n env fuel target no state
    else none
  | fuel + 1, target, .loop _ test body step, state => do
    if containsLabel target body then
      let iteration ← enter model n env fuel target body state
      match iteration.control with
      | .breakFlow => some ⟨iteration.state, .normal, iteration.cost⟩
      | .returnFlow => some iteration
      | .normal | .continueFlow =>
        let next ← execute model n env fuel step iteration.state
        let spent := iteration.cost + next.cost + model.charge n .rangeStep
        match next.control with
        | .breakFlow => some ⟨next.state, .normal, spent⟩
        | .returnFlow => some ⟨next.state, .returnFlow, spent⟩
        | .normal | .continueFlow =>
          let rest ← execute model n env fuel (.loop false test body step) next.state
          some (rest.addCost spent)
    else none
  | _ + 1, _, _, _ => none

end

private def ExecutionExtends {α : Type} (a b : Option α) : Prop :=
  ∀ x, a = some x → b = some x

private theorem bind_extends {α β : Type} {a b : Option α} {f g : α → Option β}
    (hab : ExecutionExtends a b) (hfg : ∀ x, ExecutionExtends (f x) (g x)) :
    ExecutionExtends (a >>= f) (b >>= g) := by
  intro x hx
  cases ha : a with
  | none => simp [ha] at hx
  | some v =>
    have hb := hab v ha
    simp [ha] at hx
    simp [hb]
    exact hfg v x hx

private theorem extends_refl {α : Type} (a : Option α) : ExecutionExtends a a := by
  intro _ h
  exact h

set_option linter.unusedSimpArgs false in
private theorem execute_succ_and_cases (model : CostModel) (n : Nat) (env : List Nat) :
    ∀ fuel,
      (∀ program state, ExecutionExtends (execute model n env fuel program state)
        (execute model n env (fuel + 1) program state)) ∧
      (∀ cases state, ExecutionExtends (executeCases model n env fuel cases state)
        (executeCases model n env (fuel + 1) cases state)) ∧
      (∀ target program state, ExecutionExtends (enter model n env fuel target program state)
        (enter model n env (fuel + 1) target program state)) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro _ _ result h
      simp [execute] at h
    · constructor
      · intro _ _ result h
        simp [executeCases] at h
      · intro _ _ _ result h
        simp [enter] at h
  | succ fuel ih =>
    obtain ⟨ihe, ihc, ihj⟩ := ih
    constructor
    · intro program state
      cases program <;> simp only [execute]
      case atom => exact extends_refl _
      case seq a b =>
        apply bind_extends (ihe a state)
        intro first
        by_cases h : first.control = .normal
        · simp only [h, ite_true]
          exact bind_extends (ihe b first.state) (fun _ => extends_refl _)
        · simp only [h, ite_false]
          exact extends_refl _
      case branch test yes no => exact bind_extends (ihe _ _) (fun _ => extends_refl _)
      case loop first test body step =>
        let tested : State × Int := if first then (state, 1) else
          match test with | none => (state, 1) | some e => e.eval n env state
        change ExecutionExtends (if tested.2 = 0 then _ else _) (if tested.2 = 0 then _ else _)
        by_cases htest : tested.2 = 0
        · simp only [htest, ite_true]
          exact extends_refl _
        · simp only [htest, ite_false]
          apply bind_extends (ihe body _)
          intro iteration
          cases hc : iteration.control <;> simp only [hc]
          all_goals first
          | exact extends_refl _
          | apply bind_extends (ihe step iteration.state)
            intro next
            cases hnext : next.control <;> simp only [hnext]
            all_goals first
            | exact extends_refl _
            | exact bind_extends (ihe _ next.state) (fun _ => extends_refl _)
      case switch test cases => exact bind_extends (ihc _ _) (fun _ => extends_refl _)
      case label id body => exact ihe body state
      case switchJump test cases body =>
        cases h : selectedTarget n env (test.eval n env state).1
            (test.eval n env state).2 cases with
        | none =>
          simp only [h]
          exact extends_refl _
        | some target =>
          simp only [h]
          exact bind_extends (ihj target body _) (fun _ => extends_refl _)
      case call body => exact bind_extends (ihe body state) (fun _ => extends_refl _)
      case callLazy body => exact bind_extends (ihe (body ()) state) (fun _ => extends_refl _)
      case breakFlow => exact extends_refl _
      case continueFlow => exact extends_refl _
      case returnFlow => exact extends_refl _
    · constructor
      · intro cases state
        cases cases <;> simp only [executeCases]
        case nil => exact extends_refl _
        case cons head tail =>
          apply bind_extends (ihe head.2 state)
          intro first
          by_cases h : first.control = .normal
          · simp only [h, ite_true]
            exact bind_extends (ihc tail first.state) (fun _ => extends_refl _)
          · simp only [h, ite_false]
            exact extends_refl _
      · intro target program state
        cases program <;> simp only [enter]
        case atom => exact extends_refl _
        case seq a b =>
          by_cases ha : containsLabel target a
          · simp only [ha, ite_true]
            apply bind_extends (ihj target a state)
            intro first
            by_cases hc : first.control = .normal
            · simp only [hc, ite_true]
              exact bind_extends (ihe b first.state) (fun _ => extends_refl _)
            · simp only [hc, ite_false]
              exact extends_refl _
          · simp only [ha, ite_false]
            by_cases hb : containsLabel target b
            · simp only [hb, ite_true]
              exact ihj target b state
            · simp only [hb, ite_false]
              exact extends_refl _
        case branch test yes no =>
          by_cases hy : containsLabel target yes
          · simp only [hy, ite_true]
            exact ihj target yes state
          · simp only [hy, ite_false]
            by_cases hn : containsLabel target no
            · simp only [hn, ite_true]
              exact ihj target no state
            · simp only [hn, ite_false]
              exact extends_refl _
        case loop first test body step =>
          by_cases hb : containsLabel target body
          · simp only [hb, ite_true]
            apply bind_extends (ihj target body state)
            intro iteration
            cases hc : iteration.control <;> simp only [hc]
            all_goals first
            | exact extends_refl _
            | apply bind_extends (ihe step iteration.state)
              intro next
              cases hnext : next.control <;> simp only [hnext]
              all_goals first
              | exact extends_refl _
              | exact bind_extends (ihe _ next.state) (fun _ => extends_refl _)
          · simp only [hb, ite_false]
            exact extends_refl _
        case switch => exact extends_refl _
        case label id body =>
          by_cases h : id = target
          · simp only [h, ite_true]
            exact ihe body state
          · simp only [h, ite_false]
            exact ihj target body state
        case switchJump => exact extends_refl _
        case call => exact extends_refl _
        case callLazy => exact extends_refl _
        case breakFlow => exact extends_refl _
        case continueFlow => exact extends_refl _
        case returnFlow => exact extends_refl _

theorem execute_more (model : CostModel) (n : Nat) (env : List Nat)
    (program : Flow) (state : State) (result : Result) {fuel more : Nat}
    (hle : fuel ≤ more) (h : execute model n env fuel program state = some result) :
    execute model n env more program state = some result := by
  induction hle with
  | refl => exact h
  | @step more _ ih =>
    exact (execute_succ_and_cases model n env more).1 program state result ih

theorem execute_deterministic (model : CostModel) (n : Nat) (env : List Nat)
    (program : Flow) (state : State) {fuel more : Nat} {first second : Result}
    (hfirst : execute model n env fuel program state = some first)
    (hsecond : execute model n env more program state = some second) :
    first = second := by
  rcases Nat.le_total fuel more with hle | hle
  · have h := execute_more model n env program state first hle hfirst
    exact Option.some.inj (h.symm.trans hsecond)
  · have h := execute_more model n env program state second hle hsecond
    exact Option.some.inj (hfirst.symm.trans h)

def Terminates (model : CostModel) (n : Nat) (program : Flow) (state : State) : Prop :=
  ∃ fuel result, execute model n [] fuel program state = some result

def HasComplexity (model : CostModel) (program : Flow) (growth : Nat → Nat) : Prop :=
  ∃ coefficient threshold : Nat,
    ∀ n, threshold ≤ n → ∀ fuel state result,
      execute model n [] fuel program state = some result →
      result.cost ≤ growth n * coefficient

theorem atom_complexity_iff (model : CostModel) (program : Cmd) (growth : Nat → Nat) :
    HasComplexity model (.atom program) growth ↔
      Refine.HighLevel.HasComplexity model program growth := by
  constructor
  · rintro ⟨coefficient, threshold, h⟩
    refine ⟨coefficient, threshold, ?_⟩
    intro n hn state
    exact h n hn 1 state ⟨(run model n [] program state).1, .normal,
      (run model n [] program state).2⟩ rfl
  · rintro ⟨coefficient, threshold, h⟩
    refine ⟨coefficient, threshold, ?_⟩
    intro n hn fuel state result hexec
    cases fuel with
    | zero => simp [execute] at hexec
    | succ fuel =>
      simp [execute] at hexec
      subst result
      exact h n hn state

theorem seq_cost_le (model : CostModel) (n : Nat) (env : List Nat) (a b : Flow)
    (pre mid : State → Prop) (aBound bBound : Nat)
    (ha : ∀ fuel state result, pre state →
      execute model n env fuel a state = some result →
      result.cost ≤ aBound ∧ (result.control = .normal → mid result.state))
    (hb : ∀ fuel state result, mid state →
      execute model n env fuel b state = some result → result.cost ≤ bBound) :
    ∀ fuel state result, pre state →
      execute model n env fuel (.seq a b) state = some result →
      result.cost ≤ aBound + bBound := by
  intro fuel state result hpre hexec
  cases fuel with
  | zero => simp [execute] at hexec
  | succ fuel =>
    simp only [execute] at hexec
    cases hfirst : execute model n env fuel a state with
    | none => simp [hfirst] at hexec
    | some first =>
      obtain ⟨hcost, hmid⟩ := ha fuel state first hpre hfirst
      by_cases hnormal : first.control = .normal
      · simp [hfirst, hnormal] at hexec
        cases hsecond : execute model n env fuel b first.state with
        | none => simp [hsecond] at hexec
        | some second =>
          have hcost' := hb fuel first.state second (hmid hnormal) hsecond
          simp [hsecond] at hexec
          subst result
          simp only [Result.addCost]
          omega
      · simp [hfirst, hnormal] at hexec
        subst result
        omega

theorem call_cost_le (model : CostModel) (n : Nat) (env : List Nat) (body : Flow)
    (pre : State → Prop) (bound : Nat)
    (hbody : ∀ fuel state result, pre state →
      execute model n env fuel body state = some result → result.cost ≤ bound) :
    ∀ fuel state result, pre state →
      execute model n env fuel (.call body) state = some result →
      result.cost ≤ model.charge n .branch + bound := by
  intro fuel state result hpre hexec
  cases fuel with
  | zero => simp [execute] at hexec
  | succ fuel =>
    simp only [execute] at hexec
    cases hbodyExec : execute model n env fuel body state with
    | none => simp [hbodyExec] at hexec
    | some inner =>
      have hcost := hbody fuel state inner hpre hbodyExec
      cases hc : inner.control <;> simp [hbodyExec, hc] at hexec
      all_goals subst result
      all_goals simp_all

theorem callLazy_cost_le (model : CostModel) (n : Nat) (env : List Nat) (body : Unit → Flow)
    (pre : State → Prop) (bound : Nat)
    (hbody : ∀ fuel state result, pre state →
      execute model n env fuel (body ()) state = some result → result.cost ≤ bound) :
    ∀ fuel state result, pre state →
      execute model n env fuel (.callLazy body) state = some result →
      result.cost ≤ model.charge n .branch + bound := by
  intro fuel state result hpre hexec
  apply call_cost_le model n env (body ()) pre bound hbody fuel state result hpre
  cases fuel <;> exact hexec

inductive CostBound (model : CostModel) (n : Nat) (env caps : List Nat) : Flow → Nat → Prop
  | atom (cmd : Cmd) (henv : EnvBound env caps) :
      CostBound model n env caps (.atom cmd) (budget model n caps cmd)
  | seq {a b : Flow} {aCost bCost : Nat} :
      CostBound model n env caps a aCost → CostBound model n env caps b bCost →
      CostBound model n env caps (.seq a b) (aCost + bCost)
  | branch (test : Scalar) {yes no : Flow} {yesCost noCost : Nat} :
      CostBound model n env caps yes yesCost → CostBound model n env caps no noCost →
      CostBound model n env caps (.branch test yes no)
        (test.work model n + model.charge n .branch + max yesCost noCost)
  | call {body : Flow} {cost : Nat} :
      CostBound model n env caps body cost →
      CostBound model n env caps (.call body) (model.charge n .branch + cost)
  | callLazy {body : Unit → Flow} {cost : Nat} :
      CostBound model n env caps (body ()) cost →
      CostBound model n env caps (.callLazy body) (model.charge n .branch + cost)
  | breakFlow : CostBound model n env caps .breakFlow (model.charge n .branch)
  | continueFlow : CostBound model n env caps .continueFlow (model.charge n .branch)
  | returnFlow : CostBound model n env caps .returnFlow (model.charge n .branch)
  | proven {program : Flow} {cost : Nat}
      (bound : ∀ fuel state result, execute model n env fuel program state = some result →
        result.cost ≤ cost) :
      CostBound model n env caps program cost
  | weaken {program : Flow} {cost larger : Nat} :
      CostBound model n env caps program cost → cost ≤ larger →
      CostBound model n env caps program larger

theorem CostBound.sound {model : CostModel} {n : Nat} {env caps : List Nat}
    {program : Flow} {bound : Nat} (h : CostBound model n env caps program bound) :
    ∀ fuel state result, execute model n env fuel program state = some result →
      result.cost ≤ bound := by
  induction h with
  | atom cmd henv =>
    intro fuel state result hexec
    cases fuel with
    | zero => simp [execute] at hexec
    | succ fuel =>
      simp [execute] at hexec
      subst result
      exact run_cost_le_budget model cmd henv state
  | @seq a b aCost bCost ha hb iha ihb =>
    intro fuel state result hexec
    exact seq_cost_le model n env a b (fun _ => True) (fun _ => True) aCost bCost
      (by intros; exact ⟨iha _ _ _ ‹_›, fun _ => trivial⟩)
      (by intros; exact ihb _ _ _ ‹_›) fuel state result trivial hexec
  | @branch test yes no yesCost noCost ha hb iha ihb =>
    intro fuel state result hexec
    cases fuel with
    | zero => simp [execute] at hexec
    | succ fuel =>
      simp only [execute] at hexec
      by_cases ht : (test.eval n env state).2 ≠ 0
      · simp [ht] at hexec
        cases he : execute model n env fuel yes (test.eval n env state).1 with
        | none => simp [he] at hexec
        | some inner =>
          have hc := iha fuel _ inner he
          simp [he] at hexec
          subst result
          simp only [Result.addCost]
          omega
      · simp [ht] at hexec
        cases he : execute model n env fuel no (test.eval n env state).1 with
        | none => simp [he] at hexec
        | some inner =>
          have hc := ihb fuel _ inner he
          simp [he] at hexec
          subst result
          simp only [Result.addCost]
          omega
  | @call body cost hb ih =>
    intro fuel state result hexec
    exact call_cost_le model n env body (fun _ => True) cost
      (by intros; exact ih _ _ _ ‹_›) fuel state result trivial hexec
  | @callLazy body cost hb ih =>
    intro fuel state result hexec
    exact callLazy_cost_le model n env body (fun _ => True) cost
      (by intros; exact ih _ _ _ ‹_›) fuel state result trivial hexec
  | breakFlow | continueFlow | returnFlow =>
    intro fuel state result hexec
    cases fuel <;> simp [execute] at hexec
    all_goals subst result
    all_goals simp
  | proven bound => exact bound
  | weaken _ hle ih =>
    intro fuel state result hexec
    exact Nat.le_trans (ih fuel state result hexec) hle

theorem loop_cost_le (model : CostModel) (n : Nat) (env : List Nat) (test : Scalar)
    (body step : Flow) (inv : State → Prop) (rank : State → Nat) (bodyBound stepBound : Nat)
    (hbody : ∀ fuel state result, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 = some result →
      result.control = .normal ∧ result.cost ≤ bodyBound)
    (hstep : ∀ fuel state iteration next, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 = some iteration →
      execute model n env fuel step iteration.state = some next →
      next.control = .normal ∧ next.cost ≤ stepBound ∧ inv next.state ∧
        rank next.state < rank state) :
    ∀ fuel state result, inv state →
      execute model n env fuel (.loop false (some test) body step) state = some result →
      result.cost ≤ (test.work model n + model.charge n .rangeCheck) +
        (rank state + 1) * (test.work model n + model.charge n .rangeCheck + bodyBound +
          stepBound + model.charge n .rangeStep) := by
  intro fuel
  induction fuel with
  | zero =>
    intro state result hinv h
    simp [execute] at h
  | succ fuel ih =>
    intro state result hinv h
    simp only [execute, Bool.false_eq_true, ite_false] at h
    by_cases ht : (test.eval n env state).2 = 0
    · simp [ht] at h
      subst result
      simp
    · simp only [ht, ite_false] at h
      cases hi : execute model n env fuel body (test.eval n env state).1 with
      | none => simp [hi] at h
      | some iteration =>
        obtain ⟨hc, hcost⟩ := hbody fuel state iteration hinv ht hi
        simp [hi, hc] at h
        cases hs : execute model n env fuel step iteration.state with
        | none => simp [hs] at h
        | some next =>
          obtain ⟨hcn, hstepcost, hninv, hdecrease⟩ := hstep fuel state iteration next hinv ht hi hs
          simp [hs, hcn] at h
          cases hr : execute model n env fuel (.loop false (some test) body step) next.state with
          | none => simp [hr] at h
          | some rest =>
            have hrec := ih next.state rest hninv hr
            simp [hr] at h
            subst result
            simp only [Result.addCost]
            have hmul := Nat.mul_le_mul_right
              (test.work model n + model.charge n .rangeCheck + bodyBound +
                stepBound + model.charge n .rangeStep)
              (show rank next.state + 1 ≤ rank state by omega)
            simp only [Nat.add_mul, Nat.one_mul] at *
            omega

theorem loop_control_cost_le (model : CostModel) (n : Nat) (env : List Nat) (test : Scalar)
    (body step : Flow) (inv : State → Prop) (rank : State → Nat) (bodyBound stepBound : Nat)
    (hbody : ∀ fuel state result, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 = some result →
      result.cost ≤ bodyBound)
    (hstep : ∀ fuel state iteration next, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 = some iteration →
      (iteration.control = .normal ∨ iteration.control = .continueFlow) →
      execute model n env fuel step iteration.state = some next →
      next.cost ≤ stepBound ∧ ((next.control = .normal ∨ next.control = .continueFlow) →
        inv next.state ∧ rank next.state < rank state)) :
    ∀ fuel state result, inv state →
      execute model n env fuel (.loop false (some test) body step) state = some result →
      result.cost ≤ (test.work model n + model.charge n .rangeCheck) +
        (rank state + 1) * (test.work model n + model.charge n .rangeCheck + bodyBound +
          stepBound + model.charge n .rangeStep) := by
  intro fuel
  induction fuel with
  | zero =>
    intro state result hinv h
    simp [execute] at h
  | succ fuel ih =>
    intro state result hinv h
    simp only [execute, Bool.false_eq_true, ite_false] at h
    by_cases ht : (test.eval n env state).2 = 0
    · simp [ht] at h
      subst result
      simp
    · simp only [ht, ite_false] at h
      cases hi : execute model n env fuel body (test.eval n env state).1 with
      | none => simp [hi] at h
      | some iteration =>
        have hcost := hbody fuel state iteration hinv ht hi
        cases hc : iteration.control <;> simp [hi, hc] at h
        all_goals first
        | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
        | cases hs : execute model n env fuel step iteration.state with
          | none => simp [hs] at h
          | some next =>
            obtain ⟨hstepcost, hprogress⟩ :=
              hstep fuel state iteration next hinv ht hi (by simp [hc]) hs
            cases hcn : next.control <;> simp [hs, hcn] at h
            all_goals first
            | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
            | obtain ⟨hninv, hdecrease⟩ := hprogress (by simp [hcn])
              cases hr : execute model n env fuel (.loop false (some test) body step) next.state with
              | none => simp [hr] at h
              | some rest =>
                have hrec := ih next.state rest hninv hr
                simp [hr] at h
                subst result
                simp only [Result.addCost]
                have hmul := Nat.mul_le_mul_right
                  (test.work model n + model.charge n .rangeCheck + bodyBound +
                    stepBound + model.charge n .rangeStep)
                  (show rank next.state + 1 ≤ rank state by omega)
                simp only [Nat.add_mul, Nat.one_mul] at *
                omega

theorem loop_unconditional_cost_le (model : CostModel) (n : Nat) (env : List Nat)
    (body step : Flow) (inv : State → Prop) (rank : State → Nat) (bodyBound stepBound : Nat)
    (hbody : ∀ fuel state result, inv state →
      execute model n env fuel body state = some result → result.cost ≤ bodyBound)
    (hstep : ∀ fuel state iteration next, inv state →
      execute model n env fuel body state = some iteration →
      (iteration.control = .normal ∨ iteration.control = .continueFlow) →
      execute model n env fuel step iteration.state = some next →
      next.cost ≤ stepBound ∧ ((next.control = .normal ∨ next.control = .continueFlow) →
        inv next.state ∧ rank next.state < rank state)) :
    ∀ fuel state result, inv state →
      execute model n env fuel (.loop false none body step) state = some result →
      result.cost ≤ (rank state + 1) * (model.charge n .rangeCheck + bodyBound +
        stepBound + model.charge n .rangeStep) := by
  intro fuel
  induction fuel with
  | zero =>
    intro state result hinv h
    simp [execute] at h
  | succ fuel ih =>
    intro state result hinv h
    simp only [execute, Bool.false_eq_true, ite_false, show (1 : Int) ≠ 0 by decide] at h
    cases hi : execute model n env fuel body state with
    | none => simp [hi] at h
    | some iteration =>
      have hcost := hbody fuel state iteration hinv hi
      cases hc : iteration.control <;> simp [hi, hc] at h
      all_goals first
      | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
      | cases hs : execute model n env fuel step iteration.state with
        | none => simp [hs] at h
        | some next =>
          obtain ⟨hstepcost, hprogress⟩ := hstep fuel state iteration next hinv hi (by simp [hc]) hs
          cases hcn : next.control <;> simp [hs, hcn] at h
          all_goals first
          | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
          | obtain ⟨hninv, hdecrease⟩ := hprogress (by simp [hcn])
            cases hr : execute model n env fuel (.loop false none body step) next.state with
            | none => simp [hr] at h
            | some rest =>
              have hrec := ih next.state rest hninv hr
              simp [hr] at h
              subst result
              simp only [Result.addCost]
              have hmul := Nat.mul_le_mul_right
                (model.charge n .rangeCheck + bodyBound + stepBound + model.charge n .rangeStep)
                (show rank next.state + 1 ≤ rank state by omega)
              simp only [Nat.add_mul, Nat.one_mul] at *
              omega

theorem complexity_of_budget (model : CostModel) (program : Flow) (growth budget : Nat → Nat)
    (coefficient threshold : Nat)
    (hcost : ∀ n fuel state result, execute model n [] fuel program state = some result →
      result.cost ≤ budget n)
    (hbound : ∀ n, threshold ≤ n → budget n ≤ growth n * coefficient) :
    HasComplexity model program growth := by
  refine ⟨coefficient, threshold, ?_⟩
  intro n hn fuel state result hexec
  exact Nat.le_trans (hcost n fuel state result hexec) (hbound n hn)

end Flow
end Refine.HighLevel
