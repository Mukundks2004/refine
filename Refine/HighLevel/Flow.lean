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
  | invoke : Nat → (bindArgs receiveResult : Cmd) → Flow
  | linked : (Nat → Option Flow) → (frameStride : Nat) → Flow → Flow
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

abbrev Functions := Nat → Option Flow

def noFunctions : Functions := fun _ => none

-- Each activation gets its own block of local allocation sites.
def prepareFrame (state : State) : State :=
  { state with frames := { state.frames with
      callee := state.frames.next
      next := state.frames.next + state.frames.stride } }

def enterFrame (state : State) : State :=
  { state with frames := { state.frames with base := state.frames.callee, callee := 0 } }

def leaveFrame (caller callee : State) : State :=
  { callee with frames := { caller.frames with next := callee.frames.next } }

def initFrames (stride : Nat) (state : State) : State :=
  { state with frames := { base := stride, next := 2 * stride, stride := stride } }

@[simp] theorem prepareFrame_base (state : State) :
    (prepareFrame state).frames.base = state.frames.base := rfl

@[simp] theorem prepareFrame_callee (state : State) :
    (prepareFrame state).frames.callee = state.frames.next := rfl

@[simp] theorem enterFrame_base (state : State) :
    (enterFrame state).frames.base = state.frames.callee := rfl

@[simp] theorem prepareFrame_readMemory (state : State) (address : Address) :
    (prepareFrame state).readMemory address = state.readMemory address := rfl

@[simp] theorem enterFrame_readMemory (state : State) (address : Address) :
    (enterFrame state).readMemory address = state.readMemory address := rfl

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
    Nat → Flow → State → (functions : Functions := noFunctions) → Option Result
  | 0, _, _, _ => none
  | _ + 1, .atom cmd, state, _ =>
    let result := run model n env cmd state
    some ⟨result.1, .normal, result.2⟩
  | fuel + 1, .seq a b, state, functions => do
    let first ← execute model n env fuel a state functions
    if first.control = .normal then
      let second ← execute model n env fuel b first.state functions
      some (second.addCost first.cost)
    else some first
  | fuel + 1, .branch test yes no, state, functions => do
    let tested := test.eval n env state
    let result ← execute model n env fuel
      (if tested.2 ≠ 0 then yes else no) tested.1 functions
    some (result.addCost (test.work model n + model.charge n .branch))
  | fuel + 1, .loop first test body step, state, functions => do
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
      let iteration ← execute model n env fuel body tested.1 functions
      let spent := testCost + iteration.cost
      match iteration.control with
      | .breakFlow => some ⟨iteration.state, .normal, spent⟩
      | .returnFlow => some (iteration.addCost testCost)
      | .normal | .continueFlow =>
        let next ← execute model n env fuel step iteration.state functions
        let spent := spent + next.cost + model.charge n .rangeStep
        match next.control with
        | .breakFlow => some ⟨next.state, .normal, spent⟩
        | .returnFlow => some ⟨next.state, .returnFlow, spent⟩
        | .normal | .continueFlow =>
          let rest ← execute model n env fuel (.loop false test body step) next.state functions
          some (rest.addCost spent)
  | fuel + 1, .switch test cases, state, functions => do
    let tested := test.eval n env state
    let result ← executeCases model n env fuel (selectedCases n env tested.1 tested.2 cases) tested.1 functions
    let control := if result.control = .breakFlow then Control.normal else result.control
    some ⟨result.state, control,
      test.work model n + model.charge n .branch +
        cases.length * model.charge n .wordEq + result.cost⟩
  | fuel + 1, .label _ body, state, functions => execute model n env fuel body state functions
  | fuel + 1, .switchJump test cases body, state, functions => do
    let tested := test.eval n env state
    let cost := test.work model n + model.charge n .branch +
      cases.length * model.charge n .wordEq
    match selectedTarget n env tested.1 tested.2 cases with
    | none => some ⟨tested.1, .normal, cost⟩
    | some target =>
      let result ← enter model n env fuel target body tested.1 functions
      let control := if result.control = .breakFlow then Control.normal else result.control
      some ⟨result.state, control, cost + result.cost⟩
  | fuel + 1, .call body, state, functions => do
    let result ← execute model n env fuel body state functions
    match result.control with
    | .breakFlow | .continueFlow => none
    | .normal | .returnFlow =>
      some ⟨result.state, .normal, model.charge n .branch + result.cost⟩
  | fuel + 1, .callLazy body, state, functions => do
    let result ← execute model n env fuel (body ()) state functions
    match result.control with
    | .breakFlow | .continueFlow => none
    | .normal | .returnFlow =>
      some ⟨result.state, .normal, model.charge n .branch + result.cost⟩
  | fuel + 1, .invoke target bindArgs receiveResult, state, functions => do
    let body ← functions target
    let prepared := prepareFrame state
    let (bound, bindCost) := run model n env bindArgs prepared
    let result ← execute model n env fuel body (enterFrame bound) functions
    match result.control with
    | .breakFlow | .continueFlow => none
    | .normal | .returnFlow =>
      let (received, receiveCost) := run model n env receiveResult (leaveFrame bound result.state)
      some ⟨{ received with frames := { received.frames with callee := state.frames.callee } },
        .normal, bindCost + result.cost + receiveCost + model.charge n .branch⟩
  | fuel + 1, .linked table stride body, state, _ =>
    execute model n env fuel body (initFrames stride state) table
  | _ + 1, .breakFlow, state, _ =>
    some ⟨state, .breakFlow, model.charge n .branch⟩
  | _ + 1, .continueFlow, state, _ =>
    some ⟨state, .continueFlow, model.charge n .branch⟩
  | _ + 1, .returnFlow, state, _ =>
    some ⟨state, .returnFlow, model.charge n .branch⟩

def executeCases (model : CostModel) (n : Nat) (env : List Nat) :
    Nat → List (Option Scalar × Flow) → State → Functions → Option Result
  | 0, _, _, _ => none
  | _ + 1, [], state, _ => some ⟨state, .normal, 0⟩
  | fuel + 1, (_, body) :: rest, state, functions => do
    let first ← execute model n env fuel body state functions
    if first.control = .normal then
      let next ← executeCases model n env fuel rest first.state functions
      some (next.addCost first.cost)
    else some first

def enter (model : CostModel) (n : Nat) (env : List Nat) :
    Nat → Nat → Flow → State → Functions → Option Result
  | 0, _, _, _, _ => none
  | fuel + 1, target, .label id body, state, functions =>
    if id = target then execute model n env fuel body state functions
    else enter model n env fuel target body state functions
  | fuel + 1, target, .seq a b, state, functions => do
    if containsLabel target a then
      let first ← enter model n env fuel target a state functions
      if first.control = .normal then
        let second ← execute model n env fuel b first.state functions
        some (second.addCost first.cost)
      else some first
    else if containsLabel target b then
      enter model n env fuel target b state functions
    else none
  | fuel + 1, target, .branch _ yes no, state, functions =>
    if containsLabel target yes then enter model n env fuel target yes state functions
    else if containsLabel target no then enter model n env fuel target no state functions
    else none
  | fuel + 1, target, .loop _ test body step, state, functions => do
    if containsLabel target body then
      let iteration ← enter model n env fuel target body state functions
      match iteration.control with
      | .breakFlow => some ⟨iteration.state, .normal, iteration.cost⟩
      | .returnFlow => some iteration
      | .normal | .continueFlow =>
        let next ← execute model n env fuel step iteration.state functions
        let spent := iteration.cost + next.cost + model.charge n .rangeStep
        match next.control with
        | .breakFlow => some ⟨next.state, .normal, spent⟩
        | .returnFlow => some ⟨next.state, .returnFlow, spent⟩
        | .normal | .continueFlow =>
          let rest ← execute model n env fuel (.loop false test body step) next.state functions
          some (rest.addCost spent)
    else none
  | _ + 1, _, _, _, _ => none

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
      (∀ program state functions, ExecutionExtends (execute model n env fuel program state functions)
        (execute model n env (fuel + 1) program state functions)) ∧
      (∀ cases state functions, ExecutionExtends (executeCases model n env fuel cases state functions)
        (executeCases model n env (fuel + 1) cases state functions)) ∧
      (∀ target program state functions, ExecutionExtends (enter model n env fuel target program state functions)
        (enter model n env (fuel + 1) target program state functions)) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ result h
      simp [execute] at h
    · constructor
      · intro _ _ _ result h
        simp [executeCases] at h
      · intro _ _ _ _ result h
        simp [enter] at h
  | succ fuel ih =>
    obtain ⟨ihe, ihc, ihj⟩ := ih
    constructor
    · intro program state functions
      cases program <;> simp only [execute]
      case atom => exact extends_refl _
      case seq a b =>
        apply bind_extends (ihe a state functions)
        intro first
        by_cases h : first.control = .normal
        · simp only [h, ite_true]
          exact bind_extends (ihe b first.state functions) (fun _ => extends_refl _)
        · simp only [h, ite_false]
          exact extends_refl _
      case branch test yes no => exact bind_extends (ihe _ _ functions) (fun _ => extends_refl _)
      case loop first test body step =>
        let tested : State × Int := if first then (state, 1) else
          match test with | none => (state, 1) | some e => e.eval n env state
        change ExecutionExtends (if tested.2 = 0 then _ else _) (if tested.2 = 0 then _ else _)
        by_cases htest : tested.2 = 0
        · simp only [htest, ite_true]
          exact extends_refl _
        · simp only [htest, ite_false]
          apply bind_extends (ihe body _ functions)
          intro iteration
          cases hc : iteration.control <;> simp only [hc]
          all_goals first
          | exact extends_refl _
          | apply bind_extends (ihe step iteration.state functions)
            intro next
            cases hnext : next.control <;> simp only [hnext]
            all_goals first
            | exact extends_refl _
            | exact bind_extends (ihe _ next.state functions) (fun _ => extends_refl _)
      case switch test cases => exact bind_extends (ihc _ _ functions) (fun _ => extends_refl _)
      case label id body => exact ihe body state functions
      case switchJump test cases body =>
        cases h : selectedTarget n env (test.eval n env state).1
            (test.eval n env state).2 cases with
        | none =>
          simp only [h]
          exact extends_refl _
        | some target =>
          simp only [h]
          exact bind_extends (ihj target body _ functions) (fun _ => extends_refl _)
      case call body => exact bind_extends (ihe body state functions) (fun _ => extends_refl _)
      case callLazy body => exact bind_extends (ihe (body ()) state functions) (fun _ => extends_refl _)
      case invoke id bindArgs receive =>
        apply bind_extends (extends_refl (functions id))
        intro body
        exact bind_extends (ihe body _ functions) (fun _ => extends_refl _)
      case linked table stride body => exact ihe body (initFrames stride state) table
      case breakFlow => exact extends_refl _
      case continueFlow => exact extends_refl _
      case returnFlow => exact extends_refl _
    · constructor
      · intro cases state functions
        cases cases <;> simp only [executeCases]
        case nil => exact extends_refl _
        case cons head tail =>
          apply bind_extends (ihe head.2 state functions)
          intro first
          by_cases h : first.control = .normal
          · simp only [h, ite_true]
            exact bind_extends (ihc tail first.state functions) (fun _ => extends_refl _)
          · simp only [h, ite_false]
            exact extends_refl _
      · intro target program state functions
        cases program <;> simp only [enter]
        case atom => exact extends_refl _
        case seq a b =>
          by_cases ha : containsLabel target a
          · simp only [ha, ite_true]
            apply bind_extends (ihj target a state functions)
            intro first
            by_cases hc : first.control = .normal
            · simp only [hc, ite_true]
              exact bind_extends (ihe b first.state functions) (fun _ => extends_refl _)
            · simp only [hc, ite_false]
              exact extends_refl _
          · simp only [ha, ite_false]
            by_cases hb : containsLabel target b
            · simp only [hb, ite_true]
              exact ihj target b state functions
            · simp only [hb, ite_false]
              exact extends_refl _
        case branch test yes no =>
          by_cases hy : containsLabel target yes
          · simp only [hy, ite_true]
            exact ihj target yes state functions
          · simp only [hy, ite_false]
            by_cases hn : containsLabel target no
            · simp only [hn, ite_true]
              exact ihj target no state functions
            · simp only [hn, ite_false]
              exact extends_refl _
        case loop first test body step =>
          by_cases hb : containsLabel target body
          · simp only [hb, ite_true]
            apply bind_extends (ihj target body state functions)
            intro iteration
            cases hc : iteration.control <;> simp only [hc]
            all_goals first
            | exact extends_refl _
            | apply bind_extends (ihe step iteration.state functions)
              intro next
              cases hnext : next.control <;> simp only [hnext]
              all_goals first
              | exact extends_refl _
              | exact bind_extends (ihe _ next.state functions) (fun _ => extends_refl _)
          · simp only [hb, ite_false]
            exact extends_refl _
        case switch => exact extends_refl _
        case label id body =>
          by_cases h : id = target
          · simp only [h, ite_true]
            exact ihe body state functions
          · simp only [h, ite_false]
            exact ihj target body state functions
        case switchJump => exact extends_refl _
        case call => exact extends_refl _
        case callLazy => exact extends_refl _
        case invoke => exact extends_refl _
        case linked => exact extends_refl _
        case breakFlow => exact extends_refl _
        case continueFlow => exact extends_refl _
        case returnFlow => exact extends_refl _

theorem execute_more (model : CostModel) (n : Nat) (env : List Nat)
    (program : Flow) (state : State) (result : Result) {fuel more : Nat}
    {functions : Functions}
    (hle : fuel ≤ more) (h : execute model n env fuel program state functions = some result) :
    execute model n env more program state functions = some result := by
  induction hle with
  | refl => exact h
  | @step more _ ih =>
    exact (execute_succ_and_cases model n env more).1 program state functions result ih

theorem execute_deterministic (model : CostModel) (n : Nat) (env : List Nat)
    (program : Flow) (state : State) {fuel more : Nat} {first second : Result}
    {functions : Functions}
    (hfirst : execute model n env fuel program state functions = some first)
    (hsecond : execute model n env more program state functions = some second) :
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
    {functions : Functions}
    (ha : ∀ fuel state result, pre state →
      execute model n env fuel a state functions = some result →
      result.cost ≤ aBound ∧ (result.control = .normal → mid result.state))
    (hb : ∀ fuel state result, mid state →
      execute model n env fuel b state functions = some result → result.cost ≤ bBound) :
    ∀ fuel state result, pre state →
      execute model n env fuel (.seq a b) state functions = some result →
      result.cost ≤ aBound + bBound := by
  intro fuel state result hpre hexec
  cases fuel with
  | zero => simp [execute] at hexec
  | succ fuel =>
    simp only [execute] at hexec
    cases hfirst : execute model n env fuel a state functions with
    | none => simp [hfirst] at hexec
    | some first =>
      obtain ⟨hcost, hmid⟩ := ha fuel state first hpre hfirst
      by_cases hnormal : first.control = .normal
      · simp [hfirst, hnormal] at hexec
        cases hsecond : execute model n env fuel b first.state functions with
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

def BoundFrom (functions : Functions) (model : CostModel) (n : Nat) (env : List Nat)
    (program : Flow) (pre : State → Prop) (bound : Nat) : Prop :=
  ∀ fuel state result, pre state →
    execute model n env fuel program state functions = some result → result.cost ≤ bound

theorem BoundFrom.weaken {functions model n env body pre small large}
    (h : BoundFrom functions model n env body pre small) (hle : small ≤ large) :
    BoundFrom functions model n env body pre large :=
  fun fuel state result hp he => Nat.le_trans (h fuel state result hp he) hle

theorem BoundFrom.atom {functions model n env caps pre} (cmd : Cmd) (henv : EnvBound env caps) :
    BoundFrom functions model n env (.atom cmd) pre (budget model n caps cmd) := by
  intro fuel state result _ he
  cases fuel <;> simp [execute] at he
  subst result
  exact run_cost_le_budget model cmd henv state

theorem BoundFrom.returnFlow {functions model n env pre} :
    BoundFrom functions model n env .returnFlow pre (model.charge n .branch) := by
  intro fuel state result _ he
  cases fuel <;> simp [execute] at he
  subst result
  exact Nat.le_refl _

theorem BoundFrom.seq {functions model n env a b pre firstCost secondCost}
    (ha : BoundFrom functions model n env a pre firstCost)
    (hb : BoundFrom functions model n env b (fun _ => True) secondCost) :
    BoundFrom functions model n env (.seq a b) pre (firstCost + secondCost) :=
  seq_cost_le model n env a b pre (fun _ => True) firstCost secondCost
    (fun fuel state result hp he => ⟨ha fuel state result hp he, fun _ => trivial⟩) hb

theorem BoundFrom.atom_seq {functions model n env caps pre tailBound} (cmd : Cmd) (tail : Flow)
    (henv : EnvBound env caps)
    (h : ∀ state, pre state →
      BoundFrom functions model n env tail (· = (run model n env cmd state).1) tailBound) :
    BoundFrom functions model n env (.seq (.atom cmd) tail) pre
      (budget model n caps cmd + tailBound) := by
  intro fuel state result hp he
  exact seq_cost_le model n env (.atom cmd) tail (· = state)
    (· = (run model n env cmd state).1) _ _
    (fun fuel s r hs hx => by
      subst s
      refine ⟨BoundFrom.atom (pre := fun _ => True) cmd henv fuel state r trivial hx, ?_⟩
      cases fuel <;> simp [execute] at hx
      subst r
      simp)
    (h state hp) fuel state result rfl he

theorem branch_cost_le (model : CostModel) (n : Nat) (env : List Nat) (functions : Functions)
    (test : Scalar) (yes no : Flow) (pre : State → Prop) (bound : Nat)
    (hy : ∀ state, pre state → (test.eval n env state).2 ≠ 0 →
      BoundFrom functions model n env yes (· = (test.eval n env state).1) bound)
    (hn : ∀ state, pre state → (test.eval n env state).2 = 0 →
      BoundFrom functions model n env no (· = (test.eval n env state).1) bound) :
    BoundFrom functions model n env (.branch test yes no) pre
      (test.work model n + model.charge n .branch + bound) := by
  intro fuel state result hpre hexec
  cases fuel with
  | zero => simp [execute] at hexec
  | succ fuel =>
    simp only [execute] at hexec
    by_cases ht : (test.eval n env state).2 = 0
    · simp [ht] at hexec
      cases h : execute model n env fuel no (test.eval n env state).1 functions with
      | none => simp [h] at hexec
      | some inner =>
        have hc := hn state hpre ht fuel _ inner rfl h
        simp [h] at hexec
        subst result
        exact Nat.add_le_add_left hc _
    · simp [ht] at hexec
      cases h : execute model n env fuel yes (test.eval n env state).1 functions with
      | none => simp [h] at hexec
      | some inner =>
        have hc := hy state hpre ht fuel _ inner rfl h
        simp [h] at hexec
        subst result
        exact Nat.add_le_add_left hc _

theorem linked_cost_le (model : CostModel) (n : Nat) (env : List Nat)
    (functions : Functions) (stride : Nat) (body : Flow) (bound : Nat)
    (hbody : BoundFrom functions model n env body (fun _ => True) bound) :
    BoundFrom noFunctions model n env (.linked functions stride body) (fun _ => True) bound := by
  intro fuel state result _ hexec
  cases fuel with
  | zero => simp [execute] at hexec
  | succ fuel => exact hbody fuel (initFrames stride state) result trivial hexec

theorem invoke_cost_le (model : CostModel) (n : Nat) (env caps : List Nat)
    (functions : Functions) (target : Nat) (bindArgs receive : Cmd) (body : Flow)
    (pre calleePre : State → Prop) (bound : Nat)
    (hlookup : functions target = some body) (henv : EnvBound env caps)
    (hbind : ∀ state, pre state →
      calleePre (enterFrame (run model n env bindArgs (prepareFrame state)).1))
    (hbody : BoundFrom functions model n env body calleePre bound) :
    BoundFrom functions model n env (.invoke target bindArgs receive) pre
      (budget model n caps bindArgs + bound + budget model n caps receive + model.charge n .branch) := by
  intro fuel state result hpre hexec
  cases fuel with
  | zero => simp [execute] at hexec
  | succ fuel =>
    simp only [execute, hlookup] at hexec
    let boundState := run model n env bindArgs (prepareFrame state)
    change (execute model n env fuel body (enterFrame boundState.1) functions >>= _) = some result at hexec
    cases h : execute model n env fuel body (enterFrame boundState.1) functions with
    | none => simp [h] at hexec
    | some inner =>
      have hc := hbody fuel _ inner (hbind state hpre) h
      have ha := run_cost_le_budget (n := n) model bindArgs henv (prepareFrame state)
      have hr := run_cost_le_budget (n := n) model receive henv (leaveFrame boundState.1 inner.state)
      cases hcontrol : inner.control <;> simp [h, hcontrol] at hexec
      all_goals subst result
      all_goals change boundState.2 + inner.cost +
        (run model n env receive (leaveFrame boundState.1 inner.state)).2 +
        model.charge n .branch ≤ _
      all_goals change boundState.2 ≤ _ at ha
      all_goals omega

theorem recurrence_cost_le (functions : Functions) (model : CostModel) (n : Nat) (env : List Nat)
    (pre : Nat → Nat → State → Prop) (bound : Nat → Nat → Nat)
    (step : ∀ rank target body, functions target = some body →
      (∀ smaller, smaller < rank → ∀ callee calleeBody, functions callee = some calleeBody →
        BoundFrom functions model n env calleeBody (pre smaller callee) (bound smaller callee)) →
      BoundFrom functions model n env body (pre rank target) (bound rank target)) :
    ∀ rank target body, functions target = some body →
      BoundFrom functions model n env body (pre rank target) (bound rank target) := by
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ih => exact fun target body lookup => step rank target body lookup ih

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

theorem loop_cost_le_withFunctions (model : CostModel) (n : Nat) (env : List Nat) (test : Scalar)
    (body step : Flow) (inv : State → Prop) (rank : State → Nat) (bodyBound stepBound : Nat)
    {functions : Functions}
    (hbody : ∀ fuel state result, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 functions = some result →
      result.control = .normal ∧ result.cost ≤ bodyBound)
    (hstep : ∀ fuel state iteration next, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 functions = some iteration →
      execute model n env fuel step iteration.state functions = some next →
      next.control = .normal ∧ next.cost ≤ stepBound ∧ inv next.state ∧
        rank next.state < rank state) :
    ∀ fuel state result, inv state →
      execute model n env fuel (.loop false (some test) body step) state functions = some result →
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
      cases hi : execute model n env fuel body (test.eval n env state).1 functions with
      | none => simp [hi] at h
      | some iteration =>
        obtain ⟨hc, hcost⟩ := hbody fuel state iteration hinv ht hi
        simp [hi, hc] at h
        cases hs : execute model n env fuel step iteration.state functions with
        | none => simp [hs] at h
        | some next =>
          obtain ⟨hcn, hstepcost, hninv, hdecrease⟩ := hstep fuel state iteration next hinv ht hi hs
          simp [hs, hcn] at h
          cases hr : execute model n env fuel (.loop false (some test) body step) next.state functions with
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
          stepBound + model.charge n .rangeStep) :=
  loop_cost_le_withFunctions model n env test body step inv rank bodyBound stepBound
    (functions := noFunctions) hbody hstep

theorem loop_control_cost_le_withFunctions (model : CostModel) (n : Nat) (env : List Nat)
    (test : Scalar)
    (body step : Flow) (inv : State → Prop) (rank : State → Nat) (bodyBound stepBound : Nat)
    {functions : Functions}
    (hbody : ∀ fuel state result, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 functions = some result →
      result.cost ≤ bodyBound)
    (hstep : ∀ fuel state iteration next, inv state → (test.eval n env state).2 ≠ 0 →
      execute model n env fuel body (test.eval n env state).1 functions = some iteration →
      (iteration.control = .normal ∨ iteration.control = .continueFlow) →
      execute model n env fuel step iteration.state functions = some next →
      next.cost ≤ stepBound ∧ ((next.control = .normal ∨ next.control = .continueFlow) →
        inv next.state ∧ rank next.state < rank state)) :
    ∀ fuel state result, inv state →
      execute model n env fuel (.loop false (some test) body step) state functions = some result →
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
      cases hi : execute model n env fuel body (test.eval n env state).1 functions with
      | none => simp [hi] at h
      | some iteration =>
        have hcost := hbody fuel state iteration hinv ht hi
        cases hc : iteration.control <;> simp [hi, hc] at h
        all_goals first
        | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
        | cases hs : execute model n env fuel step iteration.state functions with
          | none => simp [hs] at h
          | some next =>
            obtain ⟨hstepcost, hprogress⟩ :=
              hstep fuel state iteration next hinv ht hi (by simp [hc]) hs
            cases hcn : next.control <;> simp [hs, hcn] at h
            all_goals first
            | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
            | obtain ⟨hninv, hdecrease⟩ := hprogress (by simp [hcn])
              cases hr : execute model n env fuel (.loop false (some test) body step) next.state functions with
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
          stepBound + model.charge n .rangeStep) :=
  loop_control_cost_le_withFunctions model n env test body step inv rank bodyBound stepBound
    (functions := noFunctions) hbody hstep

theorem loop_unconditional_cost_le_withFunctions (model : CostModel) (n : Nat) (env : List Nat)
    (body step : Flow) (inv : State → Prop) (rank : State → Nat) (bodyBound stepBound : Nat)
    {functions : Functions}
    (hbody : ∀ fuel state result, inv state →
      execute model n env fuel body state functions = some result → result.cost ≤ bodyBound)
    (hstep : ∀ fuel state iteration next, inv state →
      execute model n env fuel body state functions = some iteration →
      (iteration.control = .normal ∨ iteration.control = .continueFlow) →
      execute model n env fuel step iteration.state functions = some next →
      next.cost ≤ stepBound ∧ ((next.control = .normal ∨ next.control = .continueFlow) →
        inv next.state ∧ rank next.state < rank state)) :
    ∀ fuel state result, inv state →
      execute model n env fuel (.loop false none body step) state functions = some result →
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
    cases hi : execute model n env fuel body state functions with
    | none => simp [hi] at h
    | some iteration =>
      have hcost := hbody fuel state iteration hinv hi
      cases hc : iteration.control <;> simp [hi, hc] at h
      all_goals first
      | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
      | cases hs : execute model n env fuel step iteration.state functions with
        | none => simp [hs] at h
        | some next =>
          obtain ⟨hstepcost, hprogress⟩ := hstep fuel state iteration next hinv hi (by simp [hc]) hs
          cases hcn : next.control <;> simp [hs, hcn] at h
          all_goals first
          | subst result; dsimp only [Result.addCost]; simp only [Nat.add_mul, Nat.one_mul] at *; omega
          | obtain ⟨hninv, hdecrease⟩ := hprogress (by simp [hcn])
            cases hr : execute model n env fuel (.loop false none body step) next.state functions with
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
        stepBound + model.charge n .rangeStep) :=
  loop_unconditional_cost_le_withFunctions model n env body step inv rank bodyBound stepBound
    (functions := noFunctions) hbody hstep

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
