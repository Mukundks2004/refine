import Refine.Core.CostModel
import Refine.Core.State

/-!
# Execution semantics

The core layer gives expressions an executable costed evaluation and statements
a costed big-step semantics and fuel interpreter. A program supplies function
bodies; a call evaluates its arguments in the caller, uses fresh locals, shares
memory, and discards the optional return value. Agreement proofs remain TODO.
-/

namespace Refine

variable {w : Nat}

def Expr.eval (cm : CostModel w) : Expr w → State w → Option (BitVec w × Nat)
  | .const c, _ => some (c, cm.constCost c.toNat)
  | .get l, σ => some (σ.locals l, cm.getCost (σ.locals l).toNat)
  | .bin op e₁ e₂, σ => do
      let (a, c₁) ← e₁.eval cm σ
      let (b, c₂) ← e₂.eval cm σ
      if cm.allowed op then
        some (op.eval w a b, c₁ + c₂ + cm.binCost op a.toNat b.toNat)
      else none
  | .load e, σ => do
      let (addr, c) ← e.eval cm σ
      let v := σ.mem addr
      some (v, c + cm.loadCost addr.toNat v.toNat)

def evalArgs (cm : CostModel w) (σ : State w) :
    List (Expr w) → Option (List (BitVec w) × Nat)
  | [] => some ([], 0)
  | e :: es => do
      let (v, c) ← e.eval cm σ
      let (vs, cs) ← evalArgs cm σ es
      some (v :: vs, c + cs)

def callState (σ : State w) (args : List (BitVec w)) : State w :=
  { σ with locals := fun i => args[i]?.getD 0 }

def returnState (caller callee : State w) : State w :=
  { caller with
    mem := callee.mem
    resourceAvailable := callee.resourceAvailable
    resourceAttempts := callee.resourceAttempts }

def returnValueState (caller callee : State w) (dst : Local) (v : BitVec w) : State w :=
  { caller with
    locals := fun i => if i = dst then v else caller.locals i
    mem := callee.mem
    resourceAvailable := callee.resourceAvailable
    resourceAttempts := callee.resourceAttempts }

def bindException (σ : State w) (targets : List Local) (values : List (BitVec w)) : State w :=
  { σ with locals := fun i =>
      ((targets.zip values).find? fun pair => pair.1 == i).map Prod.snd |>.getD (σ.locals i) }

def catchState (σ : State w) (tag : Nat) (values : List (BitVec w)) : State w :=
  { σ with caughtExceptions := (tag, values) :: σ.caughtExceptions }

def restoreCaught (o : Outcome w) (caught : List (Nat × List (BitVec w))) : Outcome w :=
  match o with
  | .normal σ => .normal { σ with caughtExceptions := caught }
  | .broke n σ => .broke n { σ with caughtExceptions := caught }
  | .returned v σ => .returned v { σ with caughtExceptions := caught }
  | .trapped σ => .trapped { σ with caughtExceptions := caught }
  | .thrown tag values σ => .thrown tag values { σ with caughtExceptions := caught }
  | .delegated depth tag values σ =>
      .delegated depth tag values { σ with caughtExceptions := caught }

def catchable (o : Outcome w) : Option (Nat × List (BitVec w) × State w) :=
  match o with
  | .thrown tag values σ | .delegated 0 tag values σ => some (tag, values, σ)
  | _ => none

def resourceValue (σ : State w) : BitVec w :=
  if σ.resourceAvailable σ.resourceAttempts then 1 else 0

def resourceState (σ : State w) (dst : Local) : State w :=
  { σ with
    locals := fun i => if i = dst then resourceValue σ else σ.locals i
    resourceAttempts := σ.resourceAttempts + 1 }

inductive Exec (cm : CostModel w) (p : Program w) :
    Stmt w → State w → Outcome w → Nat → Prop where
  | skip (σ) : Exec cm p .skip σ (.normal σ) 0
  | trap (σ) : Exec cm p .trap σ (.trapped σ) 0
  | set (l e σ v c) (h : e.eval cm σ = some (v, c)) :
      Exec cm p (.set l e) σ
        (.normal { σ with locals := fun k => if k = l then v else σ.locals k })
        (c + cm.setCost v.toNat)
  | store (a e σ addr v c₁ c₂)
      (ha : a.eval cm σ = some (addr, c₁)) (he : e.eval cm σ = some (v, c₂)) :
      Exec cm p (.store a e) σ
        (.normal { σ with mem := fun k => if k = addr then v else σ.mem k })
        (c₁ + c₂ + cm.storeCost addr.toNat v.toNat)
  | seqNormal (a b σ σ' o c₁ c₂)
      (ha : Exec cm p a σ (.normal σ') c₁) (hb : Exec cm p b σ' o c₂) :
      Exec cm p (.seq a b) σ o (c₁ + c₂)
  | seqBreak (a b σ σ' n c)
      (ha : Exec cm p a σ (.broke n σ') c) :
      Exec cm p (.seq a b) σ (.broke n σ') c
  | seqReturn (a b σ σ' v c)
      (ha : Exec cm p a σ (.returned v σ') c) :
      Exec cm p (.seq a b) σ (.returned v σ') c
  | seqTrap (a b σ σ' c)
      (ha : Exec cm p a σ (.trapped σ') c) :
      Exec cm p (.seq a b) σ (.trapped σ') c
  | seqThrow (a b σ σ' tag values c)
      (ha : Exec cm p a σ (.thrown tag values σ') c) :
      Exec cm p (.seq a b) σ (.thrown tag values σ') c
  | seqDelegate (a b σ σ' depth tag values c)
      (ha : Exec cm p a σ (.delegated depth tag values σ') c) :
      Exec cm p (.seq a b) σ (.delegated depth tag values σ') c
  | iteTrue (e a b σ v c₁ o c₂)
      (he : e.eval cm σ = some (v, c₁)) (hv : v ≠ 0)
      (ha : Exec cm p a σ o c₂) :
      Exec cm p (.ite e a b) σ o (c₁ + c₂ + cm.branchCost)
  | iteFalse (e a b σ v c₁ o c₂)
      (he : e.eval cm σ = some (v, c₁)) (hv : v = 0)
      (hb : Exec cm p b σ o c₂) :
      Exec cm p (.ite e a b) σ o (c₁ + c₂ + cm.branchCost)
  | blockNormal (body σ σ' c)
      (h : Exec cm p body σ (.normal σ') c) :
      Exec cm p (.block body) σ (.normal σ') c
  | blockBreakZero (body σ σ' c)
      (h : Exec cm p body σ (.broke 0 σ') c) :
      Exec cm p (.block body) σ (.normal σ') c
  | blockBreakSucc (body σ σ' n c)
      (h : Exec cm p body σ (.broke (n + 1) σ') c) :
      Exec cm p (.block body) σ (.broke n σ') c
  | blockReturn (body σ σ' v c)
      (h : Exec cm p body σ (.returned v σ') c) :
      Exec cm p (.block body) σ (.returned v σ') c
  | blockTrap (body σ σ' c)
      (h : Exec cm p body σ (.trapped σ') c) :
      Exec cm p (.block body) σ (.trapped σ') c
  | blockThrow (body σ σ' tag values c)
      (h : Exec cm p body σ (.thrown tag values σ') c) :
      Exec cm p (.block body) σ (.thrown tag values σ') c
  | blockDelegateHere (body σ σ' tag values c)
      (h : Exec cm p body σ (.delegated 0 tag values σ') c) :
      Exec cm p (.block body) σ (.thrown tag values σ') c
  | blockDelegateOuter (body σ σ' depth tag values c)
      (h : Exec cm p body σ (.delegated (depth + 1) tag values σ') c) :
      Exec cm p (.block body) σ (.delegated depth tag values σ') c
  | loopNormal (body σ σ' c)
      (h : Exec cm p body σ (.normal σ') c) :
      Exec cm p (.loop body) σ (.normal σ') c
  | loopAgain (body σ σ' o c₁ c₂)
      (h : Exec cm p body σ (.broke 0 σ') c₁)
      (next : Exec cm p (.loop body) σ' o c₂) :
      Exec cm p (.loop body) σ o (c₁ + c₂)
  | loopBreak (body σ σ' n c)
      (h : Exec cm p body σ (.broke (n + 1) σ') c) :
      Exec cm p (.loop body) σ (.broke n σ') c
  | loopReturn (body σ σ' v c)
      (h : Exec cm p body σ (.returned v σ') c) :
      Exec cm p (.loop body) σ (.returned v σ') c
  | loopTrap (body σ σ' c)
      (h : Exec cm p body σ (.trapped σ') c) :
      Exec cm p (.loop body) σ (.trapped σ') c
  | loopThrow (body σ σ' tag values c)
      (h : Exec cm p body σ (.thrown tag values σ') c) :
      Exec cm p (.loop body) σ (.thrown tag values σ') c
  | loopDelegateHere (body σ σ' tag values c)
      (h : Exec cm p body σ (.delegated 0 tag values σ') c) :
      Exec cm p (.loop body) σ (.thrown tag values σ') c
  | loopDelegateOuter (body σ σ' depth tag values c)
      (h : Exec cm p body σ (.delegated (depth + 1) tag values σ') c) :
      Exec cm p (.loop body) σ (.delegated depth tag values σ') c
  | br (n σ) : Exec cm p (.br n) σ (.broke n σ) cm.branchCost
  | brIfTrue (e n σ v c)
      (he : e.eval cm σ = some (v, c)) (hv : v ≠ 0) :
      Exec cm p (.brIf e n) σ (.broke n σ) (c + cm.branchCost)
  | brIfFalse (e n σ v c)
      (he : e.eval cm σ = some (v, c)) (hv : v = 0) :
      Exec cm p (.brIf e n) σ (.normal σ) (c + cm.branchCost)
  | callNormal (fid args σ f vs ca σ' cb)
      (hf : p.funcs fid = some f) (ha : evalArgs cm σ args = some (vs, ca))
      (arity : vs.length = f.params)
      (h : Exec cm p f.body (callState σ vs) (.normal σ') cb) :
      Exec cm p (.call fid args) σ (.normal (returnState σ σ'))
        (ca + cm.callCost args.length + cb)
  | callReturn (fid args σ f vs ca σ' v cb)
      (hf : p.funcs fid = some f) (ha : evalArgs cm σ args = some (vs, ca))
      (arity : vs.length = f.params)
      (h : Exec cm p f.body (callState σ vs) (.returned v σ') cb) :
      Exec cm p (.call fid args) σ (.normal (returnState σ σ'))
        (ca + cm.callCost args.length + cb)
  | callAssign (dst fid args σ f vs ca σ' v cb)
      (hf : p.funcs fid = some f) (ha : evalArgs cm σ args = some (vs, ca))
      (arity : vs.length = f.params)
      (h : Exec cm p f.body (callState σ vs) (.returned (some v) σ') cb) :
      Exec cm p (.callAssign dst fid args) σ (.normal (returnValueState σ σ' dst v))
        (ca + cm.callCost args.length + cb + cm.setCost v.toNat)
  | callTrap (fid args σ f vs ca σ' cb)
      (hf : p.funcs fid = some f) (ha : evalArgs cm σ args = some (vs, ca))
      (arity : vs.length = f.params)
      (h : Exec cm p f.body (callState σ vs) (.trapped σ') cb) :
      Exec cm p (.call fid args) σ (.trapped (returnState σ σ'))
        (ca + cm.callCost args.length + cb)
  | callAssignTrap (dst fid args σ f vs ca σ' cb)
      (hf : p.funcs fid = some f) (ha : evalArgs cm σ args = some (vs, ca))
      (arity : vs.length = f.params)
      (h : Exec cm p f.body (callState σ vs) (.trapped σ') cb) :
      Exec cm p (.callAssign dst fid args) σ (.trapped (returnState σ σ'))
        (ca + cm.callCost args.length + cb)
  | callThrow (fid args σ f vs ca σ' tag values cb)
      (hf : p.funcs fid = some f) (ha : evalArgs cm σ args = some (vs, ca))
      (arity : vs.length = f.params)
      (h : Exec cm p f.body (callState σ vs) (.thrown tag values σ') cb) :
      Exec cm p (.call fid args) σ (.thrown tag values (returnState σ σ'))
        (ca + cm.callCost args.length + cb)
  | callAssignThrow (dst fid args σ f vs ca σ' tag values cb)
      (hf : p.funcs fid = some f) (ha : evalArgs cm σ args = some (vs, ca))
      (arity : vs.length = f.params)
      (h : Exec cm p f.body (callState σ vs) (.thrown tag values σ') cb) :
      Exec cm p (.callAssign dst fid args) σ (.thrown tag values (returnState σ σ'))
        (ca + cm.callCost args.length + cb)
  | retNone (σ) : Exec cm p (.ret none) σ (.returned none σ) 0
  | retSome (e σ v c) (h : e.eval cm σ = some (v, c)) :
      Exec cm p (.ret (some e)) σ (.returned (some v) σ) c
  | throw (tag args σ values c) (h : evalArgs cm σ args = some (values, c)) :
      Exec cm p (.throw tag args) σ (.thrown tag values σ) (c + cm.branchCost)
  | rethrow (depth σ tag values) (h : σ.caughtExceptions[depth]? = some (tag, values)) :
      Exec cm p (.rethrow depth) σ (.thrown tag values σ) cm.branchCost
  | tryPass (body handlers catchAll σ o c)
      (h : Exec cm p body σ o c)
      (notCaught : catchable o = none) :
      Exec cm p (.tryCatch body handlers catchAll) σ o c
  | tryHandled (body handlers catchAll σ σ' input tag values targets handler o c₁ c₂)
      (h : Exec cm p body σ input c₁)
      (caught : catchable input = some (tag, values, σ'))
      (found : handlers.find? (fun entry => entry.1 == tag) = some (tag, targets, handler))
      (arity : targets.length = values.length)
      (handled : Exec cm p handler (bindException (catchState σ' tag values) targets values) o c₂) :
      Exec cm p (.tryCatch body handlers catchAll) σ (restoreCaught o σ'.caughtExceptions)
        (c₁ + cm.branchCost + c₂)
  | tryCatchAll (body handlers handler σ σ' input tag values o c₁ c₂)
      (h : Exec cm p body σ input c₁)
      (caught : catchable input = some (tag, values, σ'))
      (notFound : handlers.find? (fun entry => entry.1 == tag) = none)
      (handled : Exec cm p handler (catchState σ' tag values) o c₂) :
      Exec cm p (.tryCatch body handlers (some handler)) σ (restoreCaught o σ'.caughtExceptions)
        (c₁ + cm.branchCost + c₂)
  | tryUncaught (body handlers σ σ' input tag values c)
      (h : Exec cm p body σ input c)
      (caught : catchable input = some (tag, values, σ'))
      (notFound : handlers.find? (fun entry => entry.1 == tag) = none) :
      Exec cm p (.tryCatch body handlers none) σ (.thrown tag values σ') c
  | delegateCaught (depth body σ σ' input tag values c)
      (h : Exec cm p body σ input c)
      (caught : catchable input = some (tag, values, σ')) :
      Exec cm p (.tryDelegate depth body) σ (.delegated (depth + 1) tag values σ') c
  | delegatePass (depth body σ o c)
      (h : Exec cm p body σ o c) (notCaught : catchable o = none) :
      Exec cm p (.tryDelegate depth body) σ o c
  | resourceDecision (dst σ) :
      Exec cm p (.resourceDecision dst) σ (.normal (resourceState σ dst))
        (cm.setCost (resourceValue σ).toNat + cm.branchCost)

def run (cm : CostModel w) (p : Program w) :
    Nat → Stmt w → State w → Option (Outcome w × Nat)
  | 0, _, _ => none
  | fuel + 1, s, σ =>
    match s with
    | .skip => some (.normal σ, 0)
    | .trap => some (.trapped σ, 0)
    | .set l e => do
        let (v, c) ← e.eval cm σ
        let σ' : State w :=
          { σ with locals := fun k => if k = l then v else σ.locals k }
        some (.normal σ', c + cm.setCost v.toNat)
    | .store e₁ e₂ => do
        let (addr, c₁) ← e₁.eval cm σ
        let (v, c₂) ← e₂.eval cm σ
        let σ' : State w := { σ with mem := fun a => if a = addr then v else σ.mem a }
        some (.normal σ', c₁ + c₂ + cm.storeCost addr.toNat v.toNat)
    | .seq a b => do
        let (o, c₁) ← run cm p fuel a σ
        match o with
        | .normal σ' => do
            let (o', c₂) ← run cm p fuel b σ'
            some (o', c₁ + c₂)
        | _ => some (o, c₁)
    | .ite e a b => do
        let (v, c₁) ← e.eval cm σ
        let (o, c₂) ← run cm p fuel (if v = 0 then b else a) σ
        some (o, c₁ + c₂ + cm.branchCost)
    | .block body => do
        let (o, c) ← run cm p fuel body σ
        match o with
        | .broke 0 σ' => some (.normal σ', c)
        | .broke (n + 1) σ' => some (.broke n σ', c)
        | .delegated 0 tag values σ' => some (.thrown tag values σ', c)
        | .delegated (n + 1) tag values σ' => some (.delegated n tag values σ', c)
        | _ => some (o, c)
    | .loop body => do
        let (o, c₁) ← run cm p fuel body σ
        match o with
        | .broke 0 σ' => do
            let (o', c₂) ← run cm p fuel (.loop body) σ'
            some (o', c₁ + c₂)
        | .broke (n + 1) σ' => some (.broke n σ', c₁)
        | .delegated 0 tag values σ' => some (.thrown tag values σ', c₁)
        | .delegated (n + 1) tag values σ' => some (.delegated n tag values σ', c₁)
        | _ => some (o, c₁)
    | .br n => some (.broke n σ, cm.branchCost)
    | .brIf e n => do
        let (v, c) ← e.eval cm σ
        if v = 0 then some (.normal σ, c + cm.branchCost)
        else some (.broke n σ, c + cm.branchCost)
    | .call fid args => do
        let f ← p.funcs fid
        let (vs, ca) ← evalArgs cm σ args
        if vs.length != f.params then none
        else
          let (o, cb) ← run cm p fuel f.body (callState σ vs)
          match o with
          | .normal σ' | .returned _ σ' =>
              some (.normal (returnState σ σ'), ca + cm.callCost args.length + cb)
          | .trapped σ' =>
              some (.trapped (returnState σ σ'), ca + cm.callCost args.length + cb)
          | .thrown tag values σ' =>
              some (.thrown tag values (returnState σ σ'), ca + cm.callCost args.length + cb)
          | .broke _ _ => none
          | .delegated _ _ _ _ => none
    | .callAssign dst fid args => do
        let f ← p.funcs fid
        let (vs, ca) ← evalArgs cm σ args
        if vs.length != f.params then none
        else
          let (o, cb) ← run cm p fuel f.body (callState σ vs)
          match o with
          | .returned (some v) σ' =>
              some (.normal (returnValueState σ σ' dst v),
                ca + cm.callCost args.length + cb + cm.setCost v.toNat)
          | .trapped σ' =>
              some (.trapped (returnState σ σ'), ca + cm.callCost args.length + cb)
          | .thrown tag values σ' =>
              some (.thrown tag values (returnState σ σ'), ca + cm.callCost args.length + cb)
          | _ => none
    | .ret none => some (.returned none σ, 0)
    | .ret (some e) => do
        let (v, c) ← e.eval cm σ
        some (.returned (some v) σ, c)
    | .throw tag args => do
        let (values, c) ← evalArgs cm σ args
        some (.thrown tag values σ, c + cm.branchCost)
    | .rethrow depth => do
        let (tag, values) ← σ.caughtExceptions[depth]?
        some (.thrown tag values σ, cm.branchCost)
    | .tryCatch body handlers catchAll => do
        let (o, c₁) ← run cm p fuel body σ
        match catchable o with
        | some (tag, values, σ') =>
            match handlers.find? (fun entry => entry.1 == tag) with
            | some (_, targets, handler) =>
                if targets.length != values.length then none
                else do
                  let (result, c₂) ← run cm p fuel handler
                    (bindException (catchState σ' tag values) targets values)
                  some (restoreCaught result σ'.caughtExceptions, c₁ + cm.branchCost + c₂)
            | none =>
                match catchAll with
                | some handler => do
                    let (result, c₂) ← run cm p fuel handler (catchState σ' tag values)
                    some (restoreCaught result σ'.caughtExceptions, c₁ + cm.branchCost + c₂)
                | none => some (.thrown tag values σ', c₁)
        | none => some (o, c₁)
    | .tryDelegate depth body => do
        let (o, c) ← run cm p fuel body σ
        match catchable o with
        | some (tag, values, σ') => some (.delegated (depth + 1) tag values σ', c)
        | none => some (o, c)
    | .resourceDecision dst =>
        some (.normal (resourceState σ dst), cm.setCost (resourceValue σ).toNat + cm.branchCost)

theorem run_sound (cm : CostModel w) (p : Program w) (fuel : Nat)
    (s : Stmt w) (σ : State w) (o : Outcome w) (c : Nat) :
    run cm p fuel s σ = some (o, c) → Exec cm p s σ o c := by
  intro h
  induction fuel generalizing s σ o c with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases s with
    | skip => cases h; exact .skip _
    | trap => cases h; exact .trap _
    | br n => cases h; exact .br _ _
    | resourceDecision dst => cases h; exact .resourceDecision _ _
    | set l e =>
      cases he : e.eval cm σ with
      | none => simp [run, he] at h
      | some x =>
        rcases x with ⟨v, cost⟩
        simp [run, he] at h
        rcases h with ⟨rfl, rfl⟩
        exact .set _ _ _ _ _ he
    | store a e =>
      cases ha : a.eval cm σ with
      | none => simp [run, ha] at h
      | some av =>
        rcases av with ⟨addr, ca⟩
        cases he : e.eval cm σ with
        | none => simp [run, ha, he] at h
        | some ev =>
          rcases ev with ⟨v, ce⟩
          simp [run, ha, he] at h
          rcases h with ⟨rfl, rfl⟩
          exact .store _ _ _ _ _ _ _ ha he
    | throw tag args =>
      cases ha : evalArgs cm σ args with
      | none => simp [run, ha] at h
      | some result =>
        rcases result with ⟨values, cost⟩
        simp [run, ha] at h
        rcases h with ⟨rfl, rfl⟩
        exact .throw _ _ _ _ _ ha
    | rethrow depth =>
      cases he : σ.caughtExceptions[depth]? with
      | none => simp [run, he] at h
      | some result =>
        rcases result with ⟨tag, values⟩
        simp [run, he] at h
        rcases h with ⟨rfl, rfl⟩
        exact .rethrow _ _ _ _ he
    | ret value =>
      cases value with
      | none => cases h; exact .retNone _
      | some e =>
        cases he : e.eval cm σ with
        | none => simp [run, he] at h
        | some result =>
          rcases result with ⟨v, cost⟩
          simp [run, he] at h
          rcases h with ⟨rfl, rfl⟩
          exact .retSome _ _ _ _ he
    | brIf e n =>
      cases he : e.eval cm σ with
      | none => simp [run, he] at h
      | some result =>
        rcases result with ⟨v, cost⟩
        by_cases hz : v = 0#w
        · simp [run, he, hz] at h
          rcases h with ⟨rfl, rfl⟩
          exact .brIfFalse _ _ _ _ _ he hz
        · simp [run, he, hz] at h
          rcases h with ⟨rfl, rfl⟩
          exact .brIfTrue _ _ _ _ _ he hz
    | seq a b =>
      cases ha : run cm p fuel a σ with
      | none => simp [run, ha] at h
      | some result =>
        rcases result with ⟨out, ca⟩
        have first := ih a σ out ca ha
        cases out with
        | normal σ' =>
          cases hb : run cm p fuel b σ' with
          | none => simp [run, ha, hb] at h
          | some result =>
            rcases result with ⟨out, cb⟩
            simp [run, ha, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .seqNormal _ _ _ _ _ _ _ first (ih _ _ _ _ hb)
        | broke n σ' =>
          simp [run, ha] at h
          rcases h with ⟨rfl, rfl⟩
          exact .seqBreak _ _ _ _ _ _ first
        | returned v σ' =>
          simp [run, ha] at h
          rcases h with ⟨rfl, rfl⟩
          exact .seqReturn _ _ _ _ _ _ first
        | trapped σ' =>
          simp [run, ha] at h
          rcases h with ⟨rfl, rfl⟩
          exact .seqTrap _ _ _ _ _ first
        | thrown tag values σ' =>
          simp [run, ha] at h
          rcases h with ⟨rfl, rfl⟩
          exact .seqThrow _ _ _ _ _ _ _ first
        | delegated depth tag values σ' =>
          simp [run, ha] at h
          rcases h with ⟨rfl, rfl⟩
          exact .seqDelegate _ _ _ _ _ _ _ _ first
    | ite e a b =>
      cases he : e.eval cm σ with
      | none => simp [run, he] at h
      | some result =>
        rcases result with ⟨v, ce⟩
        by_cases hz : v = 0#w
        · cases hb : run cm p fuel b σ with
          | none => simp [run, he, hz, hb] at h
          | some result =>
            rcases result with ⟨out, cb⟩
            simp [run, he, hz, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .iteFalse _ _ _ _ _ _ _ _ he hz (ih _ _ _ _ hb)
        · cases ha : run cm p fuel a σ with
          | none => simp [run, he, hz, ha] at h
          | some result =>
            rcases result with ⟨out, ca⟩
            simp [run, he, hz, ha] at h
            rcases h with ⟨rfl, rfl⟩
            exact .iteTrue _ _ _ _ _ _ _ _ he hz (ih _ _ _ _ ha)
    | block body =>
      cases hb : run cm p fuel body σ with
      | none => simp [run, hb] at h
      | some result =>
        rcases result with ⟨out, cost⟩
        have first := ih body σ out cost hb
        cases out with
        | normal σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .blockNormal _ _ _ _ first
        | broke depth σ' =>
          cases depth with
          | zero =>
            simp [run, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .blockBreakZero _ _ _ _ first
          | succ depth =>
            simp [run, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .blockBreakSucc _ _ _ _ _ first
        | returned v σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .blockReturn _ _ _ _ _ first
        | trapped σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .blockTrap _ _ _ _ first
        | thrown tag values σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .blockThrow _ _ _ _ _ _ first
        | delegated depth tag values σ' =>
          cases depth with
          | zero =>
            simp [run, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .blockDelegateHere _ _ _ _ _ _ first
          | succ depth =>
            simp [run, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .blockDelegateOuter _ _ _ _ _ _ _ first
    | loop body =>
      cases hb : run cm p fuel body σ with
      | none => simp [run, hb] at h
      | some result =>
        rcases result with ⟨out, cost⟩
        have first := ih body σ out cost hb
        cases out with
        | normal σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .loopNormal _ _ _ _ first
        | broke depth σ' =>
          cases depth with
          | zero =>
            cases hn : run cm p fuel (.loop body) σ' with
            | none => simp [run, hb, hn] at h
            | some result =>
              rcases result with ⟨out, cn⟩
              simp [run, hb, hn] at h
              rcases h with ⟨rfl, rfl⟩
              exact .loopAgain _ _ _ _ _ _ first (ih _ _ _ _ hn)
          | succ depth =>
            simp [run, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .loopBreak _ _ _ _ _ first
        | returned v σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .loopReturn _ _ _ _ _ first
        | trapped σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .loopTrap _ _ _ _ first
        | thrown tag values σ' =>
          simp [run, hb] at h
          rcases h with ⟨rfl, rfl⟩
          exact .loopThrow _ _ _ _ _ _ first
        | delegated depth tag values σ' =>
          cases depth with
          | zero =>
            simp [run, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .loopDelegateHere _ _ _ _ _ _ first
          | succ depth =>
            simp [run, hb] at h
            rcases h with ⟨rfl, rfl⟩
            exact .loopDelegateOuter _ _ _ _ _ _ _ first
    | tryDelegate depth body =>
      cases hb : run cm p fuel body σ with
      | none => simp [run, hb] at h
      | some result =>
        rcases result with ⟨out, cost⟩
        have first := ih body σ out cost hb
        cases hc : catchable out with
        | none =>
          simp [run, hb, hc] at h
          rcases h with ⟨rfl, rfl⟩
          exact .delegatePass _ _ _ _ _ first hc
        | some caught =>
          rcases caught with ⟨tag, values, σ'⟩
          simp [run, hb, hc] at h
          rcases h with ⟨rfl, rfl⟩
          exact .delegateCaught _ _ _ _ _ _ _ _ first hc
    | call fid args =>
      cases hf : p.funcs fid with
      | none => simp [run, hf] at h
      | some f =>
        cases ha : evalArgs cm σ args with
        | none => simp [run, hf, ha] at h
        | some result =>
          rcases result with ⟨vs, ca⟩
          by_cases harity : vs.length = f.params
          · cases hb : run cm p fuel f.body (callState σ vs) with
            | none => simp [run, hf, ha, harity, hb] at h
            | some result =>
              rcases result with ⟨out, cb⟩
              have bodyExec := ih f.body (callState σ vs) out cb hb
              cases out with
              | normal σ' =>
                simp [run, hf, ha, harity, hb] at h
                rcases h with ⟨rfl, rfl⟩
                exact .callNormal _ _ _ _ _ _ _ _ hf ha harity bodyExec
              | returned v σ' =>
                simp [run, hf, ha, harity, hb] at h
                rcases h with ⟨rfl, rfl⟩
                exact .callReturn _ _ _ _ _ _ _ _ _ hf ha harity bodyExec
              | trapped σ' =>
                simp [run, hf, ha, harity, hb] at h
                rcases h with ⟨rfl, rfl⟩
                exact .callTrap _ _ _ _ _ _ _ _ hf ha harity bodyExec
              | thrown tag values σ' =>
                simp [run, hf, ha, harity, hb] at h
                rcases h with ⟨rfl, rfl⟩
                exact .callThrow _ _ _ _ _ _ _ _ _ _ hf ha harity bodyExec
              | broke _ _ | delegated _ _ _ _ => simp [run, hf, ha, harity, hb] at h
          · simp [run, hf, ha, harity] at h
    | callAssign dst fid args =>
      cases hf : p.funcs fid with
      | none => simp [run, hf] at h
      | some f =>
        cases ha : evalArgs cm σ args with
        | none => simp [run, hf, ha] at h
        | some result =>
          rcases result with ⟨vs, ca⟩
          by_cases harity : vs.length = f.params
          · cases hb : run cm p fuel f.body (callState σ vs) with
            | none => simp [run, hf, ha, harity, hb] at h
            | some result =>
              rcases result with ⟨out, cb⟩
              have bodyExec := ih f.body (callState σ vs) out cb hb
              cases out with
              | returned v σ' =>
                cases v with
                | none => simp [run, hf, ha, harity, hb] at h
                | some v =>
                  simp [run, hf, ha, harity, hb] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact .callAssign _ _ _ _ _ _ _ _ _ _ hf ha harity bodyExec
              | trapped σ' =>
                simp [run, hf, ha, harity, hb] at h
                rcases h with ⟨rfl, rfl⟩
                exact .callAssignTrap _ _ _ _ _ _ _ _ _ hf ha harity bodyExec
              | thrown tag values σ' =>
                simp [run, hf, ha, harity, hb] at h
                rcases h with ⟨rfl, rfl⟩
                exact .callAssignThrow _ _ _ _ _ _ _ _ _ _ _ hf ha harity bodyExec
              | normal _ | broke _ _ | delegated _ _ _ _ => simp [run, hf, ha, harity, hb] at h
          · simp [run, hf, ha, harity] at h
    | tryCatch body handlers catchAll =>
      cases hb : run cm p fuel body σ with
      | none => simp [run, hb] at h
      | some result =>
        rcases result with ⟨out, cost⟩
        have first := ih body σ out cost hb
        cases hc : catchable out with
        | none =>
          simp [run, hb, hc] at h
          rcases h with ⟨rfl, rfl⟩
          exact .tryPass _ _ _ _ _ _ first hc
        | some caught =>
          rcases caught with ⟨tag, values, σ'⟩
          cases hh : handlers.find? (fun entry => entry.1 == tag) with
          | none =>
            cases catchAll with
            | none =>
              simp [run, hb, hc, hh] at h
              rcases h with ⟨rfl, rfl⟩
              exact .tryUncaught _ _ _ _ _ _ _ _ first hc hh
            | some handler =>
              cases hr : run cm p fuel handler (catchState σ' tag values) with
              | none => simp [run, hb, hc, hh, hr] at h
              | some result =>
                rcases result with ⟨o', c'⟩
                simp [run, hb, hc, hh, hr] at h
                rcases h with ⟨rfl, rfl⟩
                exact .tryCatchAll _ _ _ _ _ _ _ _ _ _ _ first hc hh (ih _ _ _ _ hr)
          | some entry =>
            rcases entry with ⟨entryTag, targets, handler⟩
            have ht : entryTag = tag := by
              simpa using List.find?_some hh
            subst entryTag
            by_cases arity : targets.length = values.length
            · cases hr : run cm p fuel handler
                (bindException (catchState σ' tag values) targets values) with
              | none => simp [run, hb, hc, hh, arity, hr] at h
              | some result =>
                rcases result with ⟨o', c'⟩
                simp [run, hb, hc, hh, arity, hr] at h
                rcases h with ⟨rfl, rfl⟩
                exact .tryHandled _ _ _ _ _ _ _ _ _ _ _ _ _ first hc hh arity (ih _ _ _ _ hr)
            · simp [run, hb, hc, hh, arity] at h

theorem run_complete (cm : CostModel w) (p : Program w) (s : Stmt w)
    (σ : State w) (o : Outcome w) (c : Nat) :
    Exec cm p s σ o c → ∃ fuel, run cm p fuel s σ = some (o, c) := by
  -- TODO: Induct on the derivation, using monotonicity in fuel.
  sorry

end Refine
