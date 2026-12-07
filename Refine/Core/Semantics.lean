/-
This module gives expression evaluation, a big-step `Exec` relation, and a fuel interpreter.
It is in the Core model layer. Structured block and loop rules are implemented for the
block/loop/br subset; soundness and completeness proofs remain as stated lemmas.
-/

import Refine.Core.CostModel
import Refine.Core.State

namespace Refine

def Expr.eval (cm : CostModel w) : Expr w → State w → Option (BitVec w × Nat)
  | .const c, _ => some (c, cm.constCost c.toNat)
  | .get l, σ => some (σ.locals l, cm.getCost (σ.locals l).toNat)
  | .bin op e₁ e₂, σ => do
      let (a, c₁) ← e₁.eval cm σ
      let (b, c₂) ← e₂.eval cm σ
      if cm.allowed op then
        some (op.eval w a b, c₁ + c₂ + cm.binCost op a.toNat b.toNat)
      else
        none
  | .load e, σ => do
      let (addr, c) ← e.eval cm σ
      let v := σ.mem addr
      some (v, c + cm.loadCost addr.toNat v.toNat)

inductive Exec {w : Nat} (cm : CostModel w) : Stmt w → State w → Outcome w → Nat → Prop where
  | skip (σ : State w) :
      @Exec w cm .skip σ (.normal σ) 0
  | set (l : Local) (e : Expr w) (σ σ' : State w) (v : BitVec w) (c : Nat)
      (he : e.eval cm σ = some (v, c)) :
      @Exec w cm (.set l e) σ
        (.normal { σ with locals := fun k => if k = l then v else σ.locals k }) c
  | store (e₁ e₂ : Expr w) (σ : State w) (addr val : BitVec w) (c₁ c₂ : Nat)
      (h₁ : e₁.eval cm σ = some (addr, c₁))
      (h₂ : e₂.eval cm σ = some (val, c₂)) :
      @Exec w cm (.store e₁ e₂) σ
        (.normal { σ with mem := fun a => if a = addr then val else σ.mem a })
        (c₁ + c₂ + cm.storeCost addr.toNat val.toNat)
  | seqNormal (s₁ s₂ : Stmt w) (σ σ₁ : State w) (o₂ : Outcome w)
      (c₁ c₂ : Nat)
      (h₁ : @Exec w cm s₁ σ (.normal σ₁) c₁)
      (h₂ : @Exec w cm s₂ σ₁ o₂ c₂) :
      @Exec w cm (.seq s₁ s₂) σ o₂ (c₁ + c₂)
  | seqAbrupt (s₁ s₂ : Stmt w) (σ : State w) (o₁ : Outcome w)
      (c₁ : Nat)
      (h₁ : @Exec w cm s₁ σ o₁ c₁)
      (habrupt : match o₁ with
        | .normal _ => False
        | _ => True) :
      @Exec w cm (.seq s₁ s₂) σ o₁ c₁
  | iteTrue (e : Expr w) (a b : Stmt w) (σ : State w)
      (v : BitVec w) (c c' : Nat) (o : Outcome w)
      (he : e.eval cm σ = some (v, c))
      (hv : v ≠ 0)
      (h : @Exec w cm a σ o c') :
      @Exec w cm (.ite e a b) σ o (c + c' + cm.branchCost)
  | iteFalse (e : Expr w) (a b : Stmt w) (σ : State w)
      (v : BitVec w) (c c' : Nat) (o : Outcome w)
      (he : e.eval cm σ = some (v, c))
      (hv : v = 0)
      (h : @Exec w cm b σ o c') :
      @Exec w cm (.ite e a b) σ o (c + c' + cm.branchCost)
  | block (b : Stmt w) (σ : State w) (o : Outcome w) (c : Nat)
      (h : @Exec w cm b σ o c) :
      @Exec w cm (.block b) σ
        (match o with
          | .broke 0 σ₁ => .normal σ₁
          | .broke n σ₁ => if n > 0 then .broke (n - 1) σ₁ else .broke 0 σ₁
          | .normal σ₁ => .normal σ₁
          | .returned v σ₁ => .returned v σ₁) c
  | loop (b : Stmt w) (σ : State w) (o : Outcome w) (c : Nat)
      (h : @Exec w cm b σ o c) :
      @Exec w cm (.loop b) σ o c
  | br (n : Nat) (σ : State w) :
      @Exec w cm (.br n) σ (.broke n σ) cm.branchCost
  | brIfTrue (e : Expr w) (n : Nat) (σ : State w)
      (v : BitVec w) (c : Nat)
      (he : e.eval cm σ = some (v, c)) (hv : v ≠ 0) :
      @Exec w cm (.brIf e n) σ (.broke n σ) (c + cm.branchCost)
  | brIfFalse (e : Expr w) (n : Nat) (σ : State w)
      (v : BitVec w) (c : Nat)
      (he : e.eval cm σ = some (v, c)) (hv : v = 0) :
      @Exec w cm (.brIf e n) σ (.normal σ) (c + cm.branchCost)
  | call (fid : Nat) (args : List (Expr w)) (σ : State w) (c : Nat) :
      @Exec w cm (.call fid args) σ (.normal σ) (c + cm.callCost args.length)
  | ret (e : Option (Expr w)) (σ : State w) (c : Nat) (v : Option (BitVec w))
      (hv : match e with
        | none => v = none ∧ c = 0
        | some expr => ∃ vc, expr.eval cm σ = some (vc, c) ∧ v = some vc) :
      @Exec w cm (.ret e) σ (.returned v σ) c

partial def run {w : Nat} (cm : CostModel w) (fuel : Nat) :
    Stmt w → State w → Option (Outcome w × Nat) :=
  fun s σ =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match s with
      | .skip => some (.normal σ, 0)
      | .set l e => do
          let (v, c) ← e.eval cm σ
          let σ' : State w :=
            { σ with locals := fun k => if k = l then v else σ.locals k }
          some (.normal σ', c + cm.setCost v.toNat)
      | .store e₁ e₂ => do
          let (addr, c₁) ← e₁.eval cm σ
          let (val, c₂) ← e₂.eval cm σ
          let σ' : State w :=
            { σ with mem := fun a => if a = addr then val else σ.mem a }
          some (.normal σ', c₁ + c₂ + cm.storeCost addr.toNat val.toNat)
      | .seq s₁ s₂ => do
          let (o₁, c₁) ← run cm fuel s₁ σ
          match o₁ with
          | .normal σ₁ =>
              let (o₂, c₂) ← run cm fuel s₂ σ₁
              some (o₂, c₁ + c₂)
          | _ => some (o₁, c₁)
      | .ite e a b => do
          let (v, c) ← e.eval cm σ
          let (o, c') ← run cm fuel (if v = 0 then b else a) σ
          some (o, c + c' + cm.branchCost)
      | .block b => do
          let (o, c) ← run cm fuel b σ
          match o with
          | .broke 0 σ₁ => some (.normal σ₁, c)
          | .broke n σ₁ => some (.broke (n - 1) σ₁, c)
          | _ => some (o, c)
      | .loop b =>
          let rec spin (remaining : Nat) (s : State w) (acc : Nat) :
              Option (Outcome w × Nat) :=
            match remaining with
            | 0 => none
            | n + 1 =>
                match run cm n b s with
                | none => none
                | some (.normal s₁, c) => spin n s₁ (acc + c)
                | some (.broke 0 s₁, c) => spin n s₁ (acc + c)
                | some (.broke 1 s₁, c) => some (.normal s₁, acc + c)
                | some (o, c) => some (o, acc + c)
          spin fuel σ 0
      | .br n => some (.broke n σ, cm.branchCost)
      | .brIf e n => do
          let (v, c) ← e.eval cm σ
          if v = 0 then some (.normal σ, c + cm.branchCost)
          else some (.broke n σ, c + cm.branchCost)
      | .call _ args => some (.normal σ, cm.callCost args.length)
      | .ret e =>
          match e with
          | none => some (.returned none σ, 0)
          | some expr => do
              let (v, c) ← expr.eval cm σ
              some (.returned (some v) σ, c)

theorem run_sound (cm : CostModel w) (fuel : Nat) (s : Stmt w)
    (σ σ₀ : State w) (c : Nat) :
    run cm fuel s σ = some (.normal σ₀, c) →
      @Exec w cm s σ (.normal σ₀) c := by
  sorry

theorem run_complete (cm : CostModel w) (s : Stmt w)
    (σ : State w) (o : Outcome w) (c : Nat)
    (h : @Exec w cm s σ o c) :
    ∃ fuel, run cm fuel s σ = some (o, c) := by
  sorry

end Refine
