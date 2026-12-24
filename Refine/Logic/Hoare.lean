/-
This module is a cost-annotated Hoare-triple interface.
It is in the Proof tools layer. Basic rules are stated; application proofs are TODO.
-/

import Refine.Core.Semantics

namespace Refine

def Triple (cm : CostModel w) (P : State w → Prop)
    (s : Stmt w) (Q : State w → Prop) (bound : Nat) : Prop :=
  ∀ σ, P σ → ∀ σ' c, Exec cm s σ (.normal σ') c → c ≤ bound ∧ Q σ'

theorem skipRule (P : State w → Prop) (cm : CostModel w) :
    Triple cm P (.skip) P 0 := by
  intro σ h σ' c hc
  cases hc
  exact ⟨by simp, h⟩

theorem seqRule (cm : CostModel w) (P Q R : State w → Prop)
    (s₁ s₂ : Stmt w) (b₁ b₂ : Nat)
    (h₁ : Triple cm P s₁ Q b₁) (h₂ : Triple cm Q s₂ R b₂) :
    Triple cm P (.seq s₁ s₂) R (b₁ + b₂) := by
  intro σ hp σ' c hc
  sorry

theorem consequence (cm : CostModel w)
    (P P' Q Q' : State w → Prop) (s : Stmt w) (b b' : Nat)
    (hP : ∀ σ, P σ → P' σ) (hQ : ∀ σ, Q' σ → Q σ)
    (hb : b ≤ b') (h : Triple cm P' s Q' b) :
    Triple cm P s Q b' := by
  intro σ hp σ' c hc
  have hp' : P' σ := hP σ hp
  rcases h σ hp' σ' c hc with ⟨hc', hq'⟩
  exact ⟨Nat.le_trans hc' hb, hQ σ' hq'⟩

end Refine
