-- This file is yours. Regeneration never overwrites it.
import Refine.Workspace.LinearSearch.Generated

namespace Refine.Workspace.LinearSearch

open Refine.HighLevel

private def indexAt (s : State) : Int :=
  (s.readMemory (Address.local 4 0)).scalar

private def lengthAt (s : State) : Int :=
  (s.readMemory (Address.local 0 0)).scalar

private def rank (n : Nat) (s : State) : Nat :=
  ((n : Int) - indexAt s).toNat

theorem complexity : Flow.HasComplexity unitCost program growth := by
  apply Flow.complexity_of_boundFrom (fun n => 3 + (3 + (3 + ((4 + (6 + (n + 1) * 27)) + 4)))) 77 1
  · intro n
    unfold program
    have henv : EnvBound [] [] := by simp [EnvBound]
    refine Flow.BoundFrom.atom_then (post := fun s => lengthAt s = n) _ _ henv ?_ ?_
    · intro s _
      simp [lengthAt, run, Scalar.eval, Pointer.eval, SignedIndex.eval]
    refine Flow.BoundFrom.atom_then (post := fun s => lengthAt s = n) _ _ henv ?_ ?_
    · intro s hs
      simpa [lengthAt, run, Pointer.eval, State.readLocal_writeLocal_other] using hs
    refine Flow.BoundFrom.atom_then (post := fun s => lengthAt s = n) _ _ henv ?_ ?_
    · intro s hs
      simpa [lengthAt, run, Scalar.eval, Pointer.eval, State.readLocal_writeLocal_other] using hs
    refine Flow.BoundFrom.seq ?_
      (fun f s r _ h => (Flow.CostBound.of_staticBudget henv (by rfl)).sound f s r h)
    refine Flow.seq_cost_le _ _ _ _ _ _ (fun s => lengthAt s = n ∧ indexAt s = 0)
      4 (6 + (n + 1) * 27) ?_ ?_
    · intro fuel s r hs he
      cases fuel with
      | zero => simp [Flow.execute] at he
      | succ fuel =>
        cases fuel <;> simp [Flow.execute] at he
        subst r
        simp_all [lengthAt, indexAt, Flow.Result.addCost, run, Scalar.eval, Pointer.eval,
          State.readLocal_writeLocal_other, refine_cost]
    · intro fuel s r ⟨hlen, hindex⟩ he
      have hc := Flow.loop_control_cost_le unitCost n [] _ _ _ (fun s => lengthAt s = n)
        (rank n) 14 6
        (by
          intro f t iteration _ _ h
          exact (Flow.CostBound.of_staticBudget henv (by rfl)).sound f _ iteration h)
        (by
          intro f t iteration next ht htest hbody hn hstep
          have guard : indexAt t < (n : Int) := by
            change (if indexAt t < lengthAt t then (1 : Int) else 0) ≠ 0 at htest
            rw [ht] at htest
            simpa using htest
          have same : iteration.state = t := by
            cases f with
            | zero => simp [Flow.execute] at hbody
            | succ f =>
              cases f with
              | zero => simp [Flow.execute] at hbody
              | succ f =>
                simp only [Flow.execute] at hbody
                split at hbody
                · cases f with
                  | zero => simp [Flow.execute] at hbody
                  | succ f =>
                    cases f with
                    | zero => simp [Flow.execute] at hbody
                    | succ f =>
                      cases f <;> simp [Flow.execute, Flow.Result.addCost] at hbody
                      subst iteration
                      simp at hn
                · cases f <;> simp [Flow.execute, Flow.Result.addCost] at hbody
                  subst iteration
                  rfl
          cases f <;> simp [Flow.execute] at hstep
          subst next
          simp only [lengthAt] at ht
          simp only [indexAt] at guard
          simp [same, lengthAt, indexAt, rank, run, Scalar.eval, Pointer.eval,
            State.readLocal_writeLocal_other, refine_cost, ht]
          omega)
        fuel s r hlen he
      simpa [rank, hindex, refine_cost] using hc
  · intro n hn
    simp [growth]
    omega

end Refine.Workspace.LinearSearch
