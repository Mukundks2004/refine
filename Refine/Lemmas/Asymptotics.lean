/-
This module provides asymptotic helpers and target two-parameter statements.
It is in the Lemma library layer and uses Mathlib `IsBigO` along `atTop`.
-/

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Refine

open Filter Asymptotics

theorem linearIsBigO (n : Nat) :
    IsBigO atTop (fun n : Nat => (n : ℝ)) (fun n : Nat => (n : ℝ)) := by
  exact isBigO_refl ..

theorem nlognIsBigO (n : Nat) :
    IsBigO atTop
      (fun n : Nat => (n : ℝ) * Real.log (n : ℝ))
      (fun n : Nat => (n : ℝ) * Real.log (n : ℝ)) := by
  exact isBigO_refl ..

theorem nLogLogToNLogN (k : Nat) :
    IsBigO atTop
      (fun n : Nat => (n : ℝ) * Real.log (n : ℝ) * (k : ℝ) +
        (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ))
      (fun n : Nat => (n : ℝ) * Real.log (n : ℝ) * ((k : ℝ) + Real.log (n : ℝ))) := by
  -- TODO: Establish the explicit equivalence for fixed k.
  sorry

end Refine
