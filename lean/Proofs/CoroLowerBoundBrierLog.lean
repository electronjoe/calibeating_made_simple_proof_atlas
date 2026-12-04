import Statements.Calibeating
import Routine.MathHelpers

/-!
# Proof of Corollary 3.7 (`coro:lower-bound-brier-log`)

Instantiates Theorem 3.5 (`Statements.ThmLowerBound`) with `β(n) = c · log(n + 1)`
and uses `log(⌊T/m⌋ + 1) ≥ (1/2) log(T/m)` for `T ≥ 4m`.
-/

namespace Proofs.CoroLowerBoundBrierLog

open Statements

theorem main (hLower : Statements.ThmLowerBound) : Statements.CoroLowerBoundBrierLog := by
  intro K T m hm hmT loss hProper Q hQinj c hc hYao A
  have hMono : Monotone (fun n : ℕ => c * Real.log ((n : ℝ) + 1)) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ hc
    apply Real.log_le_log (by positivity)
    have habr : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  rcases hLower hm (by omega) loss hProper Q hQinj (fun n => c * Real.log ((n : ℝ) + 1))
      hMono hYao A with ⟨q, y, hqQ, hbound⟩
  refine ⟨q, y, hqQ, ?_⟩
  have hlog := Routine.log_div_ge_half hm hmT
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmul : (c / 2) * (m : ℝ) * Real.log ((T : ℝ) / (m : ℝ)) ≤
      (m : ℝ) * (c * Real.log (((T / m : ℕ) : ℝ) + 1)) := by
    have hcm : 0 ≤ c * (m : ℝ) := mul_nonneg hc hm_nonneg
    nlinarith
  linarith

end Proofs.CoroLowerBoundBrierLog
