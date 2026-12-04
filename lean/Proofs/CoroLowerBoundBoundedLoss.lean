import Statements.Calibeating
import Routine.MathHelpers

/-!
# Proof of Corollary 3.6 (`coro:lower-bound-bounded-loss`)

Instantiates Theorem 3.5 (`Statements.ThmLowerBound`) with `β(n) = c √(K · n)`.
-/

namespace Proofs.CoroLowerBoundBoundedLoss

open Statements

theorem main (hLower : Statements.ThmLowerBound) : Statements.CoroLowerBoundBoundedLoss := by
  intro K T m hm hmT loss hProper Q hQinj c hc hYao A
  have hMono : Monotone (fun n : ℕ => c * Real.sqrt ((K : ℝ) * (n : ℝ))) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ hc
    apply Real.sqrt_le_sqrt
    have habr : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  rcases hLower hm hmT loss hProper Q hQinj (fun n => c * Real.sqrt ((K : ℝ) * (n : ℝ)))
      hMono hYao A with ⟨q, y, hqQ, hbound⟩
  refine ⟨q, y, hqQ, ?_⟩
  have hfloor := Routine.nat_div_ge_half_real hm hmT
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_le :
      (c / Real.sqrt 2) * Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) ≤
        (m : ℝ) * (c * Real.sqrt ((K : ℝ) * ((T / m : ℕ) : ℝ))) := by
    have hinner : Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) / Real.sqrt 2 ≤
        (m : ℝ) * Real.sqrt ((K : ℝ) * ((T / m : ℕ) : ℝ)) := by
      have h1 : Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) / Real.sqrt 2 =
          (m : ℝ) * Real.sqrt ((K : ℝ) * ((T : ℝ) / (2 * (m : ℝ)))) := by
        have hsq : ((m : ℝ) * Real.sqrt ((K : ℝ) * ((T : ℝ) / (2 * (m : ℝ))))) ^ 2 =
            (m : ℝ) * (K : ℝ) * (T : ℝ) / 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hm_pos.ne']
        rw [← Real.sqrt_div (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) * Real.sqrt ((K : ℝ) * ((T : ℝ) / (2 * (m : ℝ))))), hsq]
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ hm_pos.le
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg K)
    have hrhs : (c / Real.sqrt 2) * Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) =
        c * (Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) / Real.sqrt 2) := by ring
    rw [hrhs]
    nlinarith
  linarith

end Proofs.CoroLowerBoundBoundedLoss
