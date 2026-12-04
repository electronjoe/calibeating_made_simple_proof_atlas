import Statements.Calibeating
import Routine.MathHelpers

/-!
# Proof of Corollary 3.2 (`coro:upper-bound-bounded-loss`)

Instantiates Theorem 3.1 (`Statements.ThmUpperBound`) with the concave function
`α(x) = C √(K · x)` and simplifies `|Q| · C √(K · (T / |Q|)) = C √(|Q| · K · T)`.
-/

namespace Proofs.CoroUpperBoundBoundedLoss

open Statements

theorem main (hUpper : Statements.ThmUpperBound) : Statements.CoroUpperBoundBoundedLoss := by
  intro K T hT loss hProper B C _hBdd hC A hReg q y
  have hConcave := Routine.concaveOn_mul_sqrt_mul hC (Nat.cast_nonneg K)
  have hbound := hUpper hT loss hProper (fun x => C * Real.sqrt ((K : ℝ) * x)) hConcave A hReg q y
  set m : ℝ := ((distinctForecasts q).card : ℝ)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hQ_ne : (distinctForecasts q).Nonempty := by
    let _ := Classical.decEq (Simplex K)
    exact ⟨q ⟨0, hT⟩, Finset.mem_image.mpr ⟨⟨0, hT⟩, Finset.mem_univ _, rfl⟩⟩
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ_ne)
  have halg : m * (C * Real.sqrt ((K : ℝ) * ((T : ℝ) / m))) =
      C * Real.sqrt (m * (K : ℝ) * (T : ℝ)) := by
    have h1 : m * Real.sqrt ((K : ℝ) * ((T : ℝ) / m)) = Real.sqrt (m * (K : ℝ) * (T : ℝ)) := by
      have hsq : (m * Real.sqrt ((K : ℝ) * ((T : ℝ) / m))) ^ 2 = m * (K : ℝ) * (T : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hm_pos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ m * Real.sqrt ((K : ℝ) * ((T : ℝ) / m))), hsq]
    rw [← mul_assoc, mul_comm m C, mul_assoc, h1]
  linarith

end Proofs.CoroUpperBoundBoundedLoss
