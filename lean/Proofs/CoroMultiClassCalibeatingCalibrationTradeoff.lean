import Statements.Calibration

/-!
# Proof of Corollary 5.4 (`coro:multi-class-calibeating-calibration-tradeoff`)

Verifies the exact tradeoff curve `ε = T^{(x-1)/2}` for `K ≥ 3`, `T ≥ 2`, and
`x ∈ ((K-3)/(K-1), (K-1)/(K+1)]`.
-/

namespace Proofs.CoroMultiClassCalibeatingCalibrationTradeoff

open Statements

theorem main : Statements.CoroMultiClassCalibeatingCalibrationTradeoff := by
  intro K T hK hT x hxLow hxHigh
  have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT_gt1 : (1 : ℝ) < (T : ℝ) := by linarith
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hKp1_pos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hx_lt1 : x < 1 := by
    have hfrac : ((K : ℝ) - 1) / ((K : ℝ) + 1) < 1 := by
      rw [div_lt_one hKp1_pos]; linarith
    linarith
  set ε : ℝ := (T : ℝ) ^ ((x - 1) / 2)
  set calibExp : ℝ := ((K : ℝ) - 1) * (1 - x) / 2
  refine ⟨Real.rpow_pos_of_pos hT_pos _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ε < 1 since T > 1 and (x - 1) / 2 < 0
    exact Real.rpow_lt_one_of_one_lt_of_neg hT_gt1 (by linarith)
  · -- ε² · T = T^x
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hT_pos.le]
    conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos]
    congr 1; ring
  · -- ε^{-(K-1)} = T^{(K-1)(1-x)/2}
    have hcast : ((-(K - 1 : ℤ) : ℤ) : ℝ) = -((K : ℝ) - 1) := by
      push_cast; ring
    rw [← Real.rpow_intCast ε (-(K - 1 : ℤ)), hcast, ← Real.rpow_mul hT_pos.le]
    congr 1; ring
  · -- 1/2 ≤ (K-1)(1-x)/2
    have h1mx : 2 / ((K : ℝ) + 1) ≤ 1 - x := by
      have h1 : 1 - ((K : ℝ) - 1) / ((K : ℝ) + 1) = 2 / ((K : ℝ) + 1) := by
        field_simp [hKp1_pos.ne']; ring
      linarith
    have hprod : ((K : ℝ) - 1) * (2 / ((K : ℝ) + 1)) ≤ ((K : ℝ) - 1) * (1 - x) :=
      mul_le_mul_of_nonneg_left h1mx hKm1_pos.le
    have hge1 : 1 ≤ ((K : ℝ) - 1) * (2 / ((K : ℝ) + 1)) := by
      have h2 : ((K : ℝ) - 1) * (2 / ((K : ℝ) + 1)) = (2 * (K : ℝ) - 2) / ((K : ℝ) + 1) := by ring
      rw [h2, one_le_div hKp1_pos]
      linarith
    dsimp [calibExp]
    linarith
  · -- (K-1)(1-x)/2 < 1
    have h1 : ((K : ℝ) - 3) < x * ((K : ℝ) - 1) := (div_lt_iff₀ hKm1_pos).mp hxLow
    dsimp [calibExp]
    linarith
  · -- x ≤ (K-1)(1-x)/2
    have h1 : x * ((K : ℝ) + 1) ≤ (K : ℝ) - 1 := (le_div_iff₀ hKp1_pos).mp hxHigh
    dsimp [calibExp]
    linarith

end Proofs.CoroMultiClassCalibeatingCalibrationTradeoff
