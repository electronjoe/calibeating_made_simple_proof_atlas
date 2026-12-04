import Statements.Calibration

/-!
# Proof of Corollary 5.2 (`coro:binary-calibeating-calibration`)

Verifies the exact parameter choice `ε = √(log T / T)` for `K = 2` and `T ≥ 3`:
`0 < ε < 1`, `ε² T = log T`, and `ε^{-(2-1)} ≤ √T`.
-/

namespace Proofs.CoroBinaryCalibeatingCalibration

open Statements

theorem main : Statements.CoroBinaryCalibeatingCalibration := by
  intro T hT
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (T : ℝ) := by
    have hexp_inv : (5 : ℝ) / 6 ≤ Real.exp (-((1 : ℝ) / 6)) := by
      have h := Real.add_one_le_exp (-((1 : ℝ) / 6))
      linarith
    have hexp_sixth : Real.exp ((1 : ℝ) / 6) ≤ (6 : ℝ) / 5 := by
      have hpos : 0 < Real.exp ((1 : ℝ) / 6) := Real.exp_pos _
      rw [Real.exp_neg] at hexp_inv
      have hmul : (5 : ℝ) / 6 * Real.exp ((1 : ℝ) / 6) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hexp_inv hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    have he : Real.exp 1 ≤ (T : ℝ) := by
      have h1 : Real.exp 1 = (Real.exp ((1 : ℝ) / 6)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp ((1 : ℝ) / 6)) ^ 6 ≤ ((6 : ℝ) / 5) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_sixth 6
      rw [h1]
      linarith [show ((6 : ℝ) / 5) ^ 6 ≤ 3 by norm_num]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (T : ℝ) := by linarith
  have hlog_lt_T : Real.log (T : ℝ) < (T : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hT_pos
    linarith
  have hdiv_pos : 0 < Real.log (T : ℝ) / (T : ℝ) := div_pos hlog_pos hT_pos
  have hdiv_lt1 : Real.log (T : ℝ) / (T : ℝ) < 1 := (div_lt_one hT_pos).mpr hlog_lt_T
  refine ⟨Real.sqrt_pos.mpr hdiv_pos, ?_, ?_, ?_⟩
  · calc Real.sqrt (Real.log (T : ℝ) / (T : ℝ)) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hdiv_pos.le hdiv_lt1
      _ = 1 := Real.sqrt_one
  · rw [Real.sq_sqrt hdiv_pos.le]
    field_simp [hT_pos.ne']
  · change (Real.sqrt (Real.log (T : ℝ) / (T : ℝ))) ^ (-(1 : ℤ)) ≤ Real.sqrt (T : ℝ)
    rw [zpow_neg_one]
    have hsqrt_pos : 0 < Real.sqrt (Real.log (T : ℝ) / (T : ℝ)) := Real.sqrt_pos.mpr hdiv_pos
    rw [inv_le_iff_one_le_mul₀' hsqrt_pos]
    have hmul : Real.sqrt (Real.log (T : ℝ) / (T : ℝ)) * Real.sqrt (T : ℝ) =
        Real.sqrt (Real.log (T : ℝ)) := by
      rw [← Real.sqrt_mul hdiv_pos.le]
      congr 1
      field_simp [hT_pos.ne']
    rw [hmul]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.log (T : ℝ)) := Real.sqrt_le_sqrt hlog_ge1

end Proofs.CoroBinaryCalibeatingCalibration
