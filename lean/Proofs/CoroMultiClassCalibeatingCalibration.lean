import Statements.Calibration

/-!
# Proof of Corollary 5.3 (`coro:multi-class-calibeating-calibration`)

Verifies the parameter choice `ε = (log T / T)^{1/(K+1)}` for `K ≥ 3` and `T ≥ 3`:
`0 < ε < 1`, `ε² T ≤ T^{(K-1)/(K+1)} · log T`, and `ε^{-(K-1)} ≤ T^{(K-1)/(K+1)}`.
-/

namespace Proofs.CoroMultiClassCalibeatingCalibration

open Statements

theorem main : Statements.CoroMultiClassCalibeatingCalibration := by
  intro K T hK hT
  have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hKp1_pos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hKm1_nonneg : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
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
  set ε : ℝ := (Real.log (T : ℝ) / (T : ℝ)) ^ ((1 : ℝ) / ((K : ℝ) + 1))
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hdiv_pos _
  have hε1 : ε < 1 := Real.rpow_lt_one hdiv_pos.le hdiv_lt1 (div_pos zero_lt_one hKp1_pos)
  refine ⟨hε0, hε1, ?_, ?_⟩
  · -- ε² · T = (log T)^{2/(K+1)} · T^{(K-1)/(K+1)} ≤ T^{(K-1)/(K+1)} · log T
    have hpow2 : ε ^ 2 = (Real.log (T : ℝ) / (T : ℝ)) ^ ((2 : ℝ) / ((K : ℝ) + 1)) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hdiv_pos.le]
      congr 1; ring
    rw [hpow2, Real.div_rpow hlog_pos.le hT_pos.le]
    have hT_comb : (Real.log (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1)) /
        (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1))) * (T : ℝ) =
        (T : ℝ) ^ (((K : ℝ) - 1) / ((K : ℝ) + 1)) *
          Real.log (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1)) := by
      have hsub : (T : ℝ) / (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1)) =
          (T : ℝ) ^ (((K : ℝ) - 1) / ((K : ℝ) + 1)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_sub hT_pos]
        congr 1
        field_simp [hKp1_pos.ne']
        ring
      calc (Real.log (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1)) /
            (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1))) * (T : ℝ)
          = ((T : ℝ) / (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1))) *
              Real.log (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1)) := by ring
        _ = (T : ℝ) ^ (((K : ℝ) - 1) / ((K : ℝ) + 1)) *
              Real.log (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1)) := by rw [hsub]
    rw [hT_comb]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hT_pos.le _)
    have hexp_le1 : (2 : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hKp1_pos]; linarith
    calc Real.log (T : ℝ) ^ ((2 : ℝ) / ((K : ℝ) + 1))
        ≤ Real.log (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hexp_le1
      _ = Real.log (T : ℝ) := Real.rpow_one _
  · -- ε^{-(K-1)} = (T / log T)^{(K-1)/(K+1)} ≤ T^{(K-1)/(K+1)}
    have hcast : ((-(K - 1 : ℤ) : ℤ) : ℝ) = -((K : ℝ) - 1) := by
      push_cast; ring
    rw [← Real.rpow_intCast ε (-(K - 1 : ℤ)), hcast, ← Real.rpow_mul hdiv_pos.le]
    have hmul : (1 : ℝ) / ((K : ℝ) + 1) * -((K : ℝ) - 1) = -(((K : ℝ) - 1) / ((K : ℝ) + 1)) := by ring
    rw [hmul, Real.rpow_neg hdiv_pos.le, ← Real.inv_rpow hdiv_pos.le, inv_div]
    apply Real.rpow_le_rpow (div_nonneg hT_pos.le hlog_pos.le) _ (div_nonneg hKm1_nonneg hKp1_pos.le)
    exact div_le_self hT_pos.le hlog_ge1

end Proofs.CoroMultiClassCalibeatingCalibration
