import Statements.Calibration

/-!
# Refutation of Subroutine 3.2 (`alg:lopsided`) & Theorem 5.1's Missing `+ O(1)` (Lead 4)

1. `algLopsidedCrash`: For Brier loss in `[0, 2]` and `η = 1/2 ∈ (0, 1/2]`, round 0 with
   `g₁(0) = 2, g₂(0) = 0` yields `δ₀ = -2`, forcing `s_t = 0` and `w_t = 0` for all `t ≥ 1`,
   which incurs linear regret `≥ 2T - 4` against expert 1 (refuting `O(√(T log T))`).
2. `thmCalibeatingNoConstRefutation`: Drops `+ O(1)` from Theorem 5.1; `C · ε² · T → 0` as
   `ε → 0` cannot upper-bound any positive loss gap `Δ > 0`.
-/

namespace Proofs.RefuteLopsidedAndThm5

open Statements

theorem algLopsidedCrash : Statements.AlgLopsidedCrashRefutation := by
  intro s₁ hs0 hs1 T hT
  -- Round 0: expert 1 incurs Brier loss 2 (predicts e_0, outcome e_1), expert 2 incurs 0.
  -- Rounds t ≥ 1: expert 1 incurs Brier loss 0 (predicts e_0, outcome e_0), expert 2 incurs 2.
  let g₁ : ℕ → ℝ := fun t => if t = 0 then 2 else 0
  let g₂ : ℕ → ℝ := fun t => if t = 0 then 0 else 2
  refine ⟨g₁, g₂, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · refine ⟨basisSimplex (0 : Fin 2), basisSimplex (1 : Fin 2), (1 : Fin 2), ?_, ?_⟩
      · simp [g₁, ht, brierLoss, basisSimplex, Fin.sum_univ_two]; norm_num
      · simp [g₂, ht, brierLoss, basisSimplex, Fin.sum_univ_two]
    · refine ⟨basisSimplex (0 : Fin 2), basisSimplex (1 : Fin 2), (0 : Fin 2), ?_, ?_⟩
      · simp [g₁, ht, brierLoss, basisSimplex, Fin.sum_univ_two]
      · simp [g₂, ht, brierLoss, basisSimplex, Fin.sum_univ_two]; norm_num
  · have hzero : ∀ t, 1 ≤ t → lopsidedState (1 / 2) s₁ g₁ g₂ t = 0 := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      induction k with
      | zero =>
        simp [lopsidedState, g₁, g₂]
      | succ k ih =>
        have hstep : lopsidedState (1 / 2) s₁ g₁ g₂ (k + 1 + 1) =
            lopsidedState (1 / 2) s₁ g₁ g₂ (k + 1) * (1 + (1 / 2 : ℝ) * (g₂ (k + 1) - g₁ (k + 1))) := rfl
        rw [hstep, ih (by omega), zero_mul]
    intro t ht
    refine ⟨hzero t ht, ?_⟩
    unfold lopsidedWeight
    rw [hzero t ht, zero_div]
  · -- Compute exact regret ≥ 2T - 4
    have hzero : ∀ t, 1 ≤ t → lopsidedWeight (1 / 2) s₁ g₁ g₂ t = 0 := by
      intro t ht
      have hs : lopsidedState (1 / 2) s₁ g₁ g₂ t = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
        induction k with
        | zero => simp [lopsidedState, g₁, g₂]
        | succ k ih =>
          have hstep : lopsidedState (1 / 2) s₁ g₁ g₂ (k + 1 + 1) =
              lopsidedState (1 / 2) s₁ g₁ g₂ (k + 1) * (1 + (1 / 2 : ℝ) * (g₂ (k + 1) - g₁ (k + 1))) := rfl
          rw [hstep, ih (by omega), zero_mul]
      unfold lopsidedWeight
      rw [hs, zero_div]
    have hTpos : 0 < T := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hTpos)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hsum1 : ∑ k ∈ Finset.range m, g₁ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [g₁]
    have hsumAlg : ∑ k ∈ Finset.range m,
        (lopsidedWeight (1 / 2) s₁ g₁ g₂ (k + 1) * g₁ (k + 1) +
         (1 - lopsidedWeight (1 / 2) s₁ g₁ g₂ (k + 1)) * g₂ (k + 1)) = 2 * (m : ℝ) := by
      have hterm : ∀ k ∈ Finset.range m,
          lopsidedWeight (1 / 2) s₁ g₁ g₂ (k + 1) * g₁ (k + 1) +
           (1 - lopsidedWeight (1 / 2) s₁ g₁ g₂ (k + 1)) * g₂ (k + 1) = 2 := by
        intro k _
        rw [hzero (k + 1) (by omega)]
        simp [g₁, g₂]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum1, hsumAlg]
    have hw0_nonneg : 0 ≤ lopsidedWeight (1 / 2) s₁ g₁ g₂ 0 := by
      unfold lopsidedWeight lopsidedState
      have hden : 0 < s₁ + 1 - s₁ := by linarith
      exact div_nonneg hs0.le hden.le
    have hg1_0 : g₁ 0 = 2 := rfl
    have hg2_0 : g₂ 0 = 0 := rfl
    rw [hg1_0, hg2_0]
    push_cast
    linarith

theorem thmCalibeatingNoConstRefutation : Statements.ThmCalibeatingCalibrationNoConstRefutation := by
  intro ⟨C, hC, hall⟩
  let ε : ℝ := min ((1 : ℝ) / 2) (1 / (2 * Real.sqrt C + 1))
  have hε0 : 0 < ε := by
    apply lt_min (by norm_num)
    apply div_pos one_pos
    linarith [Real.sqrt_nonneg C]
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hbound := hall 1 (le_refl 1) 1 one_pos (by norm_num) ε hε0 hε1
  have hε_le : ε ≤ 1 / (2 * Real.sqrt C + 1) := min_le_right _ _
  have hden_pos : 0 < 2 * Real.sqrt C + 1 := by linarith [Real.sqrt_nonneg C]
  have hsq : ε ^ 2 ≤ (1 / (2 * Real.sqrt C + 1)) ^ 2 :=
    pow_le_pow_left₀ hε0.le hε_le 2
  have hC_sq : C * (1 / (2 * Real.sqrt C + 1)) ^ 2 < 1 := by
    have hsqrt_sq : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC.le
    have h1 : C < (2 * Real.sqrt C + 1) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
      nlinarith [hsqrt_sq]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (sq_pos_of_pos hden_pos)]
    exact h1
  have hmul : C * ε ^ 2 * (1 : ℝ) ≤ C * (1 / (2 * Real.sqrt C + 1)) ^ 2 := by
    nlinarith
  norm_num at hbound
  linarith

end Proofs.RefuteLopsidedAndThm5
