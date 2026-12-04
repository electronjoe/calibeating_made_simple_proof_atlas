import Statements.MultiCalibeating

/-!
# Refutation of Corollaries 4.5 & 4.6 at `|Q| = 1` (Lead 3)

When every external forecaster outputs only a single distinct value (`|Q^(n)| ≤ 1`),
its refinement score collapses to the static hindsight minimum `bestConstLoss loss y`,
completely independent of `N`. Hence even a trivial constant predictor achieves
multi-calibeating excess loss bounded solely by `B · T` (for bounded losses) or `2 · T`
(for Brier loss), independent of `N` — refuting `Ω(√(T log N))` and `Ω(log N)` as `N → ∞`.
-/

namespace Proofs.RefuteSingleBinMultiLower

open Statements

/-- When `|Q| ≤ 1` and `T ≥ 1`, every external forecast is constant, so `refinementScore`
    equals the single static hindsight minimum `bestConstLoss`. -/
lemma refinementScore_card_le_one {K T : ℕ} (hT : 1 ≤ T)
    (loss : Simplex K → Fin K → ℝ) (q : Fin T → Simplex K) (y : Fin T → Fin K)
    (hcard : (distinctForecasts q).card ≤ 1) :
    refinementScore loss q y = bestConstLoss loss y := by
  letI := Classical.decEq (Simplex K)
  let t0 : Fin T := ⟨0, hT⟩
  have hq_const : ∀ t : Fin T, q t = q t0 := by
    intro t
    have hmem0 : q t0 ∈ distinctForecasts q := Finset.mem_image_of_mem q (Finset.mem_univ t0)
    have hmemt : q t ∈ distinctForecasts q := Finset.mem_image_of_mem q (Finset.mem_univ t)
    exact Finset.card_le_one_iff.mp hcard hmemt hmem0
  have hdist : distinctForecasts q = {q t0} := by
    ext v
    simp only [distinctForecasts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩; exact hq_const t
    · rintro rfl; exact ⟨t0, rfl⟩
  have hbin : binIndices q (q t0) = Finset.univ := by
    ext t
    simp only [binIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [hq_const t]
  unfold refinementScore bestConstLoss
  rw [hdist, Finset.sum_singleton, hbin]

/-- Trivial constant multi-calibeating algorithm outputting `basisSimplex 0` every round. -/
private def constMultiAlg {K N T : ℕ} (hK : 0 < K) : RandMultiAlg K N T where
  size := 1
  weight := fun _ => 1
  point := fun _ _ _ _ => basisSimplex ⟨0, hK⟩
  nonneg := fun _ => zero_le_one
  sum_eq_one := by simp

theorem refuteMultiBounded : Statements.CoroLowerBoundMultiBoundedRefutation := by
  intro ⟨K, hK, loss, B, c, _hProper, hBdd, hc, hLB⟩
  have hK0 : 0 < K := by omega
  -- Take T = 1, m = 1, and choose N large enough that c * √(log N) > B
  let M_target : ℝ := B / c + 1
  let N : ℕ := Nat.ceil (Real.exp (M_target ^ 2)) + 2
  have hN2 : 2 ≤ N := by omega
  rcases hLB 1 N 1 (le_refl 1) hN2 (le_refl 1) (constMultiAlg hK0) with ⟨q, y, n, _hcard, hbound⟩
  -- For bounded loss in [0, B] at T = 1, excess loss ≤ B
  have hexcess_le : expectedMultiCalibeatingExcess loss (constMultiAlg hK0) q y n ≤ B := by
    unfold expectedMultiCalibeatingExcess
    have hcum : finExpect (constMultiAlg hK0)
        (fun D => cumLoss loss (runDetMulti D q y) y) ≤ B := by
      unfold finExpect constMultiAlg cumLoss
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      exact (hBdd.2 _ _).2
    have href : 0 ≤ refinementScore loss (fun t => q t n) y := by
      unfold refinementScore
      apply Finset.sum_nonneg
      intro v _
      unfold subsetBestConstLoss
      split_ifs with hne
      · exact Finset.sum_nonneg fun t _ => (hBdd.2 _ _).1
      · exact le_rfl
    linarith
  have hlogN : M_target ^ 2 < Real.log (N : ℝ) := by
    have hNgt : Real.exp (M_target ^ 2) < (N : ℝ) := by
      have hceil : Real.exp (M_target ^ 2) ≤ (Nat.ceil (Real.exp (M_target ^ 2)) : ℝ) :=
        Nat.le_ceil _
      have hadd : (Nat.ceil (Real.exp (M_target ^ 2)) : ℝ) + 2 = (N : ℝ) := by
        dsimp [N]; push_cast; ring
      linarith
    have h := Real.log_lt_log (Real.exp_pos _) hNgt
    rwa [Real.log_exp] at h
  have hM_pos : 0 < M_target := by
    dsimp [M_target]
    have hdiv : 0 ≤ B / c := div_nonneg hBdd.1 hc.le
    linarith
  have hsqrt_gt : M_target < Real.sqrt ((1 : ℝ) * Real.log (N : ℝ)) := by
    rw [one_mul, ← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlogN
  have hterm2_nn : 0 ≤ Real.sqrt ((1 : ℝ) * (K : ℝ) * (1 : ℝ)) := Real.sqrt_nonneg _
  have hRHS_gt : B < c * (Real.sqrt ((1 : ℝ) * Real.log (N : ℝ)) +
      Real.sqrt ((1 : ℝ) * (K : ℝ) * (1 : ℝ))) := by
    have h1 : B < c * M_target := by
      dsimp [M_target]
      have : c * (B / c + 1) = B + c := by field_simp [hc.ne']
      linarith
    nlinarith
  norm_num at hbound hRHS_gt
  linarith

theorem refuteMultiBrierLog : Statements.CoroLowerBoundMultiBrierLogRefutation := by
  intro hAll
  rcases hAll 2 (le_refl 2) with ⟨c, hc, hLB⟩
  -- Take T = 2, m = 1, and choose N large enough that c * log N > 4
  let M_target : ℝ := 4 / c + 1
  let N : ℕ := Nat.ceil (Real.exp M_target) + 2
  have hN2 : 2 ≤ N := by omega
  rcases hLB 2 N 1 (by omega) hN2 (le_refl 1) (constMultiAlg (by omega)) with ⟨q, y, n, _hcard, hbound⟩
  -- For Brier loss at T = 2, cumulative loss ≤ 2 * 2 = 4 and refinementScore ≥ 0
  have hexcess_le : expectedMultiCalibeatingExcess brierLoss (constMultiAlg (by omega)) q y n ≤ 4 := by
    unfold expectedMultiCalibeatingExcess
    have hbrier_le2 : ∀ (p : Simplex 2) (yi : Fin 2), brierLoss p yi ≤ 2 := by
      intro p yi
      unfold brierLoss
      have h1 : ∀ k : Fin 2, (p.prob k - if k = yi then (1 : ℝ) else 0) ^ 2 ≤
          p.prob k + if k = yi then (1 : ℝ) else 0 := by
        intro k
        have hp0 := p.nonneg k
        have hp1 : p.prob k ≤ 1 := by
          have := Finset.single_le_sum (fun i _ => p.nonneg i) (Finset.mem_univ k)
          linarith [p.sum_eq_one]
        split_ifs <;> nlinarith
      calc ∑ k : Fin 2, (p.prob k - if k = yi then (1 : ℝ) else 0) ^ 2
          ≤ ∑ k : Fin 2, (p.prob k + if k = yi then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun k _ => h1 k
        _ = (∑ k : Fin 2, p.prob k) + (∑ k : Fin 2, if k = yi then (1 : ℝ) else 0) :=
            Finset.sum_add_distrib
        _ = 1 + 1 := by rw [p.sum_eq_one]; simp
        _ = 2 := by norm_num
    have hcum : finExpect (constMultiAlg (by omega))
        (fun D => cumLoss brierLoss (runDetMulti D q y) y) ≤ 4 := by
      unfold finExpect constMultiAlg cumLoss
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      calc ∑ t : Fin 2, brierLoss _ (y t)
          ≤ ∑ _t : Fin 2, (2 : ℝ) := Finset.sum_le_sum fun t _ => hbrier_le2 _ _
        _ = 4 := by norm_num
    have href : 0 ≤ refinementScore brierLoss (fun t => q t n) y := by
      unfold refinementScore
      apply Finset.sum_nonneg
      intro v _
      unfold subsetBestConstLoss
      split_ifs with hne
      · exact Finset.sum_nonneg fun t _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    linarith
  have hlogN : M_target < Real.log (N : ℝ) := by
    have hNgt : Real.exp M_target < (N : ℝ) := by
      have hceil : Real.exp M_target ≤ (Nat.ceil (Real.exp M_target) : ℝ) := Nat.le_ceil _
      have hadd : (Nat.ceil (Real.exp M_target) : ℝ) + 2 = (N : ℝ) := by
        dsimp [N]; push_cast; ring
      linarith
    have h := Real.log_lt_log (Real.exp_pos _) hNgt
    rwa [Real.log_exp] at h
  have hlog2_nn : 0 ≤ Real.log ((2 : ℝ) / (1 : ℝ)) := by
    rw [div_one]
    exact Real.log_nonneg (by norm_num)
  have hRHS_gt : 4 < c * (Real.log (N : ℝ) + (1 : ℝ) * Real.log ((2 : ℝ) / (1 : ℝ))) := by
    have h1 : 4 < c * M_target := by
      dsimp [M_target]
      have : c * (4 / c + 1) = 4 + c := by field_simp [hc.ne']
      linarith
    nlinarith
  norm_num at hbound hRHS_gt
  linarith

end Proofs.RefuteSingleBinMultiLower
