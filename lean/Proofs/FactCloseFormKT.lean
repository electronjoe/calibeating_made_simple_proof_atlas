import Statements.Calibration

/-!
# Proof of Fact C.2, Part 1 (`lmm:close-form-calibration`, `K_T` identity)

For Brier loss `ℓ(p, y) = ∑_k (p_k - e_y(k))²`, expanding the square around the empirical
conditional distribution `ρ^v_T` on each bin `v ∈ distinctForecasts p` proves
`K_T(p, y) = ∑_{v ∈ Q} ∑_{t : p_t = v} ∑_k (v_k - ρ^v_T(k))²`.
-/

namespace Proofs.FactCloseFormKT

open Statements

theorem main : Statements.FactCloseFormKT := by
  intro K T p y
  letI := Classical.decEq (Simplex K)
  unfold calError refinementScore
  have hpart : cumLoss brierLoss p y =
      ∑ v ∈ distinctForecasts p, ∑ t ∈ binIndices p v, brierLoss v (y t) := by
    unfold cumLoss binIndices
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := distinctForecasts p) (g := p)
      (fun t _ => Finset.mem_image_of_mem p (Finset.mem_univ t))]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [hpart, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨t0, _, hpt0⟩
  have hne : (binIndices p v).Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt0⟩⟩
  unfold subsetBestConstLoss
  rw [dif_pos hne]
  -- Pointwise algebraic decomposition around ρ^v_T(k):
  -- (v_k - e_y(k))² - (ρ_k - e_y(k))² = (v_k - ρ_k)² + 2 (v_k - ρ_k) (ρ_k - e_y(k))
  -- and ∑_{t ∈ binIndices p v} (ρ_k - e_{y_t}(k)) = 0!
  unfold brierLoss
  rw [← Finset.sum_sub_distrib]
  have hswap1 :
      ∑ t ∈ binIndices p v,
        ((∑ k : Fin K, (v.prob k - if k = y t then (1 : ℝ) else 0) ^ 2) -
         (∑ k : Fin K, ((subsetEmpDist (binIndices p v) hne y).prob k -
           if k = y t then (1 : ℝ) else 0) ^ 2)) =
      ∑ k : Fin K, ∑ t ∈ binIndices p v,
        ((v.prob k - if k = y t then (1 : ℝ) else 0) ^ 2 -
         ((subsetEmpDist (binIndices p v) hne y).prob k -
           if k = y t then (1 : ℝ) else 0) ^ 2) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  rw [hswap1]
  have hswap2 :
      ∑ _t ∈ binIndices p v, ∑ k : Fin K, (v.prob k - empOutcomeProb p y v k) ^ 2 =
        ∑ k : Fin K, ∑ _t ∈ binIndices p v, (v.prob k - empOutcomeProb p y v k) ^ 2 :=
    Finset.sum_comm
  rw [hswap2]
  apply Finset.sum_congr rfl
  intro k _
  set ρ : ℝ := empOutcomeProb p y v k
  have hρ_eq : (subsetEmpDist (binIndices p v) hne y).prob k = ρ := rfl
  simp_rw [hρ_eq]
  have hexpand : ∀ t ∈ binIndices p v,
      (v.prob k - if k = y t then (1 : ℝ) else 0) ^ 2 -
        (ρ - if k = y t then (1 : ℝ) else 0) ^ 2 =
      (v.prob k - ρ) ^ 2 +
        2 * (v.prob k - ρ) * (ρ - if k = y t then (1 : ℝ) else 0) := by
    intro t _
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero : ∑ t ∈ binIndices p v, (ρ - if k = y t then (1 : ℝ) else 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((binIndices p v).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
    have hsum_ind : ∑ t ∈ binIndices p v, (if k = y t then (1 : ℝ) else 0) =
        ∑ t ∈ binIndices p v, (if y t = k then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : k = y t
      · simp [h]
      · have h' : y t ≠ k := Ne.symm h
        simp [h, h']
    rw [hsum_ind]
    dsimp [ρ, empOutcomeProb, subsetEmpDistProb]
    field_simp [hcard]
    ring
  rw [hzero, mul_zero, add_zero]

end Proofs.FactCloseFormKT
