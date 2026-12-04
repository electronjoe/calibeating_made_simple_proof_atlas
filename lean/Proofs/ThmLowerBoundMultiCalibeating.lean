import Statements.MultiCalibeating

/-!
# Proof of Theorem 4.4 (`thm:lower bound-multi-calibeating`)

Two reductions prove `max φ lam ≤ sup_{q, y, n} excess`:
1. Given `M`, view it directly as an `N`-experts algorithm `E := M`; on the hard experts
   instance `(pExp, y, n)`, properness yields `R_T(pExp^(n), y) ≤ L_T(pExp^(n), y)`, so
   multi-calibeating excess dominates experts regret `≥ lam`.
2. Given `M`, duplicate a single forecaster `q^(n) := q` across all `n : Fin N` to form a
   single-forecaster calibeating algorithm `A`; its hard instance `(q, y)` yields excess `≥ φ`.
-/

namespace Proofs.ThmLowerBoundMultiCalibeating

open Statements

private lemma refinementScore_le_cumLoss {K T : ℕ}
    (loss : Simplex K → Fin K → ℝ) (hProper : IsProperLoss loss)
    (q : Fin T → Simplex K) (y : Fin T → Fin K) :
    refinementScore loss q y ≤ cumLoss loss q y := by
  letI := Classical.decEq (Simplex K)
  have hpart : cumLoss loss q y =
      ∑ v ∈ distinctForecasts q, ∑ t ∈ binIndices q v, loss v (y t) := by
    unfold cumLoss binIndices
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := distinctForecasts q) (g := q)
      (fun t _ => Finset.mem_image_of_mem q (Finset.mem_univ t))]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [hpart, refinementScore]
  apply Finset.sum_le_sum
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨t0, _, hqt0⟩
  have hne : (binIndices q v).Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqt0⟩⟩
  unfold subsetBestConstLoss
  rw [dif_pos hne]
  -- Properness: `∑_{t ∈ S} ℓ(ρ_S, y_t) = |S| · ℓ(ρ_S, ρ_S) ≤ |S| · ℓ(v, ρ_S) = ∑_{t ∈ S} ℓ(v, y_t)`
  have hsum_eq : ∀ u : Simplex K,
      ∑ t ∈ binIndices q v, loss u (y t) =
        ((binIndices q v).card : ℝ) * expectedLoss loss u (subsetEmpDist (binIndices q v) hne y) := by
    intro u
    unfold expectedLoss subsetEmpDist subsetEmpDistProb
    dsimp only
    rw [Finset.mul_sum]
    have hcard : ((binIndices q v).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
    have hterm : ∀ k : Fin K,
        ((binIndices q v).card : ℝ) *
          (((∑ t ∈ binIndices q v, if y t = k then (1 : ℝ) else 0) / ((binIndices q v).card : ℝ)) *
            loss u k) =
        ∑ t ∈ binIndices q v, (if y t = k then loss u k else 0) := by
      intro k
      have h1 : ((binIndices q v).card : ℝ) *
          (((∑ t ∈ binIndices q v, if y t = k then (1 : ℝ) else 0) / ((binIndices q v).card : ℝ)) *
            loss u k) =
          (∑ t ∈ binIndices q v, if y t = k then (1 : ℝ) else 0) * loss u k := by
        field_simp [hcard]
      rw [h1, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp
  rw [hsum_eq (subsetEmpDist (binIndices q v) hne y), hsum_eq v]
  exact mul_le_mul_of_nonneg_left (hProper (subsetEmpDist (binIndices q v) hne y) v)
    (Nat.cast_nonneg _)

theorem main : Statements.ThmLowerBoundMultiCalibeating := by
  intro K N T m hN loss hProper φ lam hCalib hExp M
  by_cases hcmp : lam ≤ φ
  · -- Branch 1: Duplicate single forecaster across all `N` coordinates
    let A : RandCalibeatingAlg K T := {
      size := M.size
      weight := M.weight
      point := fun i t qh yh => M.point i t (fun s _ => qh s) yh
      nonneg := M.nonneg
      sum_eq_one := M.sum_eq_one
    }
    rcases hCalib A with ⟨q, y, hcard, hphi⟩
    let qN : Fin T → Fin N → Simplex K := fun t _ => q t
    refine ⟨qN, y, ⟨0, hN⟩, fun _ => hcard, ?_⟩
    rw [max_eq_left hcmp]
    unfold expectedMultiCalibeatingExcess
    exact hphi
  · -- Branch 2: Identify multi-calibeating algorithm `M` with an experts algorithm
    have hlt : φ ≤ lam := le_of_not_ge hcmp
    rcases hExp M with ⟨pExp, y, n, hcard, hlam⟩
    refine ⟨pExp, y, n, hcard, ?_⟩
    rw [max_eq_right hlt]
    unfold expectedMultiCalibeatingExcess
    unfold expectedExpertRegret at hlam
    have hR := refinementScore_le_cumLoss loss hProper (fun t => pExp t n) y
    linarith

end Proofs.ThmLowerBoundMultiCalibeating
