import Statements.Calibration
import Routine.MathHelpers

/-!
# Probability-1 Refutation of Fact C.2 (`K̃_T`), Lemma C.3, and Lemma C.1 (Lead 1)

1. `refuteFactCloseFormTildeKT`: Under the manuscript's literal `min_σ` definition of
   `K̃_T` (`appendix_calibeating_calibration.tex:94`), `K̃_T^{lit} ≤ 0` (witnessed by `σ = id`),
   whereas the RHS `∑_t ∑_p P_t(p) ‖p - ρ̃^p‖²` is strictly positive (`= 1/2` on `p = (1/2, 1/2), y = e_0`).
2. `refuteSingleClass` & `refuteMultiClass`: Even AFTER fixing `min_σ` to the intended `max_σ`,
   the single-coin-flip counterexample at `K = 2, M = 2, T = 10000, δ = 1/2, γ = 1/10000`
   satisfies `K̃_T(0) = 1/10000`, `K̃_T = 2/10000`, while with probability 1 (for BOTH coin
   outcomes!) `K_T(0) ≥ 2499 > 539 > 6 K̃_T(0) + 96 M log(4M/δ)` and
   `K_T ≥ 4998 > 1345 > 6 K̃_T + 96 K M log(4KM/δ)`.
-/

namespace Proofs.RefuteExAnteToExPost

open Statements

/-- Binary simplex vector `(p0, 1 - p0)` for `p0 ∈ [0, 1]`. -/
private def binSimplex (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) : Simplex 2 where
  prob := fun k => if k = (0 : Fin 2) then p0 else 1 - p0
  nonneg := fun k => by fin_cases k <;> simp <;> linarith
  sum_eq_one := by simp [Fin.sum_univ_two]

/-- Refutation of literal Fact C.2 (`lmm:close-form-calibration`): `K̃_T^{lit} ≤ 0 < 1/2`. -/
theorem refuteFactCloseFormTildeKT : Statements.FactCloseFormTildeKTRefutation := by
  intro ⟨_, hTilde⟩
  let z0 : Simplex 2 := binSimplex (1 / 2) (by norm_num) (by norm_num)
  let z : Fin 1 → Simplex 2 := fun _ => z0
  let alg : FinDist (Fin 1 → Simplex 2) := {
    size := 1
    weight := fun _ => 1
    point := fun _ _ => z0
    nonneg := fun _ => zero_le_one
    sum_eq_one := by simp
  }
  let y : Fin 1 → Fin 2 := fun _ => 0
  have hzInj : Function.Injective z := fun a b _ => Subsingleton.elim a b
  have hGrid : ∀ idx : Fin alg.size, ∀ t : Fin 1, ∃ i : Fin 1, alg.point idx t = z i :=
    fun _ _ => ⟨0, rfl⟩
  have heq := hTilde z hzInj alg hGrid y
  -- LHS ≤ 0 because σ = id gives 0 and the range is bounded below by -2
  have hLHS : tildeCalErrorLiteralMin alg y ≤ 0 := by
    unfold tildeCalErrorLiteralMin
    have hbdd : BddBelow (Set.range (fun σ : Simplex 2 → Simplex 2 =>
        finExpect alg (fun p => cumLoss brierLoss p y - cumLoss brierLoss (fun t => σ (p t)) y))) := by
      refine ⟨-2, ?_⟩
      rintro _ ⟨σ, rfl⟩
      unfold finExpect alg cumLoss brierLoss
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      have h1 : 0 ≤ ∑ k : Fin 2, (z0.prob k - if k = (0 : Fin 2) then (1 : ℝ) else 0) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : ∑ k : Fin 2, ((σ z0).prob k - if k = (0 : Fin 2) then (1 : ℝ) else 0) ^ 2 ≤ 2 := by
        have hp0 := (σ z0).nonneg 0
        have hp1 := (σ z0).nonneg 1
        have hsum := (σ z0).sum_eq_one
        simp [Fin.sum_univ_two] at hsum ⊢
        nlinarith
      linarith
    have h0mem : (0 : ℝ) ∈ Set.range (fun σ : Simplex 2 → Simplex 2 =>
        finExpect alg (fun p => cumLoss brierLoss p y - cumLoss brierLoss (fun t => σ (p t)) y)) :=
      ⟨id, by simp [finExpect, alg]⟩
    exact csInf_le hbdd h0mem
  -- RHS = 1/2 > 0
  have hRHS : tildeCalErrorMax alg z y = 1 / 2 := by
    unfold tildeCalErrorMax tildeCalErrorCoord tildeRho marginalGridProb finProb
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, alg, z, z0, y,
      binSimplex, Fin.sum_univ_two, ite_true, one_mul, div_one]
    norm_num
  linarith

-- ============================================================================
-- Shared Probability-1 Coin-Flip Counterexample for Lemma C.3 and Lemma C.1
-- ============================================================================

private def T_ce : ℕ := 10000
private def halfT : ℕ := 5000
private noncomputable def gamma_ce : ℝ := (1 : ℝ) / 10000

private noncomputable def z_ce : Fin 2 → Simplex 2
  | ⟨0, _⟩ => binSimplex ((1 : ℝ) / 2 + gamma_ce)
      (by unfold gamma_ce; norm_num) (by unfold gamma_ce; norm_num)
  | ⟨1, _⟩ => binSimplex ((1 : ℝ) / 2 - gamma_ce)
      (by unfold gamma_ce; norm_num) (by unfold gamma_ce; norm_num)

private lemma z_ce_ne : z_ce 0 ≠ z_ce 1 := by
  intro h
  have h0 : (z_ce 0).prob 0 = (z_ce 1).prob 0 := congrArg (fun s => s.prob 0) h
  simp [z_ce, binSimplex, gamma_ce] at h0
  norm_num at h0

private lemma z_ce_inj : Function.Injective z_ce := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact False.elim (z_ce_ne hab)
  · exact False.elim (z_ce_ne hab.symm)
  · rfl

private def y_ce : Fin T_ce → Fin 2 :=
  fun t => if t.val < halfT then 0 else 1

private noncomputable def p_ce0 : Fin T_ce → Simplex 2 :=
  fun t => if t.val < halfT then z_ce 0 else z_ce 1

private noncomputable def p_ce1 : Fin T_ce → Simplex 2 :=
  fun t => if t.val < halfT then z_ce 1 else z_ce 0

private noncomputable def alg_ce : FinDist (Fin T_ce → Simplex 2) where
  size := 2
  weight := fun _ => (1 : ℝ) / 2
  point := fun idx => if idx = (0 : Fin 2) then p_ce0 else p_ce1
  nonneg := fun _ => by norm_num
  sum_eq_one := by norm_num

private lemma alg_ce_grid :
    ∀ idx : Fin alg_ce.size, ∀ t : Fin T_ce, ∃ i : Fin 2, alg_ce.point idx t = z_ce i := by
  intro idx t
  fin_cases idx
  · dsimp [alg_ce, p_ce0]
    split_ifs <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  · dsimp [alg_ce, p_ce1]
    split_ifs <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]

private lemma card_lt_halfT :
    (Finset.univ.filter (fun t : Fin T_ce => t.val < halfT)).card = halfT := by
  have hbij : (Finset.univ.filter (fun t : Fin T_ce => t.val < halfT)).card =
      (Finset.univ : Finset (Fin halfT)).card := by
    refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro s _
      exact ⟨⟨s.val, by have := s.isLt; unfold halfT T_ce at *; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_ge_halfT :
    (Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT)).card = halfT := by
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T_ce)))
    (p := fun t : Fin T_ce => t.val < halfT)
  rw [card_lt_halfT, Finset.card_univ, Fintype.card_fin] at hcomp
  unfold T_ce halfT at *
  omega

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; rfl
  | _ + 2 => omega

private lemma finProb_eq_zero_of_forall_not {α : Type*} (μ : FinDist α) (P : α → Prop)
    (h : ∀ i : Fin μ.size, ¬ P (μ.point i)) : finProb μ P = 0 := by
  unfold finProb
  exact Finset.sum_eq_zero fun i _ => if_neg (h i)

private lemma marginal_ce (t : Fin T_ce) (i : Fin 2) :
    marginalGridProb alg_ce z_ce t i = (1 : ℝ) / 2 := by
  unfold marginalGridProb finProb
  letI := Classical.decPred (fun p : Fin T_ce → Simplex 2 => p t = z_ce i)
  change ∑ j : Fin 2, (if alg_ce.point j t = z_ce i then alg_ce.weight j else 0) = 1 / 2
  rw [Fin.sum_univ_two]
  have hp0 : alg_ce.point (0 : Fin 2) = p_ce0 := rfl
  have hp1 : alg_ce.point (1 : Fin 2) = p_ce1 := rfl
  have hw0 : alg_ce.weight (0 : Fin 2) = 1 / 2 := rfl
  have hw1 : alg_ce.weight (1 : Fin 2) = 1 / 2 := rfl
  simp only [hp0, hp1, hw0, hw1]
  rcases fin2_cases i with rfl | rfl
  · by_cases ht : t.val < halfT
    · simp [p_ce0, p_ce1, ht, z_ce_ne.symm]
    · simp [p_ce0, p_ce1, ht, z_ce_ne.symm]
  · by_cases ht : t.val < halfT
    · simp [p_ce0, p_ce1, ht, z_ce_ne]
    · simp [p_ce0, p_ce1, ht, z_ce_ne]

private lemma tildeRho_ce (i k : Fin 2) : tildeRho alg_ce z_ce y_ce i k = (1 : ℝ) / 2 := by
  unfold tildeRho
  simp_rw [marginal_ce]
  have hden : ∑ _t : Fin T_ce, ((1 : ℝ) / 2) = (halfT : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold T_ce halfT; norm_num
  rw [hden]
  rcases fin2_cases k with rfl | rfl
  · have hnum : ∑ t : Fin T_ce, (if y_ce t = (0 : Fin 2) then (1 : ℝ) else 0) * ((1 : ℝ) / 2) =
        (halfT : ℝ) * ((1 : ℝ) / 2) := by
      rw [← Finset.sum_mul]
      have hc : ∑ t : Fin T_ce, (if y_ce t = (0 : Fin 2) then (1 : ℝ) else 0) = (halfT : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq : Finset.univ.filter (fun t : Fin T_ce => y_ce t = (0 : Fin 2)) =
            Finset.univ.filter (fun t : Fin T_ce => t.val < halfT) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_ce]
          by_cases ht : t.val < halfT
          · simp [ht]
          · simp [ht]
        rw [heq, card_lt_halfT]
      rw [hc]
    rw [hnum]
    have hpos : (halfT : ℝ) ≠ 0 := by unfold halfT; norm_num
    field_simp [hpos]
  · have hnum : ∑ t : Fin T_ce, (if y_ce t = (1 : Fin 2) then (1 : ℝ) else 0) * ((1 : ℝ) / 2) =
        (halfT : ℝ) * ((1 : ℝ) / 2) := by
      rw [← Finset.sum_mul]
      have hc : ∑ t : Fin T_ce, (if y_ce t = (1 : Fin 2) then (1 : ℝ) else 0) = (halfT : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq : Finset.univ.filter (fun t : Fin T_ce => y_ce t = (1 : Fin 2)) =
            Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_ce]
          by_cases ht : t.val < halfT
          · simp [ht]
          · simp [ht]; omega
        rw [heq, card_ge_halfT]
      rw [hc]
    rw [hnum]
    have hpos : (halfT : ℝ) ≠ 0 := by unfold halfT; norm_num
    field_simp [hpos]

private lemma tildeCalErrorCoord_ce (k : Fin 2) :
    tildeCalErrorCoord alg_ce z_ce y_ce k = (1 : ℝ) / 10000 := by
  unfold tildeCalErrorCoord
  simp_rw [marginal_ce, tildeRho_ce]
  simp only [Fin.sum_univ_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases fin2_cases k with rfl | rfl <;>
    simp [z_ce, binSimplex, gamma_ce, T_ce] <;> norm_num

private lemma tildeCalErrorMax_ce : tildeCalErrorMax alg_ce z_ce y_ce = (2 : ℝ) / 10000 := by
  unfold tildeCalErrorMax
  simp [Fin.sum_univ_two, tildeCalErrorCoord_ce]
  norm_num

private lemma binIndices_p_ce0_0 :
    binIndices p_ce0 (z_ce 0) = Finset.univ.filter (fun t : Fin T_ce => t.val < halfT) := by
  let _ := Classical.decEq (Simplex 2)
  ext t
  simp only [binIndices, p_ce0, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ht : t.val < halfT <;> simp [ht, z_ce_ne.symm]

private lemma binIndices_p_ce0_1 :
    binIndices p_ce0 (z_ce 1) = Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT) := by
  let _ := Classical.decEq (Simplex 2)
  ext t
  simp only [binIndices, p_ce0, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ht : t.val < halfT
  · simp [if_pos ht, ht, z_ce_ne]
  · simp [if_neg ht, ht]

private lemma binIndices_p_ce1_0 :
    binIndices p_ce1 (z_ce 0) = Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT) := by
  let _ := Classical.decEq (Simplex 2)
  ext t
  simp only [binIndices, p_ce1, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ht : t.val < halfT
  · simp [if_pos ht, ht, z_ce_ne.symm]
  · simp [if_neg ht, ht]

private lemma binIndices_p_ce1_1 :
    binIndices p_ce1 (z_ce 1) = Finset.univ.filter (fun t : Fin T_ce => t.val < halfT) := by
  let _ := Classical.decEq (Simplex 2)
  ext t
  simp only [binIndices, p_ce1, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ht : t.val < halfT <;> simp [ht, z_ce_ne]

private lemma empOutcome_lt (k : Fin 2) :
    subsetEmpDistProb (Finset.univ.filter (fun t : Fin T_ce => t.val < halfT)) y_ce k =
      if k = 0 then 1 else 0 := by
  unfold subsetEmpDistProb
  rw [card_lt_halfT]
  rcases fin2_cases k with rfl | rfl
  · have hsum : ∑ t ∈ Finset.univ.filter (fun t : Fin T_ce => t.val < halfT),
        (if y_ce t = (0 : Fin 2) then (1 : ℝ) else 0) = (halfT : ℝ) := by
      have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin T_ce => t.val < halfT),
          (if y_ce t = (0 : Fin 2) then (1 : ℝ) else 0) = 1 := by
        intro t ht
        have hlt : t.val < halfT := (Finset.mem_filter.mp ht).2
        simp [y_ce, hlt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_lt_halfT, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hpos : (halfT : ℝ) ≠ 0 := by unfold halfT; norm_num
    simp [div_self hpos]
  · have hsum : ∑ t ∈ Finset.univ.filter (fun t : Fin T_ce => t.val < halfT),
        (if y_ce t = (1 : Fin 2) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hlt : t.val < halfT := (Finset.mem_filter.mp ht).2
      simp [y_ce, hlt]
    rw [hsum, zero_div]
    simp

private lemma empOutcome_ge (k : Fin 2) :
    subsetEmpDistProb (Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT)) y_ce k =
      if k = 1 then 1 else 0 := by
  unfold subsetEmpDistProb
  rw [card_ge_halfT]
  rcases fin2_cases k with rfl | rfl
  · have hsum : ∑ t ∈ Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT),
        (if y_ce t = (0 : Fin 2) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hge : ¬ t.val < halfT := (Finset.mem_filter.mp ht).2
      simp [y_ce, hge]
    rw [hsum, zero_div]
    simp
  · have hsum : ∑ t ∈ Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT),
        (if y_ce t = (1 : Fin 2) then (1 : ℝ) else 0) = (halfT : ℝ) := by
      have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin T_ce => ¬ t.val < halfT),
          (if y_ce t = (1 : Fin 2) then (1 : ℝ) else 0) = 1 := by
        intro t ht
        have hge : ¬ t.val < halfT := (Finset.mem_filter.mp ht).2
        simp [y_ce, hge]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ge_halfT, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hpos : (halfT : ℝ) ≠ 0 := by unfold halfT; norm_num
    simp [div_self hpos]

private lemma calErrorCoord_p_ce0 (k : Fin 2) :
    2499 ≤ calErrorCoord z_ce p_ce0 y_ce k := by
  let _ := Classical.decEq (Simplex 2)
  unfold calErrorCoord empOutcomeProb
  rw [Fin.sum_univ_two, binIndices_p_ce0_0, binIndices_p_ce0_1, empOutcome_lt, empOutcome_ge]
  have hsum0 : ∑ t : Fin T_ce, (if p_ce0 t = z_ce 0 then
      ((z_ce 0).prob k - if k = (0 : Fin 2) then (1 : ℝ) else 0) ^ 2 else 0) =
      (halfT : ℝ) * ((z_ce 0).prob k - if k = (0 : Fin 2) then (1 : ℝ) else 0) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun t : Fin T_ce => p_ce0 t = z_ce 0) =
        binIndices p_ce0 (z_ce 0) := rfl
    rw [hf, binIndices_p_ce0_0, card_lt_halfT]
  have hsum1 : ∑ t : Fin T_ce, (if p_ce0 t = z_ce 1 then
      ((z_ce 1).prob k - if k = (1 : Fin 2) then (1 : ℝ) else 0) ^ 2 else 0) =
      (halfT : ℝ) * ((z_ce 1).prob k - if k = (1 : Fin 2) then (1 : ℝ) else 0) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun t : Fin T_ce => p_ce0 t = z_ce 1) =
        binIndices p_ce0 (z_ce 1) := rfl
    rw [hf, binIndices_p_ce0_1, card_ge_halfT]
  rw [hsum0, hsum1]
  rcases fin2_cases k with rfl | rfl <;>
    simp [z_ce, binSimplex, gamma_ce, halfT] <;> norm_num

private lemma calErrorCoord_p_ce1 (k : Fin 2) :
    2499 ≤ calErrorCoord z_ce p_ce1 y_ce k := by
  let _ := Classical.decEq (Simplex 2)
  unfold calErrorCoord empOutcomeProb
  rw [Fin.sum_univ_two, binIndices_p_ce1_0, binIndices_p_ce1_1, empOutcome_ge, empOutcome_lt]
  have hsum0 : ∑ t : Fin T_ce, (if p_ce1 t = z_ce 0 then
      ((z_ce 0).prob k - if k = (1 : Fin 2) then (1 : ℝ) else 0) ^ 2 else 0) =
      (halfT : ℝ) * ((z_ce 0).prob k - if k = (1 : Fin 2) then (1 : ℝ) else 0) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun t : Fin T_ce => p_ce1 t = z_ce 0) =
        binIndices p_ce1 (z_ce 0) := rfl
    rw [hf, binIndices_p_ce1_0, card_ge_halfT]
  have hsum1 : ∑ t : Fin T_ce, (if p_ce1 t = z_ce 1 then
      ((z_ce 1).prob k - if k = (0 : Fin 2) then (1 : ℝ) else 0) ^ 2 else 0) =
      (halfT : ℝ) * ((z_ce 1).prob k - if k = (0 : Fin 2) then (1 : ℝ) else 0) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun t : Fin T_ce => p_ce1 t = z_ce 1) =
        binIndices p_ce1 (z_ce 1) := rfl
    rw [hf, binIndices_p_ce1_1, card_lt_halfT]
  rw [hsum0, hsum1]
  rcases fin2_cases k with rfl | rfl <;>
    simp [z_ce, binSimplex, gamma_ce, halfT] <;> norm_num

/-- Probability-1 refutation of Lemma C.3 (`lmm:single-class-calibration-conversion`). -/
theorem refuteSingleClass : Statements.LmmSingleClassCalibrationConversionRefutation := by
  intro hLemma
  have hprob := hLemma (K := 2) (T := T_ce) (M := 2) (le_refl 2) (by norm_num)
    (by unfold T_ce; norm_num) z_ce z_ce_inj alg_ce alg_ce_grid y_ce (0 : Fin 2)
    ((1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hrhs_lt :
      6 * tildeCalErrorCoord alg_ce z_ce y_ce (0 : Fin 2) +
        96 * (2 : ℝ) * Real.log (4 * (2 : ℝ) / ((1 : ℝ) / 2)) < 2499 := by
    rw [tildeCalErrorCoord_ce]
    have hlog16 : Real.log (4 * (2 : ℝ) / ((1 : ℝ) / 2)) = 4 * Real.log 2 := by
      have h16 : 4 * (2 : ℝ) / ((1 : ℝ) / 2) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]; norm_num
    rw [hlog16]
    linarith [Routine.log_two_lt_point_seven]
  have hfail0 : ¬ (calErrorCoord z_ce p_ce0 y_ce 0 ≤
      6 * tildeCalErrorCoord alg_ce z_ce y_ce 0 +
        96 * (2 : ℝ) * Real.log (4 * (2 : ℝ) / ((1 : ℝ) / 2))) :=
    not_le.mpr (lt_of_lt_of_le hrhs_lt (calErrorCoord_p_ce0 0))
  have hfail1 : ¬ (calErrorCoord z_ce p_ce1 y_ce 0 ≤
      6 * tildeCalErrorCoord alg_ce z_ce y_ce 0 +
        96 * (2 : ℝ) * Real.log (4 * (2 : ℝ) / ((1 : ℝ) / 2))) :=
    not_le.mpr (lt_of_lt_of_le hrhs_lt (calErrorCoord_p_ce1 0))
  have hprob0 : finProb alg_ce (fun p => calErrorCoord z_ce p y_ce 0 ≤
      6 * tildeCalErrorCoord alg_ce z_ce y_ce 0 +
        96 * (2 : ℝ) * Real.log (4 * (2 : ℝ) / ((1 : ℝ) / 2))) = 0 := by
    apply finProb_eq_zero_of_forall_not
    intro idx
    rcases fin2_cases idx with rfl | rfl
    · exact hfail0
    · exact hfail1
  push_cast at hprob
  rw [hprob0] at hprob
  norm_num at hprob

/-- Helper: `calError brierLoss p y = ∑ k, calErrorCoord z_ce p y k` for both `p_ce0` and `p_ce1`. -/
private lemma calError_ge_4998_of_ce (p : Fin T_ce → Simplex 2)
    (hdist : ∀ v : Simplex 2, v ∈ distinctForecasts p ↔ v = z_ce 0 ∨ v = z_ce 1)
    (h0 : 2499 ≤ calErrorCoord z_ce p y_ce 0)
    (h1 : 2499 ≤ calErrorCoord z_ce p y_ce 1) :
    4998 ≤ calError brierLoss p y_ce := by
  letI := Classical.decEq (Simplex 2)
  have hdist_eq : distinctForecasts p = {z_ce 0, z_ce 1} := by
    ext v
    rw [hdist v, Finset.mem_insert, Finset.mem_singleton]
  have hKT : calError brierLoss p y_ce =
      ∑ k : Fin 2, calErrorCoord z_ce p y_ce k := by
    unfold calError refinementScore
    have hpart : cumLoss brierLoss p y_ce =
        ∑ v ∈ distinctForecasts p, ∑ t ∈ binIndices p v, brierLoss v (y_ce t) := by
      unfold cumLoss binIndices
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := distinctForecasts p) (g := p)
        (fun t _ => Finset.mem_image_of_mem p (Finset.mem_univ t))]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    rw [hpart, ← Finset.sum_sub_distrib]
    have hbin_eq : ∀ v ∈ distinctForecasts p,
        (∑ t ∈ binIndices p v, brierLoss v (y_ce t)) -
          subsetBestConstLoss brierLoss (binIndices p v) y_ce =
        ∑ k : Fin 2, ∑ _t ∈ binIndices p v, (v.prob k - empOutcomeProb p y_ce v k) ^ 2 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨t0, _, hpt0⟩
      have hne : (binIndices p v).Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt0⟩⟩
      unfold subsetBestConstLoss brierLoss
      rw [dif_pos hne, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      set ρ : ℝ := empOutcomeProb p y_ce v k
      have hρ : (subsetEmpDist (binIndices p v) hne y_ce).prob k = ρ := rfl
      simp_rw [hρ]
      have hexp : ∀ t ∈ binIndices p v,
          (v.prob k - if k = y_ce t then (1 : ℝ) else 0) ^ 2 -
            (ρ - if k = y_ce t then (1 : ℝ) else 0) ^ 2 =
          (v.prob k - ρ) ^ 2 + 2 * (v.prob k - ρ) * (ρ - if k = y_ce t then (1 : ℝ) else 0) := by
        intro t _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hzero : ∑ t ∈ binIndices p v, (ρ - if k = y_ce t then (1 : ℝ) else 0) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((binIndices p v).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
        have hsym : ∑ t ∈ binIndices p v, (if k = y_ce t then (1 : ℝ) else 0) =
            ∑ t ∈ binIndices p v, (if y_ce t = k then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro t _
          by_cases h : k = y_ce t
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h)]
        rw [hsym]
        dsimp [ρ, empOutcomeProb, subsetEmpDistProb]
        field_simp [hcard]; ring
      rw [hzero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hbin_eq, Finset.sum_comm, hdist_eq]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_pair z_ce_ne]
    unfold calErrorCoord
    rw [Fin.sum_univ_two]
    have h0' : ∑ _t ∈ binIndices p (z_ce 0), ((z_ce 0).prob k - empOutcomeProb p y_ce (z_ce 0) k) ^ 2 =
        ∑ t : Fin T_ce, if p t = z_ce 0 then ((z_ce 0).prob k - empOutcomeProb p y_ce (z_ce 0) k) ^ 2 else 0 := by
      rw [← Finset.sum_filter]; rfl
    have h1' : ∑ _t ∈ binIndices p (z_ce 1), ((z_ce 1).prob k - empOutcomeProb p y_ce (z_ce 1) k) ^ 2 =
        ∑ t : Fin T_ce, if p t = z_ce 1 then ((z_ce 1).prob k - empOutcomeProb p y_ce (z_ce 1) k) ^ 2 else 0 := by
      rw [← Finset.sum_filter]; rfl
    rw [h0', h1']
  rw [hKT, Fin.sum_univ_two]
  linarith

/-- Probability-1 refutation of Lemma C.1 (`lmm:multi-class-exante-to-expost`). -/
theorem refuteMultiClass : Statements.LmmMultiClassExAnteToExPostRefutation := by
  intro hLemma
  have hprob := hLemma (K := 2) (T := T_ce) (M := 2) (le_refl 2) (by norm_num)
    (by unfold T_ce; norm_num) z_ce z_ce_inj alg_ce alg_ce_grid y_ce
    ((1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hdist0 : ∀ v : Simplex 2, v ∈ distinctForecasts p_ce0 ↔ v = z_ce 0 ∨ v = z_ce 1 := by
    intro v
    simp only [distinctForecasts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [p_ce0]
      split_ifs <;> [left; right] <;> rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by unfold T_ce; norm_num⟩, by simp [p_ce0, halfT]⟩
      · exact ⟨⟨5000, by unfold T_ce; norm_num⟩, by simp [p_ce0, halfT]⟩
  have hdist1 : ∀ v : Simplex 2, v ∈ distinctForecasts p_ce1 ↔ v = z_ce 0 ∨ v = z_ce 1 := by
    intro v
    simp only [distinctForecasts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [p_ce1]
      split_ifs <;> [right; left] <;> rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨5000, by unfold T_ce; norm_num⟩, by simp [p_ce1, halfT]⟩
      · exact ⟨⟨0, by unfold T_ce; norm_num⟩, by simp [p_ce1, halfT]⟩
  have hKT0 : 4998 ≤ calError brierLoss p_ce0 y_ce :=
    calError_ge_4998_of_ce p_ce0 hdist0 (calErrorCoord_p_ce0 0) (calErrorCoord_p_ce0 1)
  have hKT1 : 4998 ≤ calError brierLoss p_ce1 y_ce :=
    calError_ge_4998_of_ce p_ce1 hdist1 (calErrorCoord_p_ce1 0) (calErrorCoord_p_ce1 1)
  have hrhs_lt :
      6 * tildeCalErrorMax alg_ce z_ce y_ce +
        96 * (2 : ℝ) * (2 : ℝ) * Real.log (4 * (2 : ℝ) * (2 : ℝ) / ((1 : ℝ) / 2)) < 4998 := by
    rw [tildeCalErrorMax_ce]
    have hlog32 : Real.log (4 * (2 : ℝ) * (2 : ℝ) / ((1 : ℝ) / 2)) = 5 * Real.log 2 := by
      have h32 : 4 * (2 : ℝ) * (2 : ℝ) / ((1 : ℝ) / 2) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [h32, Real.log_pow]; norm_num
    rw [hlog32]
    linarith [Routine.log_two_lt_point_seven]
  have hfail0 : ¬ (calError brierLoss p_ce0 y_ce ≤
      6 * tildeCalErrorMax alg_ce z_ce y_ce +
        96 * (2 : ℝ) * (2 : ℝ) * Real.log (4 * (2 : ℝ) * (2 : ℝ) / ((1 : ℝ) / 2))) :=
    not_le.mpr (lt_of_lt_of_le hrhs_lt hKT0)
  have hfail1 : ¬ (calError brierLoss p_ce1 y_ce ≤
      6 * tildeCalErrorMax alg_ce z_ce y_ce +
        96 * (2 : ℝ) * (2 : ℝ) * Real.log (4 * (2 : ℝ) * (2 : ℝ) / ((1 : ℝ) / 2))) :=
    not_le.mpr (lt_of_lt_of_le hrhs_lt hKT1)
  have hprob0 : finProb alg_ce (fun p => calError brierLoss p y_ce ≤
      6 * tildeCalErrorMax alg_ce z_ce y_ce +
        96 * (2 : ℝ) * (2 : ℝ) * Real.log (4 * (2 : ℝ) * (2 : ℝ) / ((1 : ℝ) / 2))) = 0 := by
    apply finProb_eq_zero_of_forall_not
    intro idx
    rcases fin2_cases idx with rfl | rfl
    · exact hfail0
    · exact hfail1
  push_cast at hprob
  rw [hprob0] at hprob
  norm_num at hprob

end Proofs.RefuteExAnteToExPost
