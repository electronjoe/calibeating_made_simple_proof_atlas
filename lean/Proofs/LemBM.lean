import Statements.Calibration
import Routine.MathHelpers

/-!
# Proof of Lemma 5.6 (`lem:bm`): Blum-Mansour Reduction with Weighted Brier FTL

For each grid action `j ∈ Fin M`, runs weighted Follow-the-Leader on the Brier loss
sequence `w_t · ‖· - e_{y_t}‖₂²` where `w_t = π_t(j) ∈ [0, 1]`, and rounds the resulting
prediction `q_t^(j)` with `H`. Combines:
1. Brier loss range `0 ≤ brierLoss p y ≤ 2`
2. Exact Be-The-Leader inequality for weighted Brier loss
3. Exact one-step stability `p_{t+1} - e_{y_t} = (W_t / W_{t+1}) (p_t - e_{y_t})`
4. `Routine.weighted_harmonic_sum_le` giving `≤ 4 (1 + log T)` regret per coordinate `j`
5. Summing over `j ∈ Fin M` using `∑_j π_t(j) = 1` to obtain `M · 4(1 + log T) + C₂ ε² T`.
-/

namespace Proofs.LemBM

open Statements

private lemma brierLoss_nonneg {K : ℕ} (p : Simplex K) (y : Fin K) : 0 ≤ brierLoss p y := by
  unfold brierLoss
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma brierLoss_le_two {K : ℕ} (p : Simplex K) (y : Fin K) : brierLoss p y ≤ 2 := by
  unfold brierLoss
  have h1 : ∀ k : Fin K,
      (p.prob k - if k = y then (1 : ℝ) else 0) ^ 2 ≤
        p.prob k + if k = y then (1 : ℝ) else 0 := by
    intro k
    have hp0 : 0 ≤ p.prob k := p.nonneg k
    have hp1 : p.prob k ≤ 1 := by
      have hle : p.prob k ≤ ∑ i : Fin K, p.prob i :=
        Finset.single_le_sum (fun i _ => p.nonneg i) (Finset.mem_univ k)
      linarith [p.sum_eq_one]
    split_ifs <;> nlinarith
  calc ∑ k : Fin K, (p.prob k - if k = y then (1 : ℝ) else 0) ^ 2
      ≤ ∑ k : Fin K, (p.prob k + if k = y then (1 : ℝ) else 0) := Finset.sum_le_sum fun k _ => h1 k
    _ = (∑ k : Fin K, p.prob k) + (∑ k : Fin K, if k = y then (1 : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ = 1 + 1 := by rw [p.sum_eq_one]; simp
    _ = 2 := by norm_num

/-- Weighted empirical mean of past outcomes `(y_0, ..., y_{n-1})` with weights `w_s ≥ 0`.
    Returns `basisSimplex ⟨0, hK0⟩` when total weight is zero. -/
private noncomputable def weightedFTLPoint {K : ℕ} (hK0 : 0 < K) (n : ℕ)
    (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s) (y : Fin n → Fin K) : Simplex K :=
  if hW : 0 < ∑ s : Fin n, w s then
    { prob := fun k => (∑ s : Fin n, if y s = k then w s else 0) / (∑ s : Fin n, w s)
      nonneg := fun k => div_nonneg
        (Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hw s; exact le_rfl])
        hW.le
      sum_eq_one := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ s : Fin n, ∑ k : Fin K, (if y s = k then w s else 0) = w s := by
          intro s; simp
        rw [Finset.sum_congr rfl (fun s _ => hinner s)]
        field_simp [hW.ne'] }
  else
    basisSimplex ⟨0, hK0⟩

/-- Weighted FTL point minimizes the cumulative weighted Brier loss over `Simplex K`. -/
private lemma weightedFTLPoint_min {K : ℕ} (hK0 : 0 < K) (n : ℕ)
    (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s) (y : Fin n → Fin K) (u : Simplex K) :
    ∑ s : Fin n, w s * brierLoss (weightedFTLPoint hK0 n w hw y) (y s) ≤
      ∑ s : Fin n, w s * brierLoss u (y s) := by
  by_cases hW : 0 < ∑ s : Fin n, w s
  · set p := weightedFTLPoint hK0 n w hw y
    have hdiff :
        (∑ s : Fin n, w s * brierLoss u (y s)) - (∑ s : Fin n, w s * brierLoss p (y s)) =
        (∑ s : Fin n, w s) * (∑ k : Fin K, (u.prob k - p.prob k) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      unfold brierLoss
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      have hexp : ∀ s : Fin n,
          w s * ((u.prob k - if k = y s then (1 : ℝ) else 0) ^ 2 -
                 (p.prob k - if k = y s then (1 : ℝ) else 0) ^ 2) =
          w s * (u.prob k - p.prob k) ^ 2 +
            2 * (u.prob k - p.prob k) * (w s * p.prob k - if y s = k then w s else 0) := by
        intro s
        by_cases h : k = y s
        · have h' : y s = k := h.symm
          rw [if_pos h, if_pos h']; ring
        · have h' : y s ≠ k := Ne.symm h
          rw [if_neg h, if_neg h']; ring
      rw [Finset.sum_congr rfl (fun s _ => hexp s), Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
      have hzero : ∑ s : Fin n, (w s * p.prob k - if y s = k then w s else 0) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hp_k : p.prob k = (∑ s : Fin n, if y s = k then w s else 0) / (∑ s : Fin n, w s) := by
          simp [p, weightedFTLPoint, hW]
        rw [hp_k]
        field_simp [hW.ne']
        ring
      rw [hzero, mul_zero, add_zero]
    have hnonneg : 0 ≤ (∑ s : Fin n, w s) * (∑ k : Fin K, (u.prob k - p.prob k) ^ 2) :=
      mul_nonneg hW.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · -- Total weight is 0, so every `w s = 0`
    have hsum0 : ∑ s : Fin n, w s = 0 :=
      le_antisymm (not_lt.mp hW) (Finset.sum_nonneg fun s _ => hw s)
    have hall0 : ∀ s : Fin n, w s = 0 := fun s =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp hsum0 s (Finset.mem_univ s)
    simp [hall0]

/-- Standard Be-The-Leader (BTL) inequality by induction on `n`. -/
private lemma btl_ineq {K : ℕ} (hK0 : 0 < K) (n : ℕ)
    (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s) (y : Fin n → Fin K) (u : Simplex K) :
    ∑ t : Fin n, w t *
        brierLoss (weightedFTLPoint hK0 (t.val + 1)
          (fun s => w ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩)
          (fun s => hw _)
          (fun s => y ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩)) (y t) ≤
      ∑ t : Fin n, w t * brierLoss u (y t) := by
  induction n generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    let pLast := weightedFTLPoint hK0 (m + 1) w hw y
    have hprev := ih (fun s => w s.castSucc) (fun s => hw _) (fun s => y s.castSucc) pLast
    have hmin := weightedFTLPoint_min hK0 (m + 1) w hw y u
    change ∑ s : Fin (m + 1), w s * brierLoss pLast (y s) ≤
      ∑ s : Fin (m + 1), w s * brierLoss u (y s) at hmin
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hmin
    have hlast_eq :
        weightedFTLPoint hK0 ((Fin.last m).val + 1)
          (fun s => w ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt (Fin.last m).isLt)⟩)
          (fun s => hw _)
          (fun s => y ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt (Fin.last m).isLt)⟩) =
        pLast := rfl
    rw [hlast_eq]
    have hcast_eq :
        ∑ t : Fin m, w t.castSucc *
            brierLoss (weightedFTLPoint hK0 (t.castSucc.val + 1)
              (fun s => w ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.castSucc.isLt)⟩)
              (fun s => hw _)
              (fun s => y ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.castSucc.isLt)⟩))
              (y t.castSucc) =
        ∑ t : Fin m, w t.castSucc *
            brierLoss (weightedFTLPoint hK0 (t.val + 1)
              (fun s => w (⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩ : Fin m).castSucc)
              (fun s => hw _)
              (fun s => y (⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩ : Fin m).castSucc))
              (y t.castSucc) := rfl
    rw [hcast_eq]
    linarith

/-- Weighted Brier FTL single-coordinate regret bound: `≤ 4 * (1 + log T)` for `w_t ∈ [0, 1]`. -/
private lemma weighted_brier_ftl_regret {K T : ℕ} (hK0 : 0 < K) (hT : 1 ≤ T)
    (w : Fin T → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1)
    (y : Fin T → Fin K) (u : Simplex K) :
    let pPrev : Fin T → Simplex K := fun t =>
      weightedFTLPoint hK0 t.val
        (fun s => w ⟨s.val, lt_trans s.isLt t.isLt⟩) (fun s => hw0 _)
        (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩)
    (∑ t : Fin T, w t * brierLoss (pPrev t) (y t)) - (∑ t : Fin T, w t * brierLoss u (y t)) ≤
      4 * (1 + Real.log (T : ℝ)) := by
  intro pPrev
  let pNext : Fin T → Simplex K := fun t =>
    weightedFTLPoint hK0 (t.val + 1)
      (fun s => w ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩)
      (fun s => hw0 _)
      (fun s => y ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩)
  have hbtl := btl_ineq hK0 T w hw0 y u
  have hdiff_le :
      (∑ t : Fin T, w t * brierLoss (pPrev t) (y t)) - (∑ t : Fin T, w t * brierLoss u (y t)) ≤
        ∑ t : Fin T, w t * (brierLoss (pPrev t) (y t) - brierLoss (pNext t) (y t)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  let W : ℕ → ℝ := fun n => ∑ s : Fin T, if s.val < n then w s else 0
  have hW_eq_prev : ∀ t : Fin T,
      (∑ s : Fin t.val, w ⟨s.val, lt_trans s.isLt t.isLt⟩) = W t.val := by
    intro t
    dsimp [W]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun s : Fin t.val => (⟨s.val, lt_trans s.isLt t.isLt⟩ : Fin T)) ?_ ?_ ?_ ?_
    · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro s hs
      have hlt : s.val < t.val := (Finset.mem_filter.mp hs).2
      exact ⟨⟨s.val, hlt⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hW_eq_next : ∀ t : Fin T,
      (∑ s : Fin (t.val + 1), w ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩) =
        W t.val + w t := by
    intro t
    rw [Fin.sum_univ_castSucc]
    have hleft : (∑ s : Fin t.val, w ⟨s.castSucc.val,
        Nat.lt_of_lt_of_le s.castSucc.isLt (Nat.succ_le_of_lt t.isLt)⟩) = W t.val :=
      hW_eq_prev t
    rw [hleft]
    rfl
  have hterm : ∀ t : Fin T,
      w t * (brierLoss (pPrev t) (y t) - brierLoss (pNext t) (y t)) ≤
        if W t.val < 1 then 2 * w t else 4 * w t / (W t.val + w t) := by
    intro t
    by_cases hlt1 : W t.val < 1
    · rw [if_pos hlt1]
      have h1 : brierLoss (pPrev t) (y t) ≤ 2 := brierLoss_le_two _ _
      have h2 : 0 ≤ brierLoss (pNext t) (y t) := brierLoss_nonneg _ _
      nlinarith [hw0 t]
    · rw [if_neg hlt1]
      have hW_ge1 : 1 ≤ W t.val := not_lt.mp hlt1
      have hW_pos : 0 < W t.val := by linarith
      have hWnext_pos : 0 < W t.val + w t := by linarith [hw0 t]
      -- Exact identity: `pNext t - e_{y t} = (W t / (W t + w t)) * (pPrev t - e_{y t})`
      have hratio : ∀ k : Fin K,
          (pNext t).prob k - (if k = y t then (1 : ℝ) else 0) =
            (W t.val / (W t.val + w t)) * ((pPrev t).prob k - (if k = y t then (1 : ℝ) else 0)) := by
        intro k
        have hWprev_pos : 0 < ∑ s : Fin t.val, w ⟨s.val, lt_trans s.isLt t.isLt⟩ := by
          rwa [hW_eq_prev t]
        have hWnext_pos' : 0 < ∑ s : Fin (t.val + 1),
            w ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩ := by
          rwa [hW_eq_next t]
        have hpPrev_k : (pPrev t).prob k =
            (∑ s : Fin t.val, if y ⟨s.val, lt_trans s.isLt t.isLt⟩ = k
              then w ⟨s.val, lt_trans s.isLt t.isLt⟩ else 0) / W t.val := by
          dsimp only [pPrev, weightedFTLPoint]
          rw [dif_pos hWprev_pos]
          dsimp only
          rw [hW_eq_prev t]
        have hpNext_k : (pNext t).prob k =
            ((∑ s : Fin t.val, if y ⟨s.val, lt_trans s.isLt t.isLt⟩ = k
              then w ⟨s.val, lt_trans s.isLt t.isLt⟩ else 0) +
             (if y t = k then w t else 0)) / (W t.val + w t) := by
          dsimp only [pNext, weightedFTLPoint]
          rw [dif_pos hWnext_pos']
          dsimp only
          rw [hW_eq_next t]
          congr 1
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hpPrev_k, hpNext_k]
        by_cases hk : k = y t
        · have hk' : y t = k := hk.symm
          rw [if_pos hk, if_pos hk']
          field_simp [hW_pos.ne', hWnext_pos.ne']
          ring
        · have hk' : y t ≠ k := Ne.symm hk
          rw [if_neg hk, if_neg hk']
          field_simp [hW_pos.ne', hWnext_pos.ne']
          ring
      have hbrier_next : brierLoss (pNext t) (y t) =
          (W t.val / (W t.val + w t)) ^ 2 * brierLoss (pPrev t) (y t) := by
        unfold brierLoss
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [hratio k, mul_pow]
      rw [hbrier_next]
      have hfactor : brierLoss (pPrev t) (y t) -
          (W t.val / (W t.val + w t)) ^ 2 * brierLoss (pPrev t) (y t) =
          (1 - (W t.val / (W t.val + w t)) ^ 2) * brierLoss (pPrev t) (y t) := by ring
      rw [hfactor]
      have h1_sub : 1 - (W t.val / (W t.val + w t)) ^ 2 ≤ 2 * w t / (W t.val + w t) := by
        have hid : 1 - (W t.val / (W t.val + w t)) ^ 2 =
            w t * (2 * W t.val + w t) / (W t.val + w t) ^ 2 := by
          field_simp [hWnext_pos.ne']
          ring
        rw [hid, div_le_div_iff₀ (sq_pos_of_pos hWnext_pos) hWnext_pos]
        have hsq_pos : 0 ≤ w t * (W t.val + w t) := mul_nonneg (hw0 t) hWnext_pos.le
        nlinarith [hw0 t, hWnext_pos, hsq_pos]
      have h2_le : brierLoss (pPrev t) (y t) ≤ 2 := brierLoss_le_two _ _
      have hprod1 : (1 - (W t.val / (W t.val + w t)) ^ 2) * brierLoss (pPrev t) (y t) ≤
          (2 * w t / (W t.val + w t)) * 2 := by
        apply mul_le_mul h1_sub h2_le (brierLoss_nonneg _ _)
          (div_nonneg (mul_nonneg (by norm_num) (hw0 t)) hWnext_pos.le)
      have hprod2 : w t * ((1 - (W t.val / (W t.val + w t)) ^ 2) * brierLoss (pPrev t) (y t)) ≤
          w t * ((2 * w t / (W t.val + w t)) * 2) :=
        mul_le_mul_of_nonneg_left hprod1 (hw0 t)
      have hprod3 : w t * ((2 * w t / (W t.val + w t)) * 2) ≤ 4 * w t / (W t.val + w t) := by
        have heq : w t * ((2 * w t / (W t.val + w t)) * 2) =
            w t * (4 * w t / (W t.val + w t)) := by ring
        rw [heq]
        have hnn : 0 ≤ 4 * w t / (W t.val + w t) := div_nonneg (by linarith [hw0 t]) hWnext_pos.le
        nlinarith [hw1 t]
      linarith
  have hsum_le : ∑ t : Fin T, w t * (brierLoss (pPrev t) (y t) - brierLoss (pNext t) (y t)) ≤
      ∑ t : Fin T, (if W t.val < 1 then 2 * w t else 4 * w t / (W t.val + w t)) :=
    Finset.sum_le_sum (fun t _ => hterm t)
  have hharm := Routine.weighted_harmonic_sum_le hT w hw0 hw1
  exact le_trans hdiff_le (le_trans hsum_le hharm)

theorem main : Statements.LemBM := by
  intro K T hK hT ε _hε0 _hε1 C₂ _hC₂ M z H hRound
  have hK0 : 0 < K := by omega
  -- Subroutine 3.1: for each grid point `j : Fin M`, run weighted Brier FTL and round with `H`
  refine ⟨fun t hist j =>
    H (weightedFTLPoint hK0 t.val
      (fun s => (hist s).2.prob j)
      (fun s => (hist s).2.nonneg j)
      (fun s => (hist s).1)), ?_⟩
  intro y π σ
  dsimp only
  -- Swap sums over `t` and `j`, apply rounding bound `hRound`, then weighted FTL per `j`
  have hstep1 : ∀ j : Fin M,
      ∑ t : Fin T, (π t).prob j *
          (∑ i : Fin M,
            (H (weightedFTLPoint hK0 t.val
              (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).prob j)
              (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).nonneg j)
              (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩))).prob i * brierLoss (z i) (y t)) ≤
        (∑ t : Fin T, (π t).prob j * brierLoss (σ j) (y t)) +
          4 * (1 + Real.log (T : ℝ)) + C₂ * ε ^ 2 * (∑ t : Fin T, (π t).prob j) := by
    intro j
    have hround_sum :
        ∑ t : Fin T, (π t).prob j *
            (∑ i : Fin M,
              (H (weightedFTLPoint hK0 t.val
                (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).prob j)
                (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).nonneg j)
                (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩))).prob i * brierLoss (z i) (y t)) ≤
          ∑ t : Fin T, (π t).prob j *
            (brierLoss (weightedFTLPoint hK0 t.val
              (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).prob j)
              (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).nonneg j)
              (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩)) (y t) + C₂ * ε ^ 2) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hRound _ (y t)) ((π t).nonneg j)
    have hw1 : ∀ t : Fin T, (π t).prob j ≤ 1 := fun t => by
      have hle := Finset.single_le_sum (fun i _ => (π t).nonneg i) (Finset.mem_univ j)
      linarith [(π t).sum_eq_one]
    have hftl := weighted_brier_ftl_regret hK0 hT
      (fun t => (π t).prob j) (fun t => (π t).nonneg j) hw1 y (σ j)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hround_sum
    linarith
  rw [Finset.sum_comm]
  calc ∑ j : Fin M, ∑ t : Fin T, (π t).prob j *
          (∑ i : Fin M,
            (H (weightedFTLPoint hK0 t.val
              (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).prob j)
              (fun s => (π ⟨s.val, lt_trans s.isLt t.isLt⟩).nonneg j)
              (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩))).prob i * brierLoss (z i) (y t))
      ≤ ∑ j : Fin M, ((∑ t : Fin T, (π t).prob j * brierLoss (σ j) (y t)) +
          4 * (1 + Real.log (T : ℝ)) + C₂ * ε ^ 2 * (∑ t : Fin T, (π t).prob j)) :=
        Finset.sum_le_sum fun j _ => hstep1 j
    _ = (∑ j : Fin M, ∑ t : Fin T, (π t).prob j * brierLoss (σ j) (y t)) +
          (∑ _j : Fin M, 4 * (1 + Real.log (T : ℝ))) +
          C₂ * ε ^ 2 * (∑ j : Fin M, ∑ t : Fin T, (π t).prob j) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ t : Fin T, ∑ j : Fin M, (π t).prob j * brierLoss (σ j) (y t)) +
          ((M : ℝ) * (4 * (1 + Real.log (T : ℝ))) + C₂ * ε ^ 2 * (T : ℝ)) := by
        have hswap1 :
            ∑ j : Fin M, ∑ t : Fin T, (π t).prob j * brierLoss (σ j) (y t) =
              ∑ t : Fin T, ∑ j : Fin M, (π t).prob j * brierLoss (σ j) (y t) :=
          Finset.sum_comm
        have hsum_pi : ∑ j : Fin M, ∑ t : Fin T, (π t).prob j = (T : ℝ) := by
          rw [Finset.sum_comm]
          have h1 : ∀ t : Fin T, ∑ j : Fin M, (π t).prob j = 1 := fun t => (π t).sum_eq_one
          simp [h1]
        rw [hswap1, hsum_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Proofs.LemBM
