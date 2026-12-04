import Prelude

/-!
# Routine Mathematical Helpers

Pure Mathlib/real-analysis glue lemmas with ZERO imports from `Statements/` or `Proofs/`:
- Elementary logarithm inequalities (`log_two_lt_point_seven`, `one_sub_le_neg_log`)
- Exponent and floor inequalities for rate conversions
- Weighted quadratic FTL telescoping bound (`weighted_ftl_quad_regret`)
- Concavity of `x ↦ C * √(K * x)` on `[0, ∞)`
-/

namespace Routine

lemma one_sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : (b - a) / b = 1 - a / b := by
    field_simp [hb.ne']
  linarith

lemma log_two_lt_point_seven : Real.log 2 < (7 : ℝ) / 10 := by
  have hexp : (2 : ℝ) < Real.exp ((7 : ℝ) / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (7 : ℝ) / 10) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog := Real.log_lt_log (by norm_num) hexp
  rwa [Real.log_exp] at hlog

lemma concaveOn_mul_sqrt_mul {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x => C * Real.sqrt (K * x)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hsq : a * Real.sqrt (K * x) + b * Real.sqrt (K * y) ≤
      Real.sqrt (K * (a * x + b * y)) := by
    have h1 : 0 ≤ a * Real.sqrt (K * x) + b * Real.sqrt (K * y) := by positivity
    have h2 : 0 ≤ K * (a * x + b * y) := by positivity
    rw [← Real.sqrt_sq h1]
    apply Real.sqrt_le_sqrt
    have hsqx : Real.sqrt (K * x) ^ 2 = K * x := Real.sq_sqrt (mul_nonneg hK hx)
    have hsqy : Real.sqrt (K * y) ^ 2 = K * y := Real.sq_sqrt (mul_nonneg hK hy)
    have hdiff : K * (a * x + b * y) - (a * Real.sqrt (K * x) + b * Real.sqrt (K * y)) ^ 2 =
        a * b * (Real.sqrt (K * x) - Real.sqrt (K * y)) ^ 2 := by
      have ha1 : a = a * (a + b) := by rw [hab, mul_one]
      have hb1 : b = b * (a + b) := by rw [hab, mul_one]
      nlinarith [hsqx, hsqy, ha1, hb1]
    have hnonneg : 0 ≤ a * b * (Real.sqrt (K * x) - Real.sqrt (K * y)) ^ 2 := by positivity
    linarith
  nlinarith

lemma nat_div_ge_half_real {T m : ℕ} (hm : 0 < m) (hmT : m ≤ T) :
    (T : ℝ) / (2 * (m : ℝ)) ≤ ((T / m : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv_ge_one : 1 ≤ T / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hmT)
  have h1 : (T : ℕ) < (T / m + 1) * m := by
    have := Nat.lt_div_mul_add (a := T) hm
    linarith
  have h1r : (T : ℝ) ≤ ((T / m : ℕ) + 1) * (m : ℝ) := by
    exact_mod_cast le_of_lt h1
  have h2r : (1 : ℝ) ≤ ((T / m : ℕ) : ℝ) := by exact_mod_cast hdiv_ge_one
  have h3r : (T : ℝ) ≤ 2 * ((T / m : ℕ) : ℝ) * (m : ℝ) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma log_div_ge_half {T m : ℕ} (hm : 0 < m) (hmT : 4 * m ≤ T) :
    (1 / 2 : ℝ) * Real.log ((T : ℝ) / (m : ℝ)) ≤ Real.log (((T / m : ℕ) : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_ge : 4 * (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast hmT
  have hratio : (4 : ℝ) ≤ (T : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; linarith
  have hfloor : (T : ℝ) / (2 * (m : ℝ)) ≤ ((T / m : ℕ) : ℝ) :=
    nat_div_ge_half_real hm (by omega)
  have hsqrt : Real.sqrt ((T : ℝ) / (m : ℝ)) ≤ ((T / m : ℕ) : ℝ) + 1 := by
    have h1 : Real.sqrt ((T : ℝ) / (m : ℝ)) ≤ (T : ℝ) / (2 * (m : ℝ)) := by
      have hpos : 0 ≤ (T : ℝ) / (2 * (m : ℝ)) := by positivity
      rw [← Real.sqrt_sq hpos]
      apply Real.sqrt_le_sqrt
      have hcalc : ((T : ℝ) / (2 * (m : ℝ))) ^ 2 = ((T : ℝ) / (m : ℝ)) * ((T : ℝ) / (4 * (m : ℝ))) := by
        field_simp [hm_pos.ne']
        ring
      rw [hcalc]
      have hge1 : 1 ≤ (T : ℝ) / (4 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith [div_nonneg (Nat.cast_nonneg T) hm_pos.le]
    linarith
  have hlog_le : Real.log (Real.sqrt ((T : ℝ) / (m : ℝ))) ≤
      Real.log (((T / m : ℕ) : ℝ) + 1) := by
    apply Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsqrt
  rw [Real.log_sqrt (by linarith)] at hlog_le
  linarith

/-- Telescoping bound for non-negative weights `w_t ∈ [0, 1]` over `t : Fin T`:
    splitting rounds by whether prefix sum `W_t = ∑_{s < t} w_s` is `< 1` or `≥ 1` gives
    `∑_{t : W_t < 1} 2 w_t + ∑_{t : W_t ≥ 1} 4 w_t / (W_t + w_t) ≤ 4 * (1 + log T)`. -/
lemma weighted_harmonic_sum_le {T : ℕ} (hT : 1 ≤ T) (w : Fin T → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1) :
    let W : ℕ → ℝ := fun n => ∑ s : Fin T, if s.val < n then w s else 0
    ∑ t : Fin T,
      (if W t.val < 1 then 2 * w t else 4 * w t / (W t.val + w t)) ≤
      4 * (1 + Real.log (T : ℝ)) := by
  intro W
  have hW_step : ∀ t : Fin T, W (t.val + 1) = W t.val + w t := by
    intro t
    dsimp [W]
    have hsplit : ∀ s : Fin T,
        (if s.val < t.val + 1 then w s else 0) =
          (if s.val < t.val then w s else 0) + (if s = t then w s else 0) := by
      intro s
      by_cases hlt : s.val < t.val
      · have hne : s ≠ t := fun h => by subst h; omega
        have hlt1 : s.val < t.val + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : s = t
        · subst heq
          simp
        · have hne_val : s.val ≠ t.val := fun h => heq (Fin.ext h)
          have hnotlt1 : ¬ (s.val < t.val + 1) := by omega
          simp [hlt, heq, hnotlt1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hW_mono : Monotone W := by
    intro a b hab
    dsimp [W]
    apply Finset.sum_le_sum
    intro s _
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact hw0 s
    · exact le_rfl
  have hW_nonneg : ∀ n, 0 ≤ W n := fun n =>
    Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hw0 s; exact le_rfl]
  have hW_le_T : W T ≤ (T : ℝ) := by
    dsimp [W]
    calc ∑ s : Fin T, (if s.val < T then w s else 0)
        ≤ ∑ _s : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
          split_ifs <;> [exact hw1 s; exact zero_le_one]
      _ = (T : ℝ) := by simp
  -- Split the sum into A = {t | W t < 1} and B = {t | 1 ≤ W t}
  let A : Finset (Fin T) := Finset.univ.filter (fun t => W t.val < 1)
  let B : Finset (Fin T) := Finset.univ.filter (fun t => ¬ W t.val < 1)
  have hsum_split :
      ∑ t : Fin T, (if W t.val < 1 then 2 * w t else 4 * w t / (W t.val + w t)) =
        (∑ t ∈ A, 2 * w t) + (∑ t ∈ B, 4 * w t / (W t.val + w t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T => W t.val < 1)]
    congr 1
    · apply Finset.sum_congr rfl; intro t ht; simp at ht; simp [ht]
    · apply Finset.sum_congr rfl; intro t ht; simp at ht; simp [ht]
  rw [hsum_split]
  -- Part 1: ∑_{t ∈ A} 2 * w t ≤ 4
  have hPartA : ∑ t ∈ A, 2 * w t ≤ 4 := by
    by_cases hA : A.Nonempty
    · let tMax := A.max' hA
      have htMax_mem : tMax ∈ A := Finset.max'_mem A hA
      have htMax_lt : W tMax.val < 1 := (Finset.mem_filter.mp htMax_mem).2
      have hA_sub : ∑ t ∈ A, w t ≤ W tMax.val + w tMax := by
        rw [← Finset.add_sum_erase _ _ htMax_mem]
        have herase : ∑ t ∈ A.erase tMax, w t ≤ W tMax.val := by
          dsimp [W]
          calc ∑ t ∈ A.erase tMax, w t
              = ∑ t ∈ A.erase tMax, (if t.val < tMax.val then w t else 0) := by
                apply Finset.sum_congr rfl
                intro t ht
                have hne : t ≠ tMax := (Finset.mem_erase.mp ht).1
                have hle : t ≤ tMax := Finset.le_max' A t (Finset.mem_erase.mp ht).2
                have hlt : t.val < tMax.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
                simp [hlt]
            _ ≤ ∑ t : Fin T, (if t.val < tMax.val then w t else 0) := by
                apply Finset.sum_le_univ_sum_of_nonneg
                intro s; split_ifs <;> [exact hw0 s; exact le_rfl]
        linarith
      rw [← Finset.mul_sum]
      linarith [hw1 tMax]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      norm_num
  -- Part 2: ∑_{t ∈ B} 4 * w t / (W t + w t) ≤ 4 * log T
  have hPartB : ∑ t ∈ B, 4 * w t / (W t.val + w t) ≤ 4 * Real.log (T : ℝ) := by
    have hterm : ∀ t ∈ B,
        4 * w t / (W t.val + w t) ≤ 4 * (Real.log (W (t.val + 1)) - Real.log (W t.val)) := by
      intro t ht
      have hge1 : 1 ≤ W t.val := not_lt.mp (Finset.mem_filter.mp ht).2
      have ha : 0 < W t.val := by linarith
      have hb : 0 < W (t.val + 1) := by rw [hW_step t]; linarith [hw0 t]
      have hlog := one_sub_div_le_log_div ha hb
      rw [hW_step t] at hlog ⊢
      have hdiff : W t.val + w t - W t.val = w t := by ring
      rw [hdiff] at hlog
      linarith [show 4 * (w t / (W t.val + w t)) = 4 * w t / (W t.val + w t) by ring]
    have hsum1 : ∑ t ∈ B, 4 * w t / (W t.val + w t) ≤
        4 * ∑ t ∈ B, (Real.log (W (t.val + 1)) - Real.log (W t.val)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsum2 : ∑ t ∈ B, (Real.log (W (t.val + 1)) - Real.log (W t.val)) ≤ Real.log (T : ℝ) := by
      by_cases hB : B.Nonempty
      · let tMin := B.min' hB
        have htMin_mem : tMin ∈ B := Finset.min'_mem B hB
        have htMin_ge : 1 ≤ W tMin.val := not_lt.mp (Finset.mem_filter.mp htMin_mem).2
        have hB_eq : ∀ t : Fin T, t ∈ B ↔ tMin.val ≤ t.val := by
          intro t
          constructor
          · intro ht
            exact Finset.min'_le B t ht
          · intro hle
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ t, not_lt.mpr (le_trans htMin_ge (hW_mono hle))⟩
        -- Telescope over n ∈ [tMin.val, T)
        have htele : ∑ t ∈ B, (Real.log (W (t.val + 1)) - Real.log (W t.val)) =
            Real.log (W T) - Real.log (W tMin.val) := by
          have hfin : ∑ t ∈ B, (Real.log (W (t.val + 1)) - Real.log (W t.val)) =
              ∑ k ∈ Finset.Ico tMin.val T, (Real.log (W (k + 1)) - Real.log (W k)) := by
            refine Finset.sum_nbij (fun t => t.val) ?_ ?_ ?_ ?_
            · intro t ht
              exact Finset.mem_Ico.mpr ⟨(hB_eq t).mp ht, t.isLt⟩
            · intro a _ b _ h; exact Fin.ext h
            · intro k hk
              have hk' := Finset.mem_Ico.mp hk
              exact ⟨⟨k, hk'.2⟩, (hB_eq ⟨k, hk'.2⟩).mpr hk'.1, rfl⟩
            · intro t _; rfl
          rw [hfin]
          exact Finset.sum_Ico_sub (fun k => Real.log (W k)) (le_of_lt tMin.isLt)
        rw [htele]
        have hlog_min : 0 ≤ Real.log (W tMin.val) := Real.log_nonneg htMin_ge
        have hWT_pos : 0 < W T := lt_of_lt_of_le (by linarith) (hW_mono (le_of_lt tMin.isLt))
        have hlog_T : Real.log (W T) ≤ Real.log (T : ℝ) := Real.log_le_log hWT_pos hW_le_T
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty]
        exact Real.log_nonneg (by exact_mod_cast hT)
    linarith
  linarith

end Routine
