import Statements.Calibeating

/-!
# Proof of Theorem 3.5 (`thm:lower bound`)

Partitions `[T]` into `m` contiguous blocks of lengths `T_j ≥ ⌊T/m⌋`, assigns constant
external forecast `Q j` on block `j`, and constructs the product distribution `S` of
independent Yao hard distributions `S_j` on each block. For any deterministic calibeating
algorithm `D`, conditioning on outcomes of earlier blocks yields a valid online learner
on block `j` with expected regret `≥ β(T_j) ≥ β(⌊T/m⌋)`. Averaging over `D ~ A` and
taking a witnessing realization `y` in the support of `S` completes the proof.
-/

namespace Proofs.ThmLowerBound

open Statements

/-- Product of two finite-support distributions. -/
private def prodDist {α β : Type*} (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  size := μ.size * ν.size
  weight := fun idx =>
    let p := finProdFinEquiv.symm idx
    μ.weight p.1 * ν.weight p.2
  point := fun idx =>
    let p := finProdFinEquiv.symm idx
    (μ.point p.1, ν.point p.2)
  nonneg := fun idx =>
    mul_nonneg (μ.nonneg _) (ν.nonneg _)
  sum_eq_one := by
    have h := Fintype.sum_equiv finProdFinEquiv.symm
      (fun idx : Fin (μ.size * ν.size) =>
        μ.weight (finProdFinEquiv.symm idx).1 * ν.weight (finProdFinEquiv.symm idx).2)
      (fun p : Fin μ.size × Fin ν.size => μ.weight p.1 * ν.weight p.2)
      (fun _ => rfl)
    rw [h, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

private lemma finExpect_prod {α β : Type*} (μ : FinDist α) (ν : FinDist β) (f : α × β → ℝ) :
    finExpect (prodDist μ ν) f = finExpect μ (fun a => finExpect ν (fun b => f (a, b))) := by
  unfold finExpect prodDist
  dsimp only
  have h := Fintype.sum_equiv finProdFinEquiv.symm
    (fun idx : Fin (μ.size * ν.size) =>
      μ.weight (finProdFinEquiv.symm idx).1 * ν.weight (finProdFinEquiv.symm idx).2 *
        f (μ.point (finProdFinEquiv.symm idx).1, ν.point (finProdFinEquiv.symm idx).2))
    (fun p : Fin μ.size × Fin ν.size =>
      μ.weight p.1 * ν.weight p.2 * f (μ.point p.1, ν.point p.2))
    (fun _ => rfl)
  rw [h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Point mass distribution at `x`. -/
private def diracDist {α : Type*} (x : α) : FinDist α where
  size := 1
  weight := fun _ => 1
  point := fun _ => x
  nonneg := fun _ => zero_le_one
  sum_eq_one := by simp

/-- Map a finite-support distribution along `g : α → β`. -/
private def mapDist {α β : Type*} (μ : FinDist α) (g : α → β) : FinDist β where
  size := μ.size
  weight := μ.weight
  point := fun i => g (μ.point i)
  nonneg := μ.nonneg
  sum_eq_one := μ.sum_eq_one

private lemma finExpect_map {α β : Type*} (μ : FinDist α) (g : α → β) (f : β → ℝ) :
    finExpect (mapDist μ g) f = finExpect μ (fun a => f (g a)) := rfl

private lemma finExpect_add {α : Type*} (μ : FinDist α) (f g : α → ℝ) :
    finExpect μ (fun a => f a + g a) = finExpect μ f + finExpect μ g := by
  unfold finExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma finExpect_sub {α : Type*} (μ : FinDist α) (f g : α → ℝ) :
    finExpect μ (fun a => f a - g a) = finExpect μ f - finExpect μ g := by
  unfold finExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma finExpect_const {α : Type*} (μ : FinDist α) (c : ℝ) :
    finExpect μ (fun _ => c) = c := by
  unfold finExpect
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

private lemma finExpect_mono {α : Type*} (μ : FinDist α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : finExpect μ f ≤ finExpect μ g := by
  unfold finExpect
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (μ.nonneg i)

private lemma exists_point_ge_finExpect {α : Type*} (μ : FinDist α) (f : α → ℝ) :
    ∃ a : α, finExpect μ f ≤ f a := by
  by_contra h
  push_neg at h
  have hpos : ∃ i : Fin μ.size, 0 < μ.weight i := by
    by_contra hall
    push_neg at hall
    have hzero : ∑ i : Fin μ.size, μ.weight i ≤ 0 :=
      Finset.sum_nonpos fun i _ => hall i
    linarith [μ.sum_eq_one]
  rcases hpos with ⟨i0, hi0⟩
  have hlt : finExpect μ f < finExpect μ (fun _ => finExpect μ f) := by
    unfold finExpect
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (le_of_lt (h (μ.point i))) (μ.nonneg i)
    · exact ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left (h (μ.point i0)) hi0⟩
  rw [finExpect_const] at hlt
  exact lt_irrefl _ hlt

/-- Concatenate two sequences of lengths `a` and `b`. -/
private def appendSeq {α : Type*} {a b : ℕ} (x : Fin a → α) (y : Fin b → α) :
    Fin (a + b) → α :=
  fun t => if h : t.val < a then x ⟨t.val, h⟩ else y ⟨t.val - a, by omega⟩

/-- Restrict a deterministic calibeating algorithm on `a + b` to the second block of length `b`
    given fixed forecasts `q`, fixed prefix outcomes `yPrefix`, and a fallback prediction. -/
private def restrictToSuffix {K a b : ℕ}
    (D : DetCalibeatingAlg K (a + b))
    (q : Fin (a + b) → Simplex K)
    (yPrefix : Fin a → Fin K)
    (fallback : Simplex K) : OnlineAlg K :=
  fun t hist =>
    if ht : t < b then
      D ⟨a + t, by omega⟩
        (fun s => q ⟨s.val, by have := s.isLt; dsimp only at this; omega⟩)
        (fun s => if hs : s.val < a then yPrefix ⟨s.val, hs⟩
                  else hist ⟨s.val - a, by have := s.isLt; dsimp only at this; omega⟩)
    else
      fallback

/-- Helper: inductive construction of hard blockwise distribution over `k` blocks of length
    `L_0, ..., L_{k-1}` with distinct constant forecasts `Q_0, ..., Q_{k-1}`. -/
private lemma blockwise_lower_bound {K : ℕ}
    (loss : Simplex K → Fin K → ℝ)
    (β : ℕ → ℝ)
    (hYao : ∀ n : ℕ, ∃ S : FinDist (Fin n → Fin K), IsHardRegretDist loss n S (β n)) :
    ∀ (m : ℕ) (L : Fin m → ℕ) (hLpos : ∀ j, 0 < L j)
      (Q : Fin m → Simplex K) (hQinj : Function.Injective Q),
      let total := ∑ j : Fin m, L j
      ∃ (q : Fin total → Simplex K) (S : FinDist (Fin total → Fin K)),
        (∀ t : Fin total, ∃ j : Fin m, q t = Q j) ∧
        ∀ D : DetCalibeatingAlg K total,
          (∑ j : Fin m, β (L j)) ≤
            finExpect S (fun y => cumLoss loss (runDetCalibeating D q y) y -
              refinementScore loss q y) := by
  intro m
  induction m with
  | zero =>
    intro L _ Q _
    have hsum0 : ∑ j : Fin 0, L j = 0 := by simp
    refine ⟨fun t => Fin.elim0 (hsum0 ▸ t), diracDist (fun t => Fin.elim0 (hsum0 ▸ t)),
      fun t => Fin.elim0 (hsum0 ▸ t), ?_⟩
    intro D
    have hempty : ∀ t : Fin (∑ j : Fin 0, L j), False := fun t => Fin.elim0 (hsum0 ▸ t)
    have h1 : ∀ y, cumLoss loss (runDetCalibeating D (fun t => Fin.elim0 (hsum0 ▸ t)) y) y = 0 := by
      intro y; unfold cumLoss
      exact Finset.sum_eq_zero fun t _ => False.elim (hempty t)
    have h2 : ∀ y, refinementScore loss (fun t => Fin.elim0 (hsum0 ▸ t)) y = 0 := by
      intro y
      let _ := Classical.decEq (Simplex K)
      unfold refinementScore distinctForecasts
      exact Finset.sum_eq_zero fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨t, _, _⟩
        exact False.elim (hempty t)
    simp [finExpect, diracDist, h1, h2]
  | succ m ih =>
    intro L hLpos Q hQinj
    -- Split off the last block `m` of length `L (Fin.last m)`
    let Lpre : Fin m → ℕ := fun j => L j.castSucc
    let Qpre : Fin m → Simplex K := fun j => Q j.castSucc
    have hQpre_inj : Function.Injective Qpre := fun a b h =>
      Fin.castSucc_inj.mp (hQinj h)
    rcases ih Lpre (fun j => hLpos j.castSucc) Qpre hQpre_inj with ⟨qPre, SPre, hqPre, hIH⟩
    let a : ℕ := ∑ j : Fin m, Lpre j
    let b : ℕ := L (Fin.last m)
    rcases hYao b with ⟨SLast, hSLast⟩
    have htot : ∑ j : Fin (m + 1), L j = a + b := Fin.sum_univ_castSucc L
    -- Transport across `htot`
    let qAB : Fin (a + b) → Simplex K := appendSeq qPre (fun _ => Q (Fin.last m))
    let SAB : FinDist (Fin (a + b) → Fin K) :=
      mapDist (prodDist SPre SLast) (fun p => appendSeq p.1 p.2)
    -- Key disjointness: Q (Fin.last m) never appears in qPre
    have hdisj : ∀ t : Fin a, qPre t ≠ Q (Fin.last m) := by
      intro t heq
      rcases hqPre t with ⟨j, hj⟩
      have hsame : Q j.castSucc = Q (Fin.last m) := hj.symm.trans heq
      exact Fin.castSucc_ne_last j (hQinj hsame)
    -- Decomposition of cumLoss and refinementScore on `a + b`
    have hcum_split : ∀ (p : Fin (a + b) → Simplex K) (yPre : Fin a → Fin K) (yLast : Fin b → Fin K),
        cumLoss loss p (appendSeq yPre yLast) =
          cumLoss loss (fun t : Fin a => p ⟨t.val, by omega⟩) yPre +
          cumLoss loss (fun t : Fin b => p ⟨a + t.val, by omega⟩) yLast := by
      intro p yPre yLast
      unfold cumLoss
      rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl; intro t _
        simp only [appendSeq, Fin.castAdd, Fin.val_castLE, dif_pos t.isLt]
        rfl
      · apply Finset.sum_congr rfl; intro t _
        have hnot : ¬ (a + t.val < a) := by omega
        have hsub : a + t.val - a = t.val := by omega
        simp only [appendSeq, Fin.natAdd, dif_neg hnot, hsub]
    have href_split : ∀ (yPre : Fin a → Fin K) (yLast : Fin b → Fin K),
        refinementScore loss qAB (appendSeq yPre yLast) =
          refinementScore loss qPre yPre + bestConstLoss loss yLast := by
      intro yPre yLast
      let _ := Classical.decEq (Simplex K)
      have hbpos : 0 < b := hLpos (Fin.last m)
      have hQlast_not_mem : Q (Fin.last m) ∉ distinctForecasts qPre := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
        exact hdisj t ht
      have hdist_eq : distinctForecasts qAB =
          insert (Q (Fin.last m)) (distinctForecasts qPre) := by
        ext v
        simp only [distinctForecasts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩
          by_cases ht : t.val < a
          · right; exact ⟨⟨t.val, ht⟩, by simp [qAB, appendSeq, ht]⟩
          · left; simp [qAB, appendSeq, ht]
        · rintro (rfl | ⟨t, rfl⟩)
          · exact ⟨⟨a, by omega⟩, by simp [qAB, appendSeq]⟩
          · exact ⟨⟨t.val, by omega⟩, by
              change appendSeq qPre (fun _ => Q (Fin.last m)) ⟨t.val, _⟩ = qPre t
              rw [appendSeq, dif_pos t.isLt]⟩
      unfold refinementScore
      rw [hdist_eq, Finset.sum_insert hQlast_not_mem, add_comm]
      congr 1
      · -- Bins in `distinctForecasts qPre` agree identically with `qPre`
        apply Finset.sum_congr rfl
        intro v hv
        have hv_ne : v ≠ Q (Fin.last m) := fun h => hQlast_not_mem (h ▸ hv)
        -- Bijection between `binIndices qAB v` and `binIndices qPre v`
        have hbij_card : (binIndices qAB v).card = (binIndices qPre v).card := by
          refine Finset.card_bij (fun t ht => ⟨t.val, ?_⟩) ?_ ?_ ?_
          · have hq : qAB t = v := (Finset.mem_filter.mp ht).2
            by_contra hge
            have : qAB t = Q (Fin.last m) := dif_neg hge
            exact hv_ne (hq.symm.trans this)
          · intro t ht
            have hq : qAB t = v := (Finset.mem_filter.mp ht).2
            have hlt : t.val < a := by
              by_contra hge
              exact hv_ne (hq.symm.trans (dif_neg hge))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [qAB, appendSeq, dif_pos hlt] using hq⟩
          · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
          · intro t ht
            have hq : qPre t = v := (Finset.mem_filter.mp ht).2
            exact ⟨⟨t.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change appendSeq qPre (fun _ => Q (Fin.last m)) ⟨t.val, _⟩ = v
                rw [appendSeq, dif_pos t.isLt]; exact hq⟩, rfl⟩
        unfold subsetBestConstLoss
        by_cases hne : (binIndices qPre v).Nonempty
        · have hneAB : (binIndices qAB v).Nonempty :=
            Finset.card_pos.mp (hbij_card ▸ Finset.card_pos.mpr hne)
          rw [dif_pos hneAB, dif_pos hne]
          have hdist_v : subsetEmpDist (binIndices qAB v) hneAB (appendSeq yPre yLast) =
              subsetEmpDist (binIndices qPre v) hne yPre := by
            have hp : ∀ k : Fin K,
                subsetEmpDistProb (binIndices qAB v) (appendSeq yPre yLast) k =
                  subsetEmpDistProb (binIndices qPre v) yPre k := by
              intro k
              unfold subsetEmpDistProb
              rw [hbij_card]
              congr 1
              symm
              refine Finset.sum_nbij (fun t : Fin a => (⟨t.val, by omega⟩ : Fin (a + b))) ?_ ?_ ?_ ?_
              · intro t ht
                have hq : qPre t = v := (Finset.mem_filter.mp ht).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qAB, appendSeq, t.isLt, hq]⟩
              · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
              · intro t ht
                have hq : qAB t = v := (Finset.mem_filter.mp ht).2
                have hlt : t.val < a := by
                  by_contra hge
                  exact hv_ne (hq.symm.trans (by simp [qAB, appendSeq, hge]))
                exact ⟨⟨t.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [qAB, appendSeq, hlt] using hq⟩, rfl⟩
              · intro t _
                simp [appendSeq, t.isLt]
            have h1 : subsetEmpDist (binIndices qAB v) hneAB (appendSeq yPre yLast) =
                ⟨subsetEmpDistProb (binIndices qAB v) (appendSeq yPre yLast), _, _⟩ := rfl
            have h2 : subsetEmpDist (binIndices qPre v) hne yPre =
                ⟨subsetEmpDistProb (binIndices qPre v) yPre, _, _⟩ := rfl
            rw [h1, h2]
            congr 1
            funext k
            exact hp k
          rw [hdist_v]
          symm
          refine Finset.sum_nbij (fun t : Fin a => (⟨t.val, by omega⟩ : Fin (a + b))) ?_ ?_ ?_ ?_
          · intro t ht
            have hq : qPre t = v := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qAB, appendSeq, t.isLt, hq]⟩
          · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
          · intro t ht
            have hq : qAB t = v := (Finset.mem_filter.mp ht).2
            have hlt : t.val < a := by
              by_contra hge
              exact hv_ne (hq.symm.trans (by simp [qAB, appendSeq, hge]))
            exact ⟨⟨t.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [qAB, appendSeq, hlt] using hq⟩, rfl⟩
          · intro t _
            simp [appendSeq, t.isLt]
        · have hneAB : ¬ (binIndices qAB v).Nonempty := by
            intro h; exact hne (Finset.card_pos.mp (hbij_card ▸ Finset.card_pos.mpr h))
          rw [dif_neg hneAB, dif_neg hne]
      · -- Last bin `Q (Fin.last m)` corresponds bijectively to `Fin b`
        have hbij_card : (binIndices qAB (Q (Fin.last m))).card = (Finset.univ : Finset (Fin b)).card := by
          symm
          refine Finset.card_bij (fun t _ => ⟨a + t.val, by omega⟩) ?_ ?_ ?_
          · intro t _
            have hnot : ¬ (a + t.val < a) := by omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qAB, appendSeq, hnot]⟩
          · intro t1 _ t2 _ h; exact Fin.ext (by have := Fin.mk.inj h; omega)
          · intro t ht
            have hq : qAB t = Q (Fin.last m) := (Finset.mem_filter.mp ht).2
            have hge : ¬ t.val < a := by
              intro hlt
              have : qPre ⟨t.val, hlt⟩ = Q (Fin.last m) := by simpa [qAB, appendSeq, hlt] using hq
              exact hdisj ⟨t.val, hlt⟩ this
            exact ⟨⟨t.val - a, by have := t.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        unfold bestConstLoss subsetBestConstLoss
        have hU : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hbpos⟩, Finset.mem_univ _⟩
        have hneL : (binIndices qAB (Q (Fin.last m))).Nonempty :=
          Finset.card_pos.mp (hbij_card.symm ▸ Finset.card_pos.mpr hU)
        rw [dif_pos hneL, dif_pos hU]
        have hdist_L : subsetEmpDist (binIndices qAB (Q (Fin.last m))) hneL (appendSeq yPre yLast) =
            subsetEmpDist Finset.univ hU yLast := by
          have hp : ∀ k : Fin K,
              subsetEmpDistProb (binIndices qAB (Q (Fin.last m))) (appendSeq yPre yLast) k =
                subsetEmpDistProb Finset.univ yLast k := by
            intro k
            unfold subsetEmpDistProb
            rw [hbij_card]
            congr 1
            symm
            refine Finset.sum_nbij (fun t : Fin b => (⟨a + t.val, by omega⟩ : Fin (a + b))) ?_ ?_ ?_ ?_
            · intro t _
              have hnot : ¬ (a + t.val < a) := by omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qAB, appendSeq, hnot]⟩
            · intro t1 _ t2 _ h; exact Fin.ext (by have := Fin.mk.inj h; omega)
            · intro t ht
              have hq : qAB t = Q (Fin.last m) := (Finset.mem_filter.mp ht).2
              have hge : ¬ t.val < a := by
                intro hlt
                exact hdisj ⟨t.val, hlt⟩ (by simpa [qAB, appendSeq, hlt] using hq)
              exact ⟨⟨t.val - a, by have := t.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
            · intro t _
              have hnot : ¬ (a + t.val < a) := by omega
              have hsub : a + t.val - a = t.val := by omega
              simp [appendSeq, hnot, hsub]
          have h1 : subsetEmpDist (binIndices qAB (Q (Fin.last m))) hneL (appendSeq yPre yLast) =
              ⟨subsetEmpDistProb (binIndices qAB (Q (Fin.last m))) (appendSeq yPre yLast), _, _⟩ := rfl
          have h2 : subsetEmpDist Finset.univ hU yLast =
              ⟨subsetEmpDistProb Finset.univ yLast, _, _⟩ := rfl
          rw [h1, h2]
          congr 1; funext k
          exact hp k
        rw [hdist_L]
        symm
        refine Finset.sum_nbij (fun t : Fin b => (⟨a + t.val, by omega⟩ : Fin (a + b))) ?_ ?_ ?_ ?_
        · intro t _
          have hnot : ¬ (a + t.val < a) := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qAB, appendSeq, hnot]⟩
        · intro t1 _ t2 _ h; exact Fin.ext (by have := Fin.mk.inj h; omega)
        · intro t ht
          have hq : qAB t = Q (Fin.last m) := (Finset.mem_filter.mp ht).2
          have hge : ¬ t.val < a := by
            intro hlt
            exact hdisj ⟨t.val, hlt⟩ (by simpa [qAB, appendSeq, hlt] using hq)
          exact ⟨⟨t.val - a, by have := t.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro t _
          have hnot : ¬ (a + t.val < a) := by omega
          have hsub : a + t.val - a = t.val := by omega
          simp [appendSeq, hnot, hsub]
    -- Now prove the expectation lower bound on `a + b`, then transport along `htot`
    have hAB : ∀ D : DetCalibeatingAlg K (a + b),
        (∑ j : Fin m, β (Lpre j)) + β b ≤
          finExpect SAB (fun y => cumLoss loss (runDetCalibeating D qAB y) y -
            refinementScore loss qAB y) := by
      intro D
      -- Restrict D to the prefix `Fin a`
      let Dpre : DetCalibeatingAlg K a := fun t qh yh =>
        D ⟨t.val, by omega⟩ qh yh
      have hpre_eq : ∀ (yPre : Fin a → Fin K) (yLast : Fin b → Fin K) (t : Fin a),
          runDetCalibeating D qAB (appendSeq yPre yLast) ⟨t.val, by omega⟩ =
            runDetCalibeating Dpre qPre yPre t := by
        intro yPre yLast t
        unfold runDetCalibeating Dpre
        dsimp only
        congr 1
        · funext s
          have hslt : s.val < a := by omega
          simp [qAB, appendSeq, hslt]
        · funext s
          have hslt : s.val < a := by omega
          simp [appendSeq, hslt]
      have hsuf_eq : ∀ (yPre : Fin a → Fin K) (yLast : Fin b → Fin K) (t : Fin b),
          runDetCalibeating D qAB (appendSeq yPre yLast) ⟨a + t.val, by omega⟩ =
            runOnlineAlg (restrictToSuffix D qAB yPre (Q (Fin.last m))) yLast t := by
        intro yPre yLast t
        unfold runDetCalibeating runOnlineAlg restrictToSuffix
        rw [dif_pos t.isLt]
        congr 1
      rw [finExpect_map, finExpect_prod]
      have hinner : ∀ yPre : Fin a → Fin K,
          (cumLoss loss (runDetCalibeating Dpre qPre yPre) yPre - refinementScore loss qPre yPre) +
            β b ≤
          finExpect SLast (fun yLast =>
            cumLoss loss (runDetCalibeating D qAB (appendSeq yPre yLast)) (appendSeq yPre yLast) -
              refinementScore loss qAB (appendSeq yPre yLast)) := by
        intro yPre
        have heq_fn : ∀ yLast : Fin b → Fin K,
            cumLoss loss (runDetCalibeating D qAB (appendSeq yPre yLast)) (appendSeq yPre yLast) -
              refinementScore loss qAB (appendSeq yPre yLast) =
            (cumLoss loss (runDetCalibeating Dpre qPre yPre) yPre - refinementScore loss qPre yPre) +
              regret loss (runOnlineAlg (restrictToSuffix D qAB yPre (Q (Fin.last m))) yLast) yLast := by
          intro yLast
          rw [hcum_split, href_split]
          have h1 : (fun t : Fin a => runDetCalibeating D qAB (appendSeq yPre yLast) ⟨t.val, by omega⟩) =
              runDetCalibeating Dpre qPre yPre := funext (hpre_eq yPre yLast)
          have h2 : (fun t : Fin b => runDetCalibeating D qAB (appendSeq yPre yLast) ⟨a + t.val, by omega⟩) =
              runOnlineAlg (restrictToSuffix D qAB yPre (Q (Fin.last m))) yLast := funext (hsuf_eq yPre yLast)
          rw [h1, h2]
          unfold regret
          ring
        simp_rw [heq_fn]
        rw [finExpect_add, finExpect_const]
        linarith [hSLast (restrictToSuffix D qAB yPre (Q (Fin.last m)))]
      have houter := finExpect_mono SPre hinner
      rw [finExpect_add, finExpect_const] at houter
      linarith [hIH Dpre]
    -- Transport `(qAB, SAB)` along `htot : ∑ j, L j = a + b`
    have hqAB : ∀ t : Fin (a + b), ∃ j : Fin (m + 1), qAB t = Q j := by
      intro t
      by_cases ht : t.val < a
      · rcases hqPre ⟨t.val, ht⟩ with ⟨j, hj⟩
        exact ⟨j.castSucc, by simp only [qAB, appendSeq, dif_pos ht]; exact hj⟩
      · exact ⟨Fin.last m, by simp only [qAB, appendSeq, dif_neg ht]⟩
    have hsum_beta : ∑ j : Fin (m + 1), β (L j) = (∑ j : Fin m, β (Lpre j)) + β b :=
      Fin.sum_univ_castSucc (fun j => β (L j))
    dsimp only
    rw [hsum_beta]
    have hTrans : ∀ (n : ℕ) (hn : n = a + b),
        ∃ (q : Fin n → Simplex K) (S : FinDist (Fin n → Fin K)),
          (∀ t : Fin n, ∃ j : Fin (m + 1), q t = Q j) ∧
          ∀ D : DetCalibeatingAlg K n,
            (∑ j : Fin m, β (Lpre j)) + β b ≤
              finExpect S (fun y => cumLoss loss (runDetCalibeating D q y) y -
                refinementScore loss q y) := by
      intro n hn
      subst hn
      exact ⟨qAB, SAB, hqAB, hAB⟩
    exact hTrans _ htot

theorem main : Statements.ThmLowerBound := by
  intro K T m hm hmT loss _hProper Q hQinj β hMono hYao A
  -- Define `m` contiguous block lengths summing to `T`, each `≥ T / m` (hence `> 0`)
  let L : Fin m → ℕ := fun j =>
    if j.val + 1 < m then T / m else T - (m - 1) * (T / m)
  have hdiv_pos : 0 < T / m := Nat.div_pos hmT hm
  have hLge : ∀ j : Fin m, T / m ≤ L j := by
    intro j
    dsimp [L]
    split_ifs with h
    · exact le_rfl
    · have hmul : m * (T / m) ≤ T := Nat.mul_div_le T m
      have h1 : (m - 1) * (T / m) + T / m = m * (T / m) := by
        cases m with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      omega
  have hLpos : ∀ j : Fin m, 0 < L j := fun j => lt_of_lt_of_le hdiv_pos (hLge j)
  have hLsum : ∑ j : Fin m, L j = T := by
    cases m with
    | zero => omega
    | succ k =>
      rw [Fin.sum_univ_castSucc]
      have hpre : ∑ j : Fin k, L j.castSucc = k * (T / (k + 1)) := by
        have hterm : ∀ j : Fin k, L j.castSucc = T / (k + 1) := by
          intro j; dsimp [L]; rw [if_pos (by omega)]
        simp [hterm]
      have hlast : L (Fin.last k) = T - k * (T / (k + 1)) := by
        dsimp [L]; rw [if_neg (by omega)]
      rw [hpre, hlast]
      have hle : k * (T / (k + 1)) ≤ T := by
        have := Nat.mul_div_le T (k + 1)
        have : k * (T / (k + 1)) ≤ (k + 1) * (T / (k + 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ k)
        omega
      omega
  rcases blockwise_lower_bound loss β hYao m L hLpos Q hQinj with ⟨q0, S0, hq0, hDet0⟩
  -- Transport `(q0, S0)` from `∑ j, L j` to `T` via `hLsum`
  have hEx : ∃ (q : Fin T → Simplex K) (S : FinDist (Fin T → Fin K)),
      (∀ t : Fin T, ∃ j : Fin m, q t = Q j) ∧
      ∀ D : DetCalibeatingAlg K T,
        (m : ℝ) * β (T / m) ≤
          finExpect S (fun y => cumLoss loss (runDetCalibeating D q y) y -
            refinementScore loss q y) := by
    have hbeta_ge : (m : ℝ) * β (T / m) ≤ ∑ j : Fin m, β (L j) := by
      calc (m : ℝ) * β (T / m)
          = ∑ _j : Fin m, β (T / m) := by simp
        _ ≤ ∑ j : Fin m, β (L j) := Finset.sum_le_sum fun j _ => hMono (hLge j)
    have hDet1 : ∀ D : DetCalibeatingAlg K (∑ j : Fin m, L j),
        (m : ℝ) * β (T / m) ≤
          finExpect S0 (fun y => cumLoss loss (runDetCalibeating D q0 y) y -
            refinementScore loss q0 y) :=
      fun D => le_trans hbeta_ge (hDet0 D)
    have hTrans : ∀ (n : ℕ) (hn : ∑ j : Fin m, L j = n),
        ∃ (q : Fin n → Simplex K) (S : FinDist (Fin n → Fin K)),
          (∀ t : Fin n, ∃ j : Fin m, q t = Q j) ∧
          ∀ D : DetCalibeatingAlg K n,
            (m : ℝ) * β (T / m) ≤
              finExpect S (fun y => cumLoss loss (runDetCalibeating D q y) y -
                refinementScore loss q y) := by
      intro n hn
      subst hn
      exact ⟨q0, S0, hq0, hDet1⟩
    exact hTrans T hLsum
  rcases hEx with ⟨q, S, hqQ, hDet⟩
  -- Average over `D ~ A` and swap expectations (Fubini for finite sums)
  have hAvg : (m : ℝ) * β (T / m) ≤
      finExpect S (fun y =>
        finExpect A (fun D => cumLoss loss (runDetCalibeating D q y) y) -
          refinementScore loss q y) := by
    have h1 : (m : ℝ) * β (T / m) ≤
        finExpect A (fun D => finExpect S (fun y =>
          cumLoss loss (runDetCalibeating D q y) y - refinementScore loss q y)) := by
      calc (m : ℝ) * β (T / m)
          = finExpect A (fun _ => (m : ℝ) * β (T / m)) := (finExpect_const A _).symm
        _ ≤ finExpect A (fun D => finExpect S (fun y =>
              cumLoss loss (runDetCalibeating D q y) y - refinementScore loss q y)) :=
            finExpect_mono A hDet
    have hswap :
        finExpect A (fun D => finExpect S (fun y =>
          cumLoss loss (runDetCalibeating D q y) y - refinementScore loss q y)) =
        finExpect S (fun y =>
          finExpect A (fun D => cumLoss loss (runDetCalibeating D q y) y) -
            refinementScore loss q y) := by
      unfold finExpect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hrhs :
          ∑ i : Fin A.size, A.weight i * (S.weight j *
            (cumLoss loss (runDetCalibeating (A.point i) q (S.point j)) (S.point j) -
              refinementScore loss q (S.point j))) =
          S.weight j *
            ((∑ i : Fin A.size, A.weight i *
              cumLoss loss (runDetCalibeating (A.point i) q (S.point j)) (S.point j)) -
              (∑ i : Fin A.size, A.weight i) * refinementScore loss q (S.point j)) := by
        rw [Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hrhs, A.sum_eq_one, one_mul]
    linarith
  rcases exists_point_ge_finExpect S (fun y =>
      finExpect A (fun D => cumLoss loss (runDetCalibeating D q y) y) -
        refinementScore loss q y) with ⟨y, hy⟩
  exact ⟨q, y, hqQ, le_trans hAvg hy⟩

end Proofs.ThmLowerBound
