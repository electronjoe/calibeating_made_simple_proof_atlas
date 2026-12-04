import Statements.Calibeating
import Routine.MathHelpers

/-!
# Proof of Theorem 3.1 (`thm:upper bound`)

Partitions the `T` rounds by distinct external forecast values `v ∈ distinctForecasts q`,
matches the bin-wise execution of Algorithm 1 (`algCalibeatingFromRegret A q y`) on each
bin `binIndices q v` to `runOnlineAlg A` on the induced outcome subsequence of length
`binCount q v`, sums the per-bin regret bounds `α (binCount q v)`, and applies Jensen's
inequality for the concave function `α`.
-/

namespace Proofs.ThmUpperBound

open Statements

private lemma subsetEmpDist_eq_univ_subseq {K T : ℕ} (S : Finset (Fin T)) (hS : S.Nonempty)
    (y : Fin T → Fin K) :
    let e := S.orderEmbOfFin rfl
    let ySub : Fin S.card → Fin K := fun i => y (e i)
    have hU : (Finset.univ : Finset (Fin S.card)).Nonempty := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    subsetEmpDist S hS y = subsetEmpDist Finset.univ hU ySub := by
  intro e ySub hU
  have hprob : ∀ k : Fin K, subsetEmpDistProb S y k =
      subsetEmpDistProb (Finset.univ : Finset (Fin S.card)) ySub k := by
    intro k
    unfold subsetEmpDistProb
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 1
    symm
    refine Finset.sum_nbij (fun i => e i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.orderEmbOfFin_mem _ rfl i
    · intro a _ b _ h; exact e.injective h
    · intro t ht
      have hmem : t ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact ht
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · intro i _; rfl
  have h1 : subsetEmpDist S hS y = ⟨subsetEmpDistProb S y, (subsetEmpDist S hS y).nonneg,
      (subsetEmpDist S hS y).sum_eq_one⟩ := rfl
  have h2 : subsetEmpDist Finset.univ hU ySub =
      ⟨subsetEmpDistProb (Finset.univ : Finset (Fin S.card)) ySub,
       (subsetEmpDist Finset.univ hU ySub).nonneg,
       (subsetEmpDist Finset.univ hU ySub).sum_eq_one⟩ := rfl
  rw [h1, h2]
  congr 1
  funext k
  exact hprob k

private lemma alg_on_bin_eq_runOnlineAlg {K T : ℕ} (A : OnlineAlg K)
    (q : Fin T → Simplex K) (y : Fin T → Fin K) (v : Simplex K)
    (i : Fin (binCount q v)) :
    let e := (binIndices q v).orderEmbOfFin rfl
    let ySub : Fin (binCount q v) → Fin K := fun j => y (e j)
    algCalibeatingFromRegret A q y (e i) = runOnlineAlg A ySub i := by
  intro e ySub
  letI := Classical.decEq (Simplex K)
  unfold algCalibeatingFromRegret runOnlineAlg
  have hei_mem : e i ∈ binIndices q v := Finset.orderEmbOfFin_mem (binIndices q v) rfl i
  have hqei : q (e i) = v := (Finset.mem_filter.mp hei_mem).2
  set past : Finset (Fin T) :=
    Finset.univ.filter (fun s => s.val < (e i).val ∧ q s = q (e i))
  have hpast_eq : past = (binIndices q v).filter (fun s => s < e i) := by
    ext s
    have h1 : s ∈ past ↔ s.val < (e i).val ∧ q s = q (e i) := by
      simp [past]
    have h2 : s ∈ (binIndices q v).filter (fun s => s < e i) ↔ q s = v ∧ s.val < (e i).val := by
      simp only [binIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [h1, h2, hqei]
    tauto
  have hcard_eq : past.card = i.val := by
    rw [hpast_eq]
    have hbij : ((binIndices q v).filter (fun s => s < e i)).card =
        (Finset.univ.filter (fun j : Fin (binCount q v) => j < i)).card := by
      symm
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.orderEmbOfFin_mem (binIndices q v) rfl j, e.strictMono hj.2⟩
      · intro a _ b _ h; exact e.injective h
      · intro s hs
        rw [Finset.mem_filter] at hs
        have hmem : s ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hs.1
        rcases hmem with ⟨j, rfl⟩
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.lt_iff_lt.mp hs.2⟩, rfl⟩
    rw [hbij]
    have hfin : (Finset.univ.filter (fun j : Fin (binCount q v) => j < i)).card = i.val := by
      have : Finset.univ.filter (fun j : Fin (binCount q v) => j < i) =
          Finset.Iio i := by ext j; simp
      rw [this, Fin.card_Iio]
    exact hfin
  have hord : ∀ (s : Fin past.card),
      (past.orderEmbOfFin rfl) s = e ⟨s.val, Nat.lt_trans (hcard_eq ▸ s.isLt) i.isLt⟩ := by
    have hfn_eq : (fun s : Fin past.card => e ⟨s.val, Nat.lt_trans (hcard_eq ▸ s.isLt) i.isLt⟩) =
        ⇑(past.orderEmbOfFin rfl) := by
      apply Finset.orderEmbOfFin_unique rfl
      · intro s
        have hmem : e ⟨s.val, Nat.lt_trans (hcard_eq ▸ s.isLt) i.isLt⟩ ∈ binIndices q v :=
          Finset.orderEmbOfFin_mem (binIndices q v) rfl _
        have hlt : e ⟨s.val, Nat.lt_trans (hcard_eq ▸ s.isLt) i.isLt⟩ < e i :=
          e.strictMono (Fin.mk_lt_mk.mpr (hcard_eq ▸ s.isLt))
        have hmem' : e ⟨s.val, Nat.lt_trans (hcard_eq ▸ s.isLt) i.isLt⟩ ∈
            (binIndices q v).filter (fun s => s < e i) :=
          Finset.mem_filter.mpr ⟨hmem, hlt⟩
        exact (Finset.ext_iff.mp hpast_eq _).mpr hmem'
      · intro a b hab
        exact e.strictMono hab
    intro s
    exact (congrFun hfn_eq s).symm
  -- Now transport across `hcard_eq : past.card = i.val`
  have hfn : ∀ (n m : ℕ) (heq : n = m) (f : Fin n → Fin K) (g : Fin m → Fin K),
      (∀ s : Fin n, f s = g ⟨s.val, heq ▸ s.isLt⟩) → A n f = A m g := by
    intro n m heq
    subst heq
    intro f g hfg
    congr 1
    funext s
    exact hfg s
  apply hfn past.card i.val hcard_eq
  intro s
  dsimp [ySub]
  rw [hord s]
  rfl

theorem main : Statements.ThmUpperBound := by
  intro K T hT loss _hProper α hConcave A hReg q y
  let _ := Classical.decEq (Simplex K)
  set Q := distinctForecasts q
  have hQ_nonempty : Q.Nonempty := ⟨q ⟨0, hT⟩, Finset.mem_image.mpr ⟨⟨0, hT⟩, Finset.mem_univ _, rfl⟩⟩
  have hQ_card_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ_nonempty)
  -- Step 1: Partition cumulative loss across bins v ∈ Q
  have hpart_loss : cumLoss loss (algCalibeatingFromRegret A q y) y =
      ∑ v ∈ Q, ∑ t ∈ binIndices q v, loss (algCalibeatingFromRegret A q y t) (y t) := by
    unfold cumLoss binIndices
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun t _ => Finset.mem_image_of_mem q (Finset.mem_univ t)) _
  -- Step 2: Per-bin regret bound
  have hbin_reg : ∀ v ∈ Q,
      (∑ t ∈ binIndices q v, loss (algCalibeatingFromRegret A q y t) (y t)) -
        subsetBestConstLoss loss (binIndices q v) y ≤ α ((binCount q v : ℕ) : ℝ) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨t0, _, hqt0⟩
    have hv_nonempty : (binIndices q v).Nonempty :=
      ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqt0⟩⟩
    let e := (binIndices q v).orderEmbOfFin rfl
    let ySub : Fin (binCount q v) → Fin K := fun j => y (e j)
    have hloss_eq : ∑ t ∈ binIndices q v, loss (algCalibeatingFromRegret A q y t) (y t) =
        cumLoss loss (runOnlineAlg A ySub) ySub := by
      unfold cumLoss
      symm
      refine Finset.sum_nbij (fun j => e j) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.orderEmbOfFin_mem (binIndices q v) rfl j
      · intro a _ b _ h; exact e.injective h
      · intro t ht
        have hmem : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ht
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ _, rfl⟩
      · intro j _
        dsimp [ySub]
        rw [alg_on_bin_eq_runOnlineAlg A q y v j]
    have hbest_eq : subsetBestConstLoss loss (binIndices q v) y = bestConstLoss loss ySub := by
      unfold subsetBestConstLoss bestConstLoss subsetBestConstLoss
      have hU : (Finset.univ : Finset (Fin (binCount q v))).Nonempty :=
        ⟨⟨0, Finset.card_pos.mpr hv_nonempty⟩, Finset.mem_univ _⟩
      rw [dif_pos hv_nonempty, dif_pos hU]
      have hdist := subsetEmpDist_eq_univ_subseq (binIndices q v) hv_nonempty y
      rw [hdist]
      symm
      refine Finset.sum_nbij (fun j => e j) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.orderEmbOfFin_mem (binIndices q v) rfl j
      · intro a _ b _ h; exact e.injective h
      · intro t ht
        have hmem : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ht
        rcases hmem with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ _, rfl⟩
      · intro j _; rfl
    rw [hloss_eq, hbest_eq]
    exact hReg (binCount q v) ySub
  -- Step 3: Sum over bins and apply Jensen's inequality
  have hsum_counts : ∑ v ∈ Q, ((binCount q v : ℕ) : ℝ) = (T : ℝ) := by
    have hnat : ∑ v ∈ Q, binCount q v = T := by
      unfold binCount binIndices
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Q) (g := q) (f := fun _ : Fin T => (1 : ℕ))
        (fun t _ => Finset.mem_image_of_mem q (Finset.mem_univ t))
      simpa using hfib
    exact_mod_cast hnat
  have hsum_diff : cumLoss loss (algCalibeatingFromRegret A q y) y - refinementScore loss q y ≤
      ∑ v ∈ Q, α ((binCount q v : ℕ) : ℝ) := by
    rw [hpart_loss, refinementScore, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hbin_reg
  have hjensen : ∑ v ∈ Q, ((1 : ℝ) / (Q.card : ℝ)) * α ((binCount q v : ℕ) : ℝ) ≤
      α (∑ v ∈ Q, ((1 : ℝ) / (Q.card : ℝ)) * ((binCount q v : ℕ) : ℝ)) := by
    have h := hConcave.le_map_sum
      (t := Q) (w := fun _ => (1 : ℝ) / (Q.card : ℝ)) (p := fun v => ((binCount q v : ℕ) : ℝ))
      (fun _ _ => div_nonneg zero_le_one hQ_card_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hQ_card_pos.ne'])
      (fun _ _ => Set.mem_Ici.mpr (Nat.cast_nonneg _))
    simpa [smul_eq_mul] using h
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_counts] at hjensen
  have hmul : ∑ v ∈ Q, α ((binCount q v : ℕ) : ℝ) ≤
      (Q.card : ℝ) * α ((T : ℝ) / (Q.card : ℝ)) := by
    have hdiv : ((1 : ℝ) / (Q.card : ℝ)) * (T : ℝ) = (T : ℝ) / (Q.card : ℝ) := by ring
    rw [hdiv] at hjensen
    have hmul' := mul_le_mul_of_nonneg_left hjensen hQ_card_pos.le
    have hcancel : (Q.card : ℝ) * ((1 : ℝ) / (Q.card : ℝ) * ∑ v ∈ Q, α ((binCount q v : ℕ) : ℝ)) =
        ∑ v ∈ Q, α ((binCount q v : ℕ) : ℝ) := by
      field_simp [hQ_card_pos.ne']
    linarith
  exact le_trans hsum_diff hmul

end Proofs.ThmUpperBound
