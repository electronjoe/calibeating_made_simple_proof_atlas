import Prelude

/-!
# Core Definitions for "Calibeating Made Simple" (arXiv:2603.22167v1)

Pure `Prop` and data-type definitions matching Section 2 (Model) of the manuscript:
- Probability simplex `Simplex K`
- Proper scoring losses (`ProperLoss K`) and Brier loss (`brierLoss`)
- Cumulative loss `cumLoss`, bin counts `binCount`, empirical conditional distribution
  `empOutcomeDist`, refinement score `refinementScore`, calibration error `calError`,
  and static hindsight regret `regret`
- Finite-support probability distributions (`FinDist`), deterministic and randomized
  online learners, calibeating algorithms, experts algorithms, and multi-calibeating algorithms
- Mixability (Definition 3.3) and exp-concavity
-/

namespace Statements

/-- The probability simplex `Δ_K = {p ∈ ℝ^K : p_k ≥ 0, ∑_k p_k = 1}`. -/
structure Simplex (K : ℕ) where
  prob : Fin K → ℝ
  nonneg : ∀ k : Fin K, 0 ≤ prob k
  sum_eq_one : ∑ k : Fin K, prob k = 1

/-- Standard basis vector `e_y ∈ Δ_K` representing outcome `y ∈ Fin K`. -/
def basisSimplex {K : ℕ} (y : Fin K) : Simplex K where
  prob := fun k => if k = y then 1 else 0
  nonneg := fun k => by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Expected loss `ℓ(p, q) = 𝔼_{y ~ q}[ℓ(p, y)]`. -/
def expectedLoss {K : ℕ} (loss : Simplex K → Fin K → ℝ) (p q : Simplex K) : ℝ :=
  ∑ k : Fin K, q.prob k * loss p k

/-- A scoring loss `ℓ : Δ_K × [K] → ℝ` is proper if `q ∈ argmin_p ℓ(p, q)` for all `q ∈ Δ_K`. -/
def IsProperLoss {K : ℕ} (loss : Simplex K → Fin K → ℝ) : Prop :=
  ∀ q p : Simplex K, expectedLoss loss q q ≤ expectedLoss loss p q

/-- A loss is bounded by `[0, B]` (or `|ℓ(p, y)| ≤ B`). -/
def IsBoundedLoss {K : ℕ} (loss : Simplex K → Fin K → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ p : Simplex K, ∀ y : Fin K, 0 ≤ loss p y ∧ loss p y ≤ B

/-- Brier loss `ℓ(p, y) = ‖p - e_y‖₂²`. -/
def brierLoss {K : ℕ} (p : Simplex K) (y : Fin K) : ℝ :=
  ∑ k : Fin K, (p.prob k - if k = y then (1 : ℝ) else 0) ^ 2

/-- Cumulative loss `L_T(p_{1:T}, y_{1:T}) = ∑_{t=1}^T ℓ(p_t, y_t)`. -/
def cumLoss {K T : ℕ} (loss : Simplex K → Fin K → ℝ)
    (p : Fin T → Simplex K) (y : Fin T → Fin K) : ℝ :=
  ∑ t : Fin T, loss (p t) (y t)

/-- Set of rounds where external forecast equals `v`. -/
noncomputable def binIndices {K T : ℕ} (q : Fin T → Simplex K) (v : Simplex K) : Finset (Fin T) :=
  letI := Classical.decEq (Simplex K)
  Finset.univ.filter (fun t => q t = v)

/-- Number of rounds `n_T(v)` where external forecast equals `v`. -/
noncomputable def binCount {K T : ℕ} (q : Fin T → Simplex K) (v : Simplex K) : ℕ :=
  (binIndices q v).card

/-- The set `Q = {q_t : t ∈ [T]}` of distinct external forecast values. -/
noncomputable def distinctForecasts {K T : ℕ} (q : Fin T → Simplex K) : Finset (Simplex K) :=
  letI := Classical.decEq (Simplex K)
  Finset.univ.image q

/-- Empirical outcome distribution on an arbitrary subset of rounds `S ⊆ Fin T`. -/
noncomputable def subsetEmpDistProb {K T : ℕ} (S : Finset (Fin T)) (y : Fin T → Fin K)
    (k : Fin K) : ℝ :=
  (∑ t ∈ S, if y t = k then (1 : ℝ) else 0) / (S.card : ℝ)

/-- Empirical outcome distribution on a nonempty subset `S` as an element of `Simplex K`. -/
noncomputable def subsetEmpDist {K T : ℕ} (S : Finset (Fin T)) (hS : S.Nonempty)
    (y : Fin T → Fin K) : Simplex K where
  prob := subsetEmpDistProb S y
  nonneg := fun k => by
    unfold subsetEmpDistProb
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro t _
      split_ifs <;> norm_num
    · exact Nat.cast_nonneg _
  sum_eq_one := by
    unfold subsetEmpDistProb
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ S, ∑ k : Fin K, (if y t = k then (1 : ℝ) else 0) = 1 := by
      intro t _
      simp
    rw [Finset.sum_congr rfl hinner]
    simp [hcard]

/-- Empirical conditional outcome distribution `ρ^v_T` on bin `v` (returning `0` on empty bins). -/
noncomputable def empOutcomeProb {K T : ℕ} (q : Fin T → Simplex K) (y : Fin T → Fin K)
    (v : Simplex K) (k : Fin K) : ℝ :=
  subsetEmpDistProb (binIndices q v) y k

/-- Best constant hindsight loss over a subset of rounds `S`, computed at the empirical mean
    (which attains the global minimum over `Δ_K` for every proper scoring loss). -/
noncomputable def subsetBestConstLoss {K T : ℕ} (loss : Simplex K → Fin K → ℝ)
    (S : Finset (Fin T)) (y : Fin T → Fin K) : ℝ :=
  if hS : S.Nonempty then
    ∑ t ∈ S, loss (subsetEmpDist S hS y) (y t)
  else 0

/-- Refinement score `R_T(q_{1:T}, y_{1:T}) = ∑_{v ∈ Q} min_{u ∈ Δ_K} ∑_{t : q_t = v} ℓ(u, y_t)`. -/
noncomputable def refinementScore {K T : ℕ} (loss : Simplex K → Fin K → ℝ)
    (q : Fin T → Simplex K) (y : Fin T → Fin K) : ℝ :=
  ∑ v ∈ distinctForecasts q, subsetBestConstLoss loss (binIndices q v) y

/-- Calibration error `K_T(p_{1:T}, y_{1:T}) = L_T(p_{1:T}, y_{1:T}) - R_T(p_{1:T}, y_{1:T})`. -/
noncomputable def calError {K T : ℕ} (loss : Simplex K → Fin K → ℝ)
    (p : Fin T → Simplex K) (y : Fin T → Fin K) : ℝ :=
  cumLoss loss p y - refinementScore loss p y

/-- Best constant hindsight loss over the full horizon `Fin T`. -/
noncomputable def bestConstLoss {K T : ℕ} (loss : Simplex K → Fin K → ℝ)
    (y : Fin T → Fin K) : ℝ :=
  subsetBestConstLoss loss Finset.univ y

/-- Static regret `Reg_T(p_{1:T}, y_{1:T}) = L_T(p_{1:T}, y_{1:T}) - min_{u ∈ Δ_K} L_T(u, y_{1:T})`. -/
noncomputable def regret {K T : ℕ} (loss : Simplex K → Fin K → ℝ)
    (p : Fin T → Simplex K) (y : Fin T → Fin K) : ℝ :=
  cumLoss loss p y - bestConstLoss loss y

/-- A finite-support probability distribution over an arbitrary type `α`. -/
structure FinDist (α : Type*) where
  size : ℕ
  weight : Fin size → ℝ
  point : Fin size → α
  nonneg : ∀ i : Fin size, 0 ≤ weight i
  sum_eq_one : ∑ i : Fin size, weight i = 1

/-- Expectation of `f : α → ℝ` under a finite-support probability distribution `μ`. -/
def finExpect {α : Type*} (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ i : Fin μ.size, μ.weight i * f (μ.point i)

/-- Probability of a predicate `P` under a finite-support distribution `μ`. -/
noncomputable def finProb {α : Type*} (μ : FinDist α) (P : α → Prop) : ℝ :=
  letI := Classical.decPred P
  ∑ i : Fin μ.size, if P (μ.point i) then μ.weight i else 0

/-- An anytime (horizon-oblivious) deterministic online learner: maps past outcome history
    `Fin t → Fin K` to the next prediction in `Simplex K`. -/
def OnlineAlg (K : ℕ) : Type :=
  ∀ t : ℕ, (Fin t → Fin K) → Simplex K

/-- Run an anytime online learner `A` sequentially on an outcome sequence `y : Fin T → Fin K`. -/
def runOnlineAlg {K T : ℕ} (A : OnlineAlg K) (y : Fin T → Fin K) : Fin T → Simplex K :=
  fun t => A t.val (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩)

/-- A deterministic online learner achieves anytime regret bound `α : ℕ → ℝ` for `loss`. -/
def HasOnlineRegret {K : ℕ} (loss : Simplex K → Fin K → ℝ)
    (A : OnlineAlg K) (α : ℕ → ℝ) : Prop :=
  ∀ (T : ℕ) (y : Fin T → Fin K), regret loss (runOnlineAlg A y) y ≤ α T

/-- A deterministic calibeating algorithm at horizon `T`: maps past external forecasts,
    current external forecast, and past outcomes to a prediction `p_t ∈ Δ_K`. -/
def DetCalibeatingAlg (K T : ℕ) : Type :=
  ∀ t : Fin T, (Fin (t.val + 1) → Simplex K) → (Fin t.val → Fin K) → Simplex K

/-- Run a deterministic calibeating algorithm on `(q, y)`. -/
def runDetCalibeating {K T : ℕ} (A : DetCalibeatingAlg K T)
    (q : Fin T → Simplex K) (y : Fin T → Fin K) : Fin T → Simplex K :=
  fun t =>
    A t
      (fun s => q ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩)
      (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩)

/-- A randomized calibeating algorithm is a finite distribution over deterministic ones. -/
abbrev RandCalibeatingAlg (K T : ℕ) : Type := FinDist (DetCalibeatingAlg K T)

/-- A deterministic multi-calibeating (or experts) algorithm with `N` external forecasters. -/
def DetMultiAlg (K N T : ℕ) : Type :=
  ∀ t : Fin T, (Fin (t.val + 1) → Fin N → Simplex K) → (Fin t.val → Fin K) → Simplex K

/-- Run a deterministic multi-forecaster algorithm on `(q, y)`. -/
def runDetMulti {K N T : ℕ} (M : DetMultiAlg K N T)
    (q : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) : Fin T → Simplex K :=
  fun t =>
    M t
      (fun s => q ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩)
      (fun s => y ⟨s.val, lt_trans s.isLt t.isLt⟩)

/-- A randomized multi-calibeating / experts algorithm. -/
abbrev RandMultiAlg (K N T : ℕ) : Type := FinDist (DetMultiAlg K N T)

/-- Expected multi-calibeating excess loss of `M` on `(q, y)` against forecaster `n`. -/
noncomputable def expectedMultiCalibeatingExcess {K N T : ℕ}
    (loss : Simplex K → Fin K → ℝ) (M : RandMultiAlg K N T)
    (q : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N) : ℝ :=
  finExpect M (fun D => cumLoss loss (runDetMulti D q y) y) -
    refinementScore loss (fun t => q t n) y

/-- Expected experts regret of `E` on `(pExp, y)` against expert `n`. -/
def expectedExpertRegret {K N T : ℕ}
    (loss : Simplex K → Fin K → ℝ) (E : RandMultiAlg K N T)
    (pExp : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N) : ℝ :=
  finExpect E (fun D => cumLoss loss (runDetMulti D pExp y) y) -
    cumLoss loss (fun t => pExp t n) y

/-- Algorithm 1 (`alg:calibeating-from-regret`): Bin-wise independent copies of `A`.
    At round `t`, feeds `A` the subsequence of past outcomes on rounds `s < t` with `q s = q t`. -/
noncomputable def algCalibeatingFromRegret {K T : ℕ} (A : OnlineAlg K)
    (q : Fin T → Simplex K) (y : Fin T → Fin K) : Fin T → Simplex K :=
  fun t =>
    letI := Classical.decEq (Simplex K)
    let past : Finset (Fin T) := Finset.univ.filter (fun s => s.val < t.val ∧ q s = q t)
    let ordered := past.orderEmbOfFin rfl
    A past.card (fun i => y (ordered i))

/-- Definition 3.3 (`def:exp-concavity` in `calibeating.tex:81-85`):
    A loss `ℓ` is `η`-mixable (over finite-support distributions `π` on `Δ_K`) if for every
    `π`, there exists `p_π ∈ Δ_K` such that `exp(-η ℓ(p_π, y)) ≥ 𝔼_{p ~ π}[exp(-η ℓ(p, y))]`
    for all outcomes `y ∈ Fin K`. -/
def IsEtaMixable {K : ℕ} (loss : Simplex K → Fin K → ℝ) (η : ℝ) : Prop :=
  0 < η ∧
  ∀ π : FinDist (Simplex K), ∃ p_π : Simplex K, ∀ y : Fin K,
    finExpect π (fun p => Real.exp (-η * loss p y)) ≤ Real.exp (-η * loss p_π y)

/-- Posterior mean `𝔼_{p ~ π}[p] ∈ Δ_K` of a finite-support distribution `π` on `Δ_K`. -/
def simplexMean {K : ℕ} (π : FinDist (Simplex K)) : Simplex K where
  prob := fun k => finExpect π (fun p => p.prob k)
  nonneg := fun k => by
    unfold finExpect
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (π.nonneg i) ((π.point i).nonneg k)
  sum_eq_one := by
    unfold finExpect
    rw [Finset.sum_comm]
    have h : ∀ i : Fin π.size, ∑ k : Fin K, π.weight i * (π.point i).prob k = π.weight i := by
      intro i
      rw [← Finset.mul_sum, (π.point i).sum_eq_one, mul_one]
    rw [Finset.sum_congr rfl (fun i _ => h i), π.sum_eq_one]

/-- A loss `ℓ` is `η`-exp-concave if `p ↦ exp(-η ℓ(p, y))` is concave on `Δ_K` for every `y`,
    i.e., the posterior mean `p_π = 𝔼_π[p]` satisfies the mixability inequality. -/
def IsEtaExpConcave {K : ℕ} (loss : Simplex K → Fin K → ℝ) (η : ℝ) : Prop :=
  0 < η ∧
  ∀ π : FinDist (Simplex K), ∀ y : Fin K,
    finExpect π (fun p => Real.exp (-η * loss p y)) ≤
      Real.exp (-η * loss (simplexMean π) y)

/-- A loss `ℓ(·, y)` is convex on `Δ_K` for every outcome `y`. -/
def IsConvexLoss {K : ℕ} (loss : Simplex K → Fin K → ℝ) : Prop :=
  ∀ (p q : Simplex K) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (y : Fin K),
    let mix : Simplex K := {
      prob := fun k => θ * p.prob k + (1 - θ) * q.prob k
      nonneg := fun k => add_nonneg (mul_nonneg h0 (p.nonneg k))
        (mul_nonneg (sub_nonneg.mpr h1) (q.nonneg k))
      sum_eq_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            p.sum_eq_one, q.sum_eq_one]
        ring
    }
    loss mix y ≤ θ * loss p y + (1 - θ) * loss q y

end Statements
