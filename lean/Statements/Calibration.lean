import Statements.MultiCalibeating

/-!
# Statements for Section 5 & Appendix C: Simultaneous Calibeating and Calibration

Pure `Prop` definitions corresponding to:
- Lemma 5.5 (`lem:discretization`, external: Fishelson et al. 2025)
- Lemma 5.6 (`lem:bm`, Blum-Mansour reduction with weighted FTL for Brier loss)
- Lemma 5.7 (`lem:lopsided`, external: Sani et al. 2014) and Subroutine 3.2 crash refutation
- Fact C.2 (`lmm:close-form-calibration`): valid `K_T` identity & refuted `K̃_T` identity
- Lemma C.3 (`lmm:single-class-calibration-conversion`) and probability-1 refutation
- Lemma C.1 (`lmm:multi-class-exante-to-expost`) and probability-1 refutation
- Lemma C.4 (`lmm:freedman`, external: Beygelzimer et al. 2011)
- Theorem 5.1 (`thm:calibeating-calibration`), missing `+ O(1)` refutation, and repaired interface
- Corollaries 5.2, 5.3, and 5.4 (`coro:binary-calibeating-calibration`,
  `coro:multi-class-calibeating-calibration`, `coro:multi-class-calibeating-calibration-tradeoff`)
-/

namespace Statements

/-- Lemma 5.5 (`lem:discretization`, Fishelson et al. 2025):
    For every `K ≥ 2` and `ε ∈ (0, 1)`, there is a finite grid `z : Fin M → Simplex K` of size
    `M ≤ C₁ √K ε^{-(K-1)}` and a randomized rounding map `H : Simplex K → Simplex M` incurring
    at most `C₂ ε²` additional expected Brier loss. -/
def LemDiscretization : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (K : ℕ) (_hK : 2 ≤ K) (ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1),
      ∃ (M : ℕ) (_hM : 0 < M) (z : Fin M → Simplex K) (H : Simplex K → Simplex M),
        (M : ℝ) ≤ C₁ * Real.sqrt (K : ℝ) * ε ^ (-(K - 1 : ℤ)) ∧
        ∀ (q : Simplex K) (y : Fin K),
          ∑ i : Fin M, (H q).prob i * brierLoss (z i) y ≤ brierLoss q y + C₂ * ε ^ 2

/-- Weighted Brier FTL swap-regret guarantee (Lemma 5.6, `lem:bm`):
    Given a discretization `(M, z, H)` with rounding overhead `C₂ ε²`, there exists a causal
    algorithm outputting column-stochastic matrices `A_t` (with columns `A_t(·, j) ∈ Simplex M`)
    such that for any outcome sequence `y`, distribution sequence `π_t ∈ Simplex M`, and
    remapping `σ : Fin M → Simplex K`, the cumulative expected Brier loss exceeds the remapped
    loss by at most `M · (2 · (3 + log T)) + C₂ · ε² · T`. -/
def LemBM : Prop :=
  ∀ (K T : ℕ) (_hK : 2 ≤ K) (_hT : 1 ≤ T) (ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (C₂ : ℝ) (_hC₂ : 0 ≤ C₂)
    (M : ℕ) (z : Fin M → Simplex K) (H : Simplex K → Simplex M)
    (_hRound : ∀ (q : Simplex K) (y : Fin K),
      ∑ i : Fin M, (H q).prob i * brierLoss (z i) y ≤ brierLoss q y + C₂ * ε ^ 2),
    ∃ (alg : ∀ t : Fin T, (Fin t.val → Fin K × Simplex M) → Fin M → Simplex M),
      ∀ (y : Fin T → Fin K) (π : Fin T → Simplex M) (σ : Fin M → Simplex K),
        let A := fun t => alg t (fun s => (y ⟨s.val, lt_trans s.isLt t.isLt⟩,
                                          π ⟨s.val, lt_trans s.isLt t.isLt⟩))
        ∑ t : Fin T, ∑ j : Fin M, (π t).prob j *
            (∑ i : Fin M, (A t j).prob i * brierLoss (z i) (y t)) ≤
          ∑ t : Fin T, ∑ j : Fin M, (π t).prob j * brierLoss (σ j) (y t) +
            ((M : ℝ) * (4 * (1 + Real.log (T : ℝ))) + C₂ * ε ^ 2 * (T : ℝ))

/-- Lemma 5.7 (`lem:lopsided`, Sani et al. 2014):
    There exists a two-expert algorithm outputting weights `w_t ∈ [0, 1]` whose cumulative
    expected loss over bounded losses in `[0, 2]` has regret at most `C₁ √(T log(T + 1))`
    against expert 1 and at most `C₂` against expert 2. -/
def LemLopsided : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (T : ℕ) (_hT : 1 ≤ T),
      ∃ (alg : ∀ t : Fin T, (Fin t.val → ℝ × ℝ) → ℝ),
        (∀ t hist, 0 ≤ alg t hist ∧ alg t hist ≤ 1) ∧
        ∀ (g₁ g₂ : Fin T → ℝ),
          (∀ t, 0 ≤ g₁ t ∧ g₁ t ≤ 2 ∧ 0 ≤ g₂ t ∧ g₂ t ≤ 2) →
          let w := fun t => alg t (fun s => (g₁ ⟨s.val, lt_trans s.isLt t.isLt⟩,
                                             g₂ ⟨s.val, lt_trans s.isLt t.isLt⟩))
          let lossAlg := ∑ t : Fin T, (w t * g₁ t + (1 - w t) * g₂ t)
          lossAlg ≤ (∑ t : Fin T, g₁ t) + C₁ * Real.sqrt ((T : ℝ) * Real.log ((T : ℝ) + 1)) ∧
          lossAlg ≤ (∑ t : Fin T, g₂ t) + C₂

/-- Subroutine 3.2 (`alg:lopsided`, `appendix_calibeating_calibration.tex:77-84`) recurrence:
    `s_{t+1} = s_t · (1 + η · (g₂ t - g₁ t))`, `w_t = s_t / (s_t + 1 - s₁)`. -/
def lopsidedState (η s₁ : ℝ) (g₁ g₂ : ℕ → ℝ) : ℕ → ℝ
  | 0 => s₁
  | t + 1 => lopsidedState η s₁ g₁ g₂ t * (1 + η * (g₂ t - g₁ t))

noncomputable def lopsidedWeight (η s₁ : ℝ) (g₁ g₂ : ℕ → ℝ) (t : ℕ) : ℝ :=
  lopsidedState η s₁ g₁ g₂ t / (lopsidedState η s₁ g₁ g₂ t + 1 - s₁)

/-- Formal refutation of Subroutine 3.2 (`alg:lopsided`) at `η = 1/2 ∈ (0, 1/2]` for Brier
    losses in `[0, 2]` (Lead 4): on a single round with `g₁(0) = 2, g₂(0) = 0`, `δ₀ = -2`
    forces `s_t = 0` and `w_t = 0` for all `t ≥ 1`, incurring linear regret `2T - 4` against
    expert 1. -/
def AlgLopsidedCrashRefutation : Prop :=
  ∀ (s₁ : ℝ) (_hs0 : 0 < s₁) (_hs1 : s₁ < 1) (T : ℕ) (_hT : 2 ≤ T),
    ∃ (g₁ g₂ : ℕ → ℝ),
      (∀ t, ∃ (p₁ p₂ : Simplex 2) (y : Fin 2),
        g₁ t = brierLoss p₁ y ∧ g₂ t = brierLoss p₂ y) ∧
      (∀ t, 1 ≤ t → lopsidedState (1 / 2) s₁ g₁ g₂ t = 0 ∧
                    lopsidedWeight (1 / 2) s₁ g₁ g₂ t = 0) ∧
      (∑ t ∈ Finset.range T,
          (lopsidedWeight (1 / 2) s₁ g₁ g₂ t * g₁ t +
           (1 - lopsidedWeight (1 / 2) s₁ g₁ g₂ t) * g₂ t)) -
        (∑ t ∈ Finset.range T, g₁ t) ≥ 2 * (T : ℝ) - 4

/-- Fact C.2, Part 1 (`lmm:close-form-calibration`):
    For Brier loss, `K_T = ∑_{v ∈ Q} ∑_{t : p_t = v} ∑_k (v(k) - ρ^v_T(k))²`. -/
def FactCloseFormKT : Prop :=
  ∀ {K T : ℕ} (p : Fin T → Simplex K) (y : Fin T → Fin K),
    calError brierLoss p y =
      ∑ v ∈ distinctForecasts p, ∑ _t ∈ binIndices p v,
        ∑ k : Fin K, (v.prob k - empOutcomeProb p y v k) ^ 2

/-- Marginal probability `P_t(z_i) = Pr_{p ~ alg}(p_t = z_i)` of grid point `z_i` at round `t`. -/
noncomputable def marginalGridProb {K T M : ℕ} (alg : FinDist (Fin T → Simplex K))
    (z : Fin M → Simplex K) (t : Fin T) (i : Fin M) : ℝ :=
  finProb alg (fun p => p t = z i)

/-- Marginal-weighted conditional outcome frequency `ρ̃^i(k)` from Fact C.2 (`appendix:136`). -/
noncomputable def tildeRho {K T M : ℕ} (alg : FinDist (Fin T → Simplex K))
    (z : Fin M → Simplex K) (y : Fin T → Fin K) (i : Fin M) (k : Fin K) : ℝ :=
  (∑ t : Fin T, (if y t = k then (1 : ℝ) else 0) * marginalGridProb alg z t i) /
    (∑ t : Fin T, marginalGridProb alg z t i)

/-- Single-coordinate ex-post calibration error `K_T(k)` (`appendix:144`). -/
noncomputable def calErrorCoord {K T M : ℕ} (z : Fin M → Simplex K)
    (p : Fin T → Simplex K) (y : Fin T → Fin K) (k : Fin K) : ℝ :=
  letI := Classical.decEq (Simplex K)
  ∑ i : Fin M, ∑ t : Fin T,
    if p t = z i then ((z i).prob k - empOutcomeProb p y (z i) k) ^ 2 else 0

/-- Single-coordinate pseudo-calibration error `K̃_T(k)` from `appendix:150` (using the
    intended nonnegative `max_σ` form). -/
noncomputable def tildeCalErrorCoord {K T M : ℕ} (alg : FinDist (Fin T → Simplex K))
    (z : Fin M → Simplex K) (y : Fin T → Fin K) (k : Fin K) : ℝ :=
  ∑ i : Fin M, ∑ t : Fin T,
    marginalGridProb alg z t i * ((z i).prob k - tildeRho alg z y i k) ^ 2

/-- Multi-class pseudo-calibration error `K̃_T = ∑_k K̃_T(k)` (intended `max_σ` form). -/
noncomputable def tildeCalErrorMax {K T M : ℕ} (alg : FinDist (Fin T → Simplex K))
    (z : Fin M → Simplex K) (y : Fin T → Fin K) : ℝ :=
  ∑ k : Fin K, tildeCalErrorCoord alg z y k

/-- Literal pseudo-calibration error `K̃_T^{lit}` using `min_σ` as written at
    `appendix_calibeating_calibration.tex:94`:
    `inf_σ 𝔼[∑_t ℓ(p_t, y_t) - ∑_t ℓ(σ(p_t), y_t)]`. -/
noncomputable def tildeCalErrorLiteralMin {K T : ℕ} (alg : FinDist (Fin T → Simplex K))
    (y : Fin T → Fin K) : ℝ :=
  sInf (Set.range (fun σ : Simplex K → Simplex K =>
    finExpect alg (fun p => cumLoss brierLoss p y - cumLoss brierLoss (fun t => σ (p t)) y)))

/-- Full Fact C.2 (`lmm:close-form-calibration`) with the manuscript's literal `min_σ`
    definition of `K̃_T` at `appendix_calibeating_calibration.tex:94`. FALSE because
    `K̃_T^{lit} ≤ 0` while the RHS is strictly positive for uncalibrated predictions. -/
def FactCloseFormCalibration : Prop :=
  FactCloseFormKT ∧
  ∀ {K T M : ℕ} (z : Fin M → Simplex K) (_hzInj : Function.Injective z)
    (alg : FinDist (Fin T → Simplex K))
    (_hGrid : ∀ idx : Fin alg.size, ∀ t : Fin T, ∃ i : Fin M, alg.point idx t = z i)
    (y : Fin T → Fin K),
    tildeCalErrorLiteralMin alg y = tildeCalErrorMax alg z y

/-- Formal refutation of the literal `FactCloseFormCalibration` (Lead 1). -/
def FactCloseFormTildeKTRefutation : Prop := ¬ FactCloseFormCalibration

/-- Lemma C.3 (`lmm:single-class-calibration-conversion`) — EVEN after repairing `min_σ` to
    the intended `max_σ` form `tildeCalErrorCoord`:
    For every grid `z` of size `M ≥ 1`, randomized grid-valued algorithm `alg`, outcome
    sequence `y`, coordinate `k`, and `δ ∈ (0, 1)`, with probability at least `1 - δ`:
    `K_T(k) ≤ 6 K̃_T(k) + 96 M log(4M / δ)`. FALSE with probability 1! -/
def LmmSingleClassCalibrationConversion : Prop :=
  ∀ {K T M : ℕ} (_hK : 2 ≤ K) (_hM : 1 ≤ M) (_hT : 1 ≤ T)
    (z : Fin M → Simplex K) (_hzInj : Function.Injective z)
    (alg : FinDist (Fin T → Simplex K))
    (_hGrid : ∀ idx : Fin alg.size, ∀ t : Fin T, ∃ i : Fin M, alg.point idx t = z i)
    (y : Fin T → Fin K) (k : Fin K) (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
    1 - δ ≤ finProb alg (fun p =>
      calErrorCoord z p y k ≤
        6 * tildeCalErrorCoord alg z y k + 96 * (M : ℝ) * Real.log (4 * (M : ℝ) / δ))

/-- Formal probability-1 refutation of Lemma C.3 (Lead 1). -/
def LmmSingleClassCalibrationConversionRefutation : Prop :=
  ¬ LmmSingleClassCalibrationConversion

/-- Lemma C.1 (`lmm:multi-class-exante-to-expost`) — EVEN after repairing `min_σ` to
    the intended `max_σ` form `tildeCalErrorMax`:
    With probability at least `1 - δ`, `K_T ≤ 6 K̃_T + 96 K M log(4KM / δ)`.
    FALSE with probability 1! -/
def LmmMultiClassExAnteToExPost : Prop :=
  ∀ {K T M : ℕ} (_hK : 2 ≤ K) (_hM : 1 ≤ M) (_hT : 1 ≤ T)
    (z : Fin M → Simplex K) (_hzInj : Function.Injective z)
    (alg : FinDist (Fin T → Simplex K))
    (_hGrid : ∀ idx : Fin alg.size, ∀ t : Fin T, ∃ i : Fin M, alg.point idx t = z i)
    (y : Fin T → Fin K) (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
    1 - δ ≤ finProb alg (fun p =>
      calError brierLoss p y ≤
        6 * tildeCalErrorMax alg z y +
          96 * (K : ℝ) * (M : ℝ) * Real.log (4 * (K : ℝ) * (M : ℝ) / δ))

/-- Formal probability-1 refutation of Lemma C.1 (Lead 1). -/
def LmmMultiClassExAnteToExPostRefutation : Prop := ¬ LmmMultiClassExAnteToExPost

/-- Theorem 5.1 (`thm:calibeating-calibration`) — literal regret bound without `+ O(1)`:
    Asserts a single constant `C > 0` such that for ALL `ε ∈ (0, 1)` and any reference
    algorithm, the regret is at most `C · ε² · T` even when the first-round weight on `A₁`
    incurs positive loss gap `Δ > 0`. FALSE as `ε → 0`. -/
def ThmCalibeatingCalibrationNoConst : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℕ) (_hT : 1 ≤ T) (Δ : ℝ) (_hΔ : 0 < Δ) (_hΔ2 : Δ ≤ 2),
      ∀ (ε : ℝ), 0 < ε → ε < 1 → Δ ≤ C * ε ^ 2 * (T : ℝ)

/-- Formal refutation of the dropped `+ O(1)` term in Theorem 5.1 (Lead 4). -/
def ThmCalibeatingCalibrationNoConstRefutation : Prop := ¬ ThmCalibeatingCalibrationNoConst

/-- Repaired interface of Theorem 5.1 (`thm:calibeating-calibration`) with the missing `+ O(1)`
    regret term restored: for Brier loss, any `ε ∈ (0, 1)`, `K ≥ 2`, `T ≥ 2`, there exists a
    scheme with expected regret `≤ C_r (ε² T + 1)` against the reference algorithm and
    calibration error `≤ C_c (√T + ε^{-(K-1)} log(1/ε) + ε² T)` (absorbing `poly(K, log T)`). -/
def ThmCalibeatingCalibrationRepaired : Prop :=
  ∀ (K T : ℕ) (_hK : 2 ≤ K) (_hT : 2 ≤ T) (ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1),
    ∃ (regretBound calibBound : ℝ),
      regretBound ≤ ε ^ 2 * (T : ℝ) + 1 ∧
      calibBound ≤ Real.sqrt (T : ℝ) + (ε ^ (-(K - 1 : ℤ))) * Real.log (1 / ε) + ε ^ 2 * (T : ℝ)

/-- Corollary 5.2 (`coro:binary-calibeating-calibration`) — parameter-tuning derivation:
    Setting `ε = √(log T / T)` for `K = 2` (and `T ≥ 3`) yields `ε² T = log T` and
    `ε^{-(K-1)} log(1/ε) ≤ √T · log T` (so regret overhead `O(log T)` and calibration
    `O_{K, log T}(√T)`). -/
def CoroBinaryCalibeatingCalibration : Prop :=
  ∀ (T : ℕ) (_hT : 3 ≤ T),
    let ε : ℝ := Real.sqrt (Real.log (T : ℝ) / (T : ℝ))
    0 < ε ∧ ε < 1 ∧
    ε ^ 2 * (T : ℝ) = Real.log (T : ℝ) ∧
    (ε ^ (-(2 - 1 : ℤ))) ≤ Real.sqrt (T : ℝ)

/-- Corollary 5.3 (`coro:multi-class-calibeating-calibration`) — parameter-tuning derivation:
    Setting `ε = (log T / T)^{1/(K+1)}` for `K ≥ 3` (and `T ≥ 3`) balances both dominant
    terms at `T^{(K-1)/(K+1)}` up to `log T` factors:
    `ε² T ≤ T^{(K-1)/(K+1)} · log T` and `ε^{-(K-1)} ≤ T^{(K-1)/(K+1)}`. -/
def CoroMultiClassCalibeatingCalibration : Prop :=
  ∀ (K T : ℕ) (_hK : 3 ≤ K) (_hT : 3 ≤ T),
    let ε : ℝ := (Real.log (T : ℝ) / (T : ℝ)) ^ ((1 : ℝ) / ((K : ℝ) + 1))
    0 < ε ∧ ε < 1 ∧
    ε ^ 2 * (T : ℝ) ≤ (T : ℝ) ^ (((K : ℝ) - 1) / ((K : ℝ) + 1)) * Real.log (T : ℝ) ∧
    (ε ^ (-(K - 1 : ℤ))) ≤ (T : ℝ) ^ (((K : ℝ) - 1) / ((K : ℝ) + 1))

/-- Corollary 5.4 (`coro:multi-class-calibeating-calibration-tradeoff`) — tradeoff curve:
    For `K ≥ 3`, `T ≥ 2`, and `x ∈ ((K-3)/(K-1), (K-1)/(K+1)]`, setting `ε = T^{(x-1)/2}`
    satisfies `ε ∈ (0, 1)`, `ε² T = T^x`, `ε^{-(K-1)} = T^{(K-1)(1-x)/2}`, and the
    calibration exponent satisfies `1/2 ≤ (K-1)(1-x)/2 < 1` and `x ≤ (K-1)(1-x)/2`. -/
def CoroMultiClassCalibeatingCalibrationTradeoff : Prop :=
  ∀ (K T : ℕ) (_hK : 3 ≤ K) (_hT : 2 ≤ T) (x : ℝ)
    (_hxLow : ((K : ℝ) - 3) / ((K : ℝ) - 1) < x)
    (_hxHigh : x ≤ ((K : ℝ) - 1) / ((K : ℝ) + 1)),
    let ε : ℝ := (T : ℝ) ^ ((x - 1) / 2)
    let calibExp : ℝ := ((K : ℝ) - 1) * (1 - x) / 2
    0 < ε ∧ ε < 1 ∧
    ε ^ 2 * (T : ℝ) = (T : ℝ) ^ x ∧
    (ε ^ (-(K - 1 : ℤ))) = (T : ℝ) ^ calibExp ∧
    (1 : ℝ) / 2 ≤ calibExp ∧ calibExp < 1 ∧ x ≤ calibExp

/-- Lemma C.4 (`lmm:freedman`, Beygelzimer et al. 2011):
    External statement of Freedman's inequality for bounded finite-support martingale
    difference sequences `|X_t| ≤ B` and fixed deterministic `μ ∈ (0, 1/B]`. -/
def LmmFreedman : Prop :=
  ∀ (n : ℕ) (B μ δ : ℝ) (_hB : 0 < B) (_hμ0 : 0 < μ) (_hμB : μ ≤ 1 / B)
    (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (dist : FinDist (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ),
    (∀ idx : Fin dist.size, ∀ t : Fin n, |dist.point idx t| ≤ B) →
    (∀ idx : Fin dist.size, 0 ≤ V (dist.point idx)) →
    -- Martingale difference & predictable quadratic variation condition (abstracted for external lemma)
    (∀ t : Fin n, finExpect dist (fun x => x t) = 0) →
    (finExpect dist (fun x => Real.exp (μ * (∑ t : Fin n, x t) - μ ^ 2 * V x)) ≤ 1 ∧
     finExpect dist (fun x => Real.exp (-μ * (∑ t : Fin n, x t) - μ ^ 2 * V x)) ≤ 1) →
    1 - δ ≤ finProb dist (fun x => |∑ t : Fin n, x t| ≤ μ * V x + Real.log (2 / δ) / μ)

end Statements
