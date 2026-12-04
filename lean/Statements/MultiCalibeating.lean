import Statements.Calibeating

/-!
# Statements for Section 4: Multi-Calibeating = Calibeating + Expert Problem

Pure `Prop` definitions corresponding to:
- Theorem 4.1 (`thm:upper-bound-multi-calibeating`)
- Corollary 4.2 (`coro:upper-bound-multi-bounded-loss`)
- Corollary 4.3 (`coro:upper-bound-multi-mixable`) and its formal refutation
- Theorem 4.4 (`thm:lower bound-multi-calibeating`)
- Corollary 4.5 (`coro:lower-bound-multi-bounded`) and its `|Q| = 1` formal refutation
- Corollary 4.6 (`coro:lower-bound-multi-brier-log`) and its `|Q| = 1` formal refutation
-/

namespace Statements

/-- Algorithm 2 (`alg:bestN-general`): Compose `N` deterministic calibeating subroutines
    `A_n` (one per external forecaster) with a randomized experts aggregator `E`. -/
def composeMultiCalibeating {K N T : ℕ}
    (sub : Fin N → DetCalibeatingAlg K T) (E : RandMultiAlg K N T) : RandMultiAlg K N T where
  size := E.size
  weight := E.weight
  point := fun i t qHist yHist =>
    E.point i t
      (fun s n =>
        sub n ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩
          (fun u => qHist ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt s.isLt)⟩ n)
          (fun u => yHist ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_of_lt_succ s.isLt)⟩))
      yHist
  nonneg := E.nonneg
  sum_eq_one := E.sum_eq_one

/-- Theorem 4.1 (`thm:upper-bound-multi-calibeating`):
    For any loss `ℓ`, any calibeating subroutines `sub n` achieving calibeating rate `α_T`,
    and any experts algorithm `E` achieving expected regret `γ_T`, Algorithm 2 achieves
    expected multi-calibeating rate `α_T + γ_T`. -/
def ThmUpperBoundMultiCalibeating : Prop :=
  ∀ {K N T : ℕ} (loss : Simplex K → Fin K → ℝ) (αT γT : ℝ)
    (sub : Fin N → DetCalibeatingAlg K T)
    (_hSub : ∀ (n : Fin N) (q : Fin T → Simplex K) (y : Fin T → Fin K),
      cumLoss loss (runDetCalibeating (sub n) q y) y ≤ refinementScore loss q y + αT)
    (E : RandMultiAlg K N T)
    (_hExp : ∀ (pExp : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N),
      expectedExpertRegret loss E pExp y n ≤ γT)
    (q : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N),
    expectedMultiCalibeatingExcess loss (composeMultiCalibeating sub E) q y n ≤ αT + γT

/-- Corollary 4.2 (`coro:upper-bound-multi-bounded-loss`):
    Combining Theorem 4.1 with Corollary 3.2 (calibeating rate `C₁ √(m K T)` when every
    forecaster uses at most `m` distinct values) and Hedge (`C₂ √(T log N)`) yields expected
    multi-calibeating rate `C₁ √(m K T) + C₂ √(T log N)`. -/
def CoroUpperBoundMultiBoundedLoss : Prop :=
  ∀ {K N T m : ℕ} (_hT : 0 < T)
    (loss : Simplex K → Fin K → ℝ) (_hProper : IsProperLoss loss)
    (B C₁ C₂ : ℝ) (_hBdd : IsBoundedLoss loss B) (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (A : OnlineAlg K)
    (_hReg : HasOnlineRegret loss A (fun n => C₁ * Real.sqrt ((K : ℝ) * (n : ℝ))))
    (E : RandMultiAlg K N T)
    (_hExp : ∀ (pExp : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N),
      expectedExpertRegret loss E pExp y n ≤ C₂ * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)))
    (q : Fin T → Fin N → Simplex K) (y : Fin T → Fin K)
    (_hCard : ∀ n : Fin N, (distinctForecasts (fun t => q t n)).card ≤ m)
    (n : Fin N),
    expectedMultiCalibeatingExcess loss
      (composeMultiCalibeating (fun _ => fun t qh yh =>
        letI := Classical.decEq (Simplex K)
        let past : Finset (Fin t.val) :=
          Finset.univ.filter (fun s => qh ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ = qh ⟨t.val, Nat.lt_succ_self _⟩)
        let ordered := past.orderEmbOfFin rfl
        A past.card (fun i => yh (ordered i))) E) q y n ≤
      C₁ * Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) +
        C₂ * Real.sqrt ((T : ℝ) * Real.log (N : ℝ))

/-- Corollary 4.3 (`coro:upper-bound-multi-mixable`) — EWOO / linear-mixture Hedge claim:
    Requires `η'`-exp-concavity for general `η`-mixable convex bounded proper losses;
    inherits the exact mixability-vs-exp-concavity failure from Corollary 3.4. -/
def CoroUpperBoundMultiMixable : Prop := CoroUpperBoundMixable

/-- Formal refutation of `CoroUpperBoundMultiMixable` (Lead 2). -/
def CoroUpperBoundMultiMixableRefutation : Prop := ¬ CoroUpperBoundMultiMixable

/-- Theorem 4.4 (`thm:lower bound-multi-calibeating`):
    If every randomized single-forecaster calibeating algorithm incurs worst-case expected
    excess loss at least `φ(T, m)` on instances with `|Q| ≤ m`, and every randomized
    `N`-experts algorithm incurs worst-case expected regret at least `λ(T, m)` on instances
    with `|P^(n)| ≤ m`, then every randomized `N`-forecaster multi-calibeating algorithm
    incurs worst-case expected excess loss at least `max(φ(T, m), λ(T, m))`. -/
def ThmLowerBoundMultiCalibeating : Prop :=
  ∀ {K N T m : ℕ} (_hN : 0 < N)
    (loss : Simplex K → Fin K → ℝ) (_hProper : IsProperLoss loss)
    (φ lam : ℝ)
    (_hCalib : ∀ A : RandCalibeatingAlg K T,
      ∃ (q : Fin T → Simplex K) (y : Fin T → Fin K),
        (distinctForecasts q).card ≤ m ∧
        φ ≤ finExpect A (fun D => cumLoss loss (runDetCalibeating D q y) y) -
              refinementScore loss q y)
    (_hExp : ∀ E : RandMultiAlg K N T,
      ∃ (pExp : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N),
        (∀ j : Fin N, (distinctForecasts (fun t => pExp t j)).card ≤ m) ∧
        lam ≤ expectedExpertRegret loss E pExp y n)
    (M : RandMultiAlg K N T),
    ∃ (q : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N),
      (∀ j : Fin N, (distinctForecasts (fun t => q t j)).card ≤ m) ∧
      max φ lam ≤ expectedMultiCalibeatingExcess loss M q y n

/-- Corollary 4.5 (`coro:lower-bound-multi-bounded`) — literal unguarded statement:
    Claims that there exists a bounded proper loss and constant `c > 0` such that for ALL
    `m ≥ 1, N ≥ 2, T ≥ 1`, every multi-calibeating algorithm incurs worst-case excess loss
    at least `c · (√(T log N) + √(m K T))` over instances with `|Q^(n)| ≤ m`.
    FALSE when `m = 1` (since all `N` constant forecasters share the same refinement score). -/
def CoroLowerBoundMultiBounded : Prop :=
  ∃ (K : ℕ) (_hK : 2 ≤ K) (loss : Simplex K → Fin K → ℝ) (B c : ℝ),
    IsProperLoss loss ∧ IsBoundedLoss loss B ∧ 0 < c ∧
    ∀ (T N m : ℕ), 1 ≤ T → 2 ≤ N → 1 ≤ m →
      ∀ M : RandMultiAlg K N T,
        ∃ (q : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N),
          (∀ j : Fin N, (distinctForecasts (fun t => q t j)).card ≤ m) ∧
          c * (Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) +
                Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ))) ≤
            expectedMultiCalibeatingExcess loss M q y n

/-- Formal refutation of `CoroLowerBoundMultiBounded` at `|Q| = 1` (Lead 3). -/
def CoroLowerBoundMultiBoundedRefutation : Prop := ¬ CoroLowerBoundMultiBounded

/-- Corollary 4.6 (`coro:lower-bound-multi-brier-log`) — literal unguarded statement:
    Claims that for Brier loss there exists `c > 0` such that for ALL `m ≥ 1, N ≥ 2, T ≥ 2m`,
    every multi-calibeating algorithm incurs worst-case excess loss at least
    `c · (log N + m log(T / m))` over instances with `|Q^(n)| ≤ m`.
    FALSE when `m = 1` (since all `N` constant forecasters share the same refinement score). -/
def CoroLowerBoundMultiBrierLog : Prop :=
  ∀ (K : ℕ), 2 ≤ K →
    ∃ c : ℝ, 0 < c ∧
      ∀ (T N m : ℕ), 2 * m ≤ T → 2 ≤ N → 1 ≤ m →
        ∀ M : RandMultiAlg K N T,
          ∃ (q : Fin T → Fin N → Simplex K) (y : Fin T → Fin K) (n : Fin N),
            (∀ j : Fin N, (distinctForecasts (fun t => q t j)).card ≤ m) ∧
            c * (Real.log (N : ℝ) + (m : ℝ) * Real.log ((T : ℝ) / (m : ℝ))) ≤
              expectedMultiCalibeatingExcess brierLoss M q y n

/-- Formal refutation of `CoroLowerBoundMultiBrierLog` at `|Q| = 1` (Lead 3). -/
def CoroLowerBoundMultiBrierLogRefutation : Prop := ¬ CoroLowerBoundMultiBrierLog

end Statements
