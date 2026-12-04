import Statements.Core

/-!
# Statements for Section 3: Calibeating = No-Regret Learning

Pure `Prop` definitions corresponding to:
- Theorem 3.1 (`thm:upper bound`)
- Corollary 3.2 (`coro:upper-bound-bounded-loss`)
- Corollary 3.4 (`coro:upper-bound-mixable`) and its formal refutation
- Theorem 3.5 (`thm:lower bound`)
- Corollary 3.6 (`coro:lower-bound-bounded-loss`)
- Corollary 3.7 (`coro:lower-bound-brier-log`)
-/

namespace Statements

/-- Theorem 3.1 (`thm:upper bound`):
    For any proper scoring loss `ℓ`, any concave function `α : [0, ∞) → ℝ`, and any anytime
    online learner `A` with regret at most `α(n)` on every horizon `n`, Algorithm 1
    (`algCalibeatingFromRegret A`) achieves calibeating error at most `|Q| · α(T / |Q|)`. -/
def ThmUpperBound : Prop :=
  ∀ {K T : ℕ} (_hT : 0 < T)
    (loss : Simplex K → Fin K → ℝ) (_hProper : IsProperLoss loss)
    (α : ℝ → ℝ) (_hConcave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) α)
    (A : OnlineAlg K) (_hReg : HasOnlineRegret loss A (fun n => α (n : ℝ)))
    (q : Fin T → Simplex K) (y : Fin T → Fin K),
    cumLoss loss (algCalibeatingFromRegret A q y) y - refinementScore loss q y ≤
      ((distinctForecasts q).card : ℝ) *
        α ((T : ℝ) / ((distinctForecasts q).card : ℝ))

/-- Corollary 3.2 (`coro:upper-bound-bounded-loss`):
    Instantiating Theorem 3.1 with an anytime learner achieving regret `C √(K · n)` for a
    bounded proper loss (Luo et al., 2024) yields calibeating rate `C √(|Q| · K · T)`. -/
def CoroUpperBoundBoundedLoss : Prop :=
  ∀ {K T : ℕ} (_hT : 0 < T)
    (loss : Simplex K → Fin K → ℝ) (_hProper : IsProperLoss loss)
    (B C : ℝ) (_hBdd : IsBoundedLoss loss B) (_hC : 0 ≤ C)
    (A : OnlineAlg K)
    (_hReg : HasOnlineRegret loss A (fun n => C * Real.sqrt ((K : ℝ) * (n : ℝ))))
    (q : Fin T → Simplex K) (y : Fin T → Fin K),
    cumLoss loss (algCalibeatingFromRegret A q y) y - refinementScore loss q y ≤
      C * Real.sqrt (((distinctForecasts q).card : ℝ) * (K : ℝ) * (T : ℝ))

/-- Corollary 3.4 (`coro:upper-bound-mixable`) — EWOO posterior-mean exp-concavity claim:
    The manuscript asserts that every `η`-mixable convex bounded proper loss is compatible
    with EWOO (Hazan et al., 2007), which outputs the posterior mean `𝔼_π[p]` and requires
    `η'`-exp-concavity for some `η' > 0`. This literal implication is FALSE. -/
def CoroUpperBoundMixable : Prop :=
  ∀ (K : ℕ) (_hK : 2 ≤ K) (loss : Simplex K → Fin K → ℝ) (B η : ℝ),
    IsProperLoss loss → IsConvexLoss loss → IsBoundedLoss loss B → IsEtaMixable loss η →
    ∃ η' : ℝ, IsEtaExpConcave loss η'

/-- Formal refutation of `CoroUpperBoundMixable` (Lead 2). -/
def CoroUpperBoundMixableRefutation : Prop := ¬ CoroUpperBoundMixable

/-- A hard outcome distribution `S_n` witnessing a Yao minimax regret lower bound `β(n)`
    against every deterministic online learner at horizon `n`. -/
def IsHardRegretDist {K : ℕ} (loss : Simplex K → Fin K → ℝ)
    (n : ℕ) (S : FinDist (Fin n → Fin K)) (b : ℝ) : Prop :=
  ∀ D : OnlineAlg K, b ≤ finExpect S (fun y => regret loss (runOnlineAlg D y) y)

/-- Theorem 3.5 (`thm:lower bound`):
    For any proper loss `ℓ`, forecast alphabet `Q` of size `m ≥ 1`, horizon `T ≥ m`, and
    monotone minimax regret lower bound `β` witnessed by hard Yao distributions `S_n`, every
    randomized calibeating algorithm incurs worst-case expected calibeating excess loss at
    least `m · β(⌊T / m⌋)`. -/
def ThmLowerBound : Prop :=
  ∀ {K T m : ℕ} (_hm : 0 < m) (_hmT : m ≤ T)
    (loss : Simplex K → Fin K → ℝ) (_hProper : IsProperLoss loss)
    (Q : Fin m → Simplex K) (_hQinj : Function.Injective Q)
    (β : ℕ → ℝ) (_hMono : Monotone β)
    (_hYao : ∀ n : ℕ, ∃ S : FinDist (Fin n → Fin K), IsHardRegretDist loss n S (β n))
    (A : RandCalibeatingAlg K T),
    ∃ (q : Fin T → Simplex K) (y : Fin T → Fin K),
      (∀ t : Fin T, ∃ j : Fin m, q t = Q j) ∧
      (m : ℝ) * β (T / m) ≤
        finExpect A (fun D => cumLoss loss (runDetCalibeating D q y) y) -
          refinementScore loss q y

/-- Corollary 3.6 (`coro:lower-bound-bounded-loss`):
    Combining Theorem 3.5 with a `c √(K · n)` minimax regret lower bound for a bounded
    proper loss (Luo et al., 2024) yields a calibeating lower bound `(c / √2) √(m · K · T)`
    for all `1 ≤ m ≤ T`. -/
def CoroLowerBoundBoundedLoss : Prop :=
  ∀ {K T m : ℕ} (_hm : 0 < m) (_hmT : m ≤ T)
    (loss : Simplex K → Fin K → ℝ) (_hProper : IsProperLoss loss)
    (Q : Fin m → Simplex K) (_hQinj : Function.Injective Q)
    (c : ℝ) (_hc : 0 ≤ c)
    (_hYao : ∀ n : ℕ, ∃ S : FinDist (Fin n → Fin K),
      IsHardRegretDist loss n S (c * Real.sqrt ((K : ℝ) * (n : ℝ))))
    (A : RandCalibeatingAlg K T),
    ∃ (q : Fin T → Simplex K) (y : Fin T → Fin K),
      (∀ t : Fin T, ∃ j : Fin m, q t = Q j) ∧
      (c / Real.sqrt 2) * Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) ≤
        finExpect A (fun D => cumLoss loss (runDetCalibeating D q y) y) -
          refinementScore loss q y

/-- Corollary 3.7 (`coro:lower-bound-brier-log`):
    Combining Theorem 3.5 with a `c · log(n + 1)` minimax regret lower bound for Brier or log
    loss (Cesa-Bianchi & Lugosi, 2006) yields a calibeating lower bound
    `c · m · log(T / (2m))` (and `≥ (c/2) · m · log(T / m)` for `T ≥ 4m`). -/
def CoroLowerBoundBrierLog : Prop :=
  ∀ {K T m : ℕ} (_hm : 0 < m) (_hmT : 4 * m ≤ T)
    (loss : Simplex K → Fin K → ℝ) (_hProper : IsProperLoss loss)
    (Q : Fin m → Simplex K) (_hQinj : Function.Injective Q)
    (c : ℝ) (_hc : 0 ≤ c)
    (_hYao : ∀ n : ℕ, ∃ S : FinDist (Fin n → Fin K),
      IsHardRegretDist loss n S (c * Real.log ((n : ℝ) + 1)))
    (A : RandCalibeatingAlg K T),
    ∃ (q : Fin T → Simplex K) (y : Fin T → Fin K),
      (∀ t : Fin T, ∃ j : Fin m, q t = Q j) ∧
      (c / 2) * (m : ℝ) * Real.log ((T : ℝ) / (m : ℝ)) ≤
        finExpect A (fun D => cumLoss loss (runDetCalibeating D q y) y) -
          refinementScore loss q y

end Statements
