import Statements.MultiCalibeating
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Refutation of Corollaries 3.4 & 4.3: Mixability vs. Exp-Concavity (Lead 2)

Explicit binary proper scoring loss on `p ∈ Δ_2` (parameterized by `x = p_1 ∈ [0, 1]`):
  `ℓ(p, 1) = 2/3 - x + x³/3`
  `ℓ(p, 0) = x²/2 + x³/3`

We prove:
1. `counterLoss` is strictly proper (`D(p, q) = (p - q)² (2p + q + 3) / 6 ≥ 0`),
2. `counterLoss` is convex in `p` for both outcomes,
3. `counterLoss` is bounded in `[0, 5/6]`,
4. `counterLoss` is `2`-mixable (via the tangent-line concavity of `y(x) = exp(-2 ℓ(p(x), 1))`
   and the Intermediate Value Theorem),
5. `counterLoss` is NOT `η'`-exp-concave for ANY `η' > 0` (at `y = 1`, `ℓ'(0, 1) = -1` and
   `ℓ''(0, 1) = 0`, so EWOO's posterior mean `𝔼_π[p]` strictly violates the mixability inequality).

Hence `¬ Statements.CoroUpperBoundMixable` and `¬ Statements.CoroUpperBoundMultiMixable`.
-/

namespace Proofs.RefuteMixable

open Statements

private noncomputable def f0 (x : ℝ) : ℝ := x ^ 2 / 2 + x ^ 3 / 3
private noncomputable def f1 (x : ℝ) : ℝ := 2 / 3 - x + x ^ 3 / 3

private noncomputable def counterLoss : Simplex 2 → Fin 2 → ℝ :=
  fun p y => if y = (0 : Fin 2) then f0 (p.prob 1) else f1 (p.prob 1)

private lemma prob1_bounds (p : Simplex 2) : 0 ≤ p.prob 1 ∧ p.prob 1 ≤ 1 := by
  refine ⟨p.nonneg 1, ?_⟩
  have hsum := p.sum_eq_one
  rw [Fin.sum_univ_two] at hsum
  linarith [p.nonneg 0]

private lemma counterLoss_proper : IsProperLoss counterLoss := by
  intro q p
  unfold expectedLoss counterLoss f0 f1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hq0 : q.prob 0 = 1 - q.prob 1 := by
    have hsum := q.sum_eq_one
    rw [Fin.sum_univ_two] at hsum
    linarith
  simp only [ite_true, show (1 : Fin 2) ≠ (0 : Fin 2) by decide, ite_false, hq0]
  have hp := prob1_bounds p
  have hq := prob1_bounds q
  have hdiff :
      ((1 - q.prob 1) * (p.prob 1 ^ 2 / 2 + p.prob 1 ^ 3 / 3) +
        q.prob 1 * (2 / 3 - p.prob 1 + p.prob 1 ^ 3 / 3)) -
      ((1 - q.prob 1) * (q.prob 1 ^ 2 / 2 + q.prob 1 ^ 3 / 3) +
        q.prob 1 * (2 / 3 - q.prob 1 + q.prob 1 ^ 3 / 3)) =
      (p.prob 1 - q.prob 1) ^ 2 * (2 * p.prob 1 + q.prob 1 + 3) / 6 := by ring
  have hnn : 0 ≤ (p.prob 1 - q.prob 1) ^ 2 * (2 * p.prob 1 + q.prob 1 + 3) / 6 := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  linarith

private lemma counterLoss_convex : IsConvexLoss counterLoss := by
  intro p q θ h0 h1 y
  have hp := prob1_bounds p
  have hq := prob1_bounds q
  set a := p.prob 1
  set b := q.prob 1
  have hcube : (θ * a + (1 - θ) * b) ^ 3 ≤ θ * a ^ 3 + (1 - θ) * b ^ 3 := by
    have hid : (θ * a ^ 3 + (1 - θ) * b ^ 3) - (θ * a + (1 - θ) * b) ^ 3 =
        θ * (1 - θ) * (a - b) ^ 2 * ((1 + θ) * a + (2 - θ) * b) := by ring
    have hnn : 0 ≤ θ * (1 - θ) * (a - b) ^ 2 * ((1 + θ) * a + (2 - θ) * b) := by
      have h1m : 0 ≤ 1 - θ := by linarith
      have hlin : 0 ≤ (1 + θ) * a + (2 - θ) * b := by nlinarith
      exact mul_nonneg (mul_nonneg (mul_nonneg h0 h1m) (sq_nonneg _)) hlin
    linarith
  have hsq : (θ * a + (1 - θ) * b) ^ 2 ≤ θ * a ^ 2 + (1 - θ) * b ^ 2 := by
    have hid : (θ * a ^ 2 + (1 - θ) * b ^ 2) - (θ * a + (1 - θ) * b) ^ 2 =
        θ * (1 - θ) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ θ * (1 - θ) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
    linarith
  fin_cases y <;> dsimp [counterLoss, f0, f1] <;> linarith

private lemma counterLoss_bounded : IsBoundedLoss counterLoss ((5 : ℝ) / 6) := by
  refine ⟨by norm_num, fun p y => ?_⟩
  have hp := prob1_bounds p
  fin_cases y
  · dsimp [counterLoss, f0]
    constructor <;> nlinarith [sq_nonneg (p.prob 1)]
  · dsimp [counterLoss, f1]
    constructor
    · have hid : (2 : ℝ) / 3 - p.prob 1 + p.prob 1 ^ 3 / 3 =
          (1 - p.prob 1) ^ 2 * (p.prob 1 + 2) / 3 := by ring
      rw [hid]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    · nlinarith [sq_nonneg (p.prob 1)]

-- ============================================================================
-- Proof that `counterLoss` is 2-mixable
-- ============================================================================

private noncomputable def xCurve (p : ℝ) : ℝ := Real.exp (-2 * f0 p)
private noncomputable def yCurve (p : ℝ) : ℝ := Real.exp (-2 * f1 p)
private noncomputable def slopeH (p : ℝ) : ℝ :=
  ((1 - p) / p) * Real.exp (2 * (f0 p - f1 p))

private lemma hasDerivAt_f0 (p : ℝ) : HasDerivAt f0 (p * (1 + p)) p := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) p p := by
    have h := (hasDerivAt_pow 2 p).div_const 2
    have hval : ((2 : ℕ) : ℝ) * p ^ (2 - 1) / 2 = p := by norm_num
    rw [hval] at h
    exact h
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (p ^ 2) p := by
    have h := (hasDerivAt_pow 3 p).div_const 3
    have hval : ((3 : ℕ) : ℝ) * p ^ (3 - 1) / 3 = p ^ 2 := by norm_num
    rw [hval] at h
    exact h
  have h3 := h1.add h2
  have hval : p + p ^ 2 = p * (1 + p) := by ring
  rw [hval] at h3
  exact h3

private lemma hasDerivAt_f1 (p : ℝ) : HasDerivAt f1 (-(1 - p) * (1 + p)) p := by
  have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) / 3 - x) (-1) p := by
    have h := (hasDerivAt_const p ((2 : ℝ) / 3)).sub (hasDerivAt_id p)
    have hval : (0 : ℝ) - 1 = -1 := by norm_num
    rw [hval] at h
    exact h
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (p ^ 2) p := by
    have h := (hasDerivAt_pow 3 p).div_const 3
    have hval : ((3 : ℕ) : ℝ) * p ^ (3 - 1) / 3 = p ^ 2 := by norm_num
    rw [hval] at h
    exact h
  have h3 := h1.add h2
  have hval : -1 + p ^ 2 = -(1 - p) * (1 + p) := by ring
  rw [hval] at h3
  exact h3

private lemma hasDerivAt_xCurve (p : ℝ) :
    HasDerivAt xCurve (-2 * p * (1 + p) * xCurve p) p := by
  have h := ((hasDerivAt_f0 p).const_mul (-2)).exp
  have hval : Real.exp (-2 * f0 p) * (-2 * (p * (1 + p))) = -2 * p * (1 + p) * xCurve p := by
    unfold xCurve; ring
  rw [hval] at h
  exact h

private lemma hasDerivAt_yCurve (p : ℝ) :
    HasDerivAt yCurve (2 * (1 - p) * (1 + p) * yCurve p) p := by
  have h := ((hasDerivAt_f1 p).const_mul (-2)).exp
  have hval : Real.exp (-2 * f1 p) * (-2 * (-(1 - p) * (1 + p))) = 2 * (1 - p) * (1 + p) * yCurve p := by
    unfold yCurve; ring
  rw [hval] at h
  exact h

private lemma hasDerivAt_slopeH {p : ℝ} (hp0 : p ≠ 0) :
    HasDerivAt slopeH
      ((-1 / p ^ 2) * Real.exp (2 * (f0 p - f1 p)) +
        ((1 - p) / p) * (2 * (1 + p) * Real.exp (2 * (f0 p - f1 p)))) p := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) / x) (-1 / p ^ 2) p := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      have := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
      rwa [show (0 : ℝ) - 1 = -1 by norm_num] at this
    have hdiv := HasDerivAt.div hsub (hasDerivAt_id p) hp0
    dsimp only [id] at hdiv
    have hval : (-1 * p - (1 - p) * 1) / p ^ 2 = -1 / p ^ 2 := by ring
    rwa [hval] at hdiv
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (2 * (f0 x - f1 x)))
      (2 * (1 + p) * Real.exp (2 * (f0 p - f1 p))) p := by
    have hd := ((hasDerivAt_f0 p).sub (hasDerivAt_f1 p)).const_mul 2
    have hval1 : 2 * (p * (1 + p) - -(1 - p) * (1 + p)) = 2 * (1 + p) := by ring
    rw [hval1] at hd
    have he := hd.exp
    rwa [mul_comm] at he
  exact h1.mul h2

private lemma slopeH_antitoneOn : AntitoneOn slopeH (Set.Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · unfold slopeH f0 f1
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.div (continuousOn_const.sub continuousOn_id) continuousOn_id
        (fun x hx => ne_of_gt hx.1)
    · exact Continuous.continuousOn (by fun_prop)
  · intro p hp
    rw [interior_Ioo] at hp
    exact (hasDerivAt_slopeH (ne_of_gt hp.1)).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    have hp0 : 0 < p := hp.1
    have hp1 : p < 1 := hp.2
    rw [(hasDerivAt_slopeH hp0.ne').deriv]
    have hexp_pos : 0 < Real.exp (2 * (f0 p - f1 p)) := Real.exp_pos _
    have hfac : (-1 / p ^ 2) * Real.exp (2 * (f0 p - f1 p)) +
        ((1 - p) / p) * (2 * (1 + p) * Real.exp (2 * (f0 p - f1 p))) =
        ((-1 + 2 * p * (1 - p) * (1 + p)) / p ^ 2) * Real.exp (2 * (f0 p - f1 p)) := by
      field_simp [hp0.ne']
    rw [hfac]
    apply mul_nonpos_of_nonpos_of_nonneg _ hexp_pos.le
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg p)
    have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    nlinarith

/-- Tangent-line upper bound for the 2-mixability curve: for `p₀ ∈ (0, 1)` and all `p ∈ [0, 1]`,
    `yCurve p ≤ yCurve p₀ - slopeH p₀ * (xCurve p - xCurve p₀)`. -/
private lemma tangent_ineq {p₀ p : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    yCurve p ≤ yCurve p₀ - slopeH p₀ * (xCurve p - xCurve p₀) := by
  let g : ℝ → ℝ := fun t => yCurve t - yCurve p₀ + slopeH p₀ * (xCurve t - xCurve p₀)
  have hg_cont : Continuous g := by
    unfold g yCurve xCurve f0 f1; fun_prop
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (2 * (1 - t) * (1 + t) * yCurve t + slopeH p₀ * (-2 * t * (1 + t) * xCurve t)) t := by
    intro t
    have h1 := (hasDerivAt_yCurve t).sub_const (yCurve p₀)
    have h2 := ((hasDerivAt_xCurve t).sub_const (xCurve p₀)).const_mul (slopeH p₀)
    exact h1.add h2
  have hg_sign : ∀ t : ℝ, 0 < t → t < 1 →
      deriv g t = 2 * t * (1 + t) * xCurve t * (slopeH t - slopeH p₀) := by
    intro t ht0 _ht1
    rw [(hg_deriv t).deriv]
    unfold slopeH xCurve yCurve
    have hexp : Real.exp (2 * (f0 t - f1 t)) * Real.exp (-2 * f0 t) = Real.exp (-2 * f1 t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 2 * t * (1 + t) * Real.exp (-2 * f0 t) *
        (((1 - t) / t) * Real.exp (2 * (f0 t - f1 t))) =
        2 * (1 - t) * (1 + t) * Real.exp (-2 * f1 t) := by
      have hmul : 2 * t * (1 + t) * Real.exp (-2 * f0 t) *
          (((1 - t) / t) * Real.exp (2 * (f0 t - f1 t))) =
          2 * (1 - t) * (1 + t) * (Real.exp (2 * (f0 t - f1 t)) * Real.exp (-2 * f0 t)) := by
        field_simp [ht0.ne']
      rw [hmul, hexp]
    linarith [show 2 * t * (1 + t) * Real.exp (-2 * f0 t) *
        (((1 - t) / t) * Real.exp (2 * (f0 t - f1 t)) - slopeH p₀) =
        2 * t * (1 + t) * Real.exp (-2 * f0 t) * (((1 - t) / t) * Real.exp (2 * (f0 t - f1 t))) -
        2 * t * (1 + t) * Real.exp (-2 * f0 t) * slopeH p₀ by ring]
  have hgp0 : g p₀ = 0 := by dsimp [g]; ring
  have hg_le : g p ≤ 0 := by
    rcases le_or_gt p p₀ with hle | hgt
    · -- `g` is monotone on `[0, p₀]` since `deriv g ≥ 0` on `(0, p₀)`
      have hmono : MonotoneOn g (Set.Icc 0 p₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 p₀) hg_cont.continuousOn
        · intro t _; exact (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [hg_sign t ht.1 (lt_trans ht.2 hp₀1)]
          have hslope : slopeH p₀ ≤ slopeH t :=
            slopeH_antitoneOn ⟨ht.1, lt_trans ht.2 hp₀1⟩ ⟨hp₀0, hp₀1⟩ (le_of_lt ht.2)
          have hxpos : 0 < xCurve t := Real.exp_pos _
          have ht0 : 0 ≤ t := ht.1.le
          have hfac : 0 ≤ 2 * t * (1 + t) * xCurve t :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (by linarith)) hxpos.le
          exact mul_nonneg hfac (sub_nonneg.mpr hslope)
      have := hmono ⟨hp0, hle⟩ ⟨hp₀0.le, le_refl p₀⟩ hle
      linarith
    · -- `g` is antitone on `[p₀, 1]` since `deriv g ≤ 0` on `(p₀, 1)`
      have hanti : AntitoneOn g (Set.Icc p₀ 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc p₀ 1) hg_cont.continuousOn
        · intro t _; exact (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [hg_sign t (lt_trans hp₀0 ht.1) ht.2]
          have hslope : slopeH t ≤ slopeH p₀ :=
            slopeH_antitoneOn ⟨hp₀0, hp₀1⟩ ⟨lt_trans hp₀0 ht.1, ht.2⟩ (le_of_lt ht.1)
          have hxpos : 0 < xCurve t := Real.exp_pos _
          have ht0 : 0 ≤ t := (lt_trans hp₀0 ht.1).le
          have hfac : 0 ≤ 2 * t * (1 + t) * xCurve t :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (by linarith)) hxpos.le
          exact mul_nonpos_of_nonneg_of_nonpos hfac (sub_nonpos.mpr hslope)
      have := hanti ⟨le_refl p₀, hp₀1.le⟩ ⟨le_of_lt hgt, hp1⟩ (le_of_lt hgt)
      linarith
  dsimp [g] at hg_le
  linarith

private lemma xCurve_antitoneOn : AntitoneOn xCurve (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · unfold xCurve f0; exact Continuous.continuousOn (by fun_prop)
  · intro t _; exact (hasDerivAt_xCurve t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_xCurve t).deriv]
    have hxpos : 0 < xCurve t := Real.exp_pos _
    have ht0 : 0 ≤ t := ht.1.le
    have hpos : 0 ≤ 2 * t * (1 + t) * xCurve t :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (by linarith)) hxpos.le
    linarith

private lemma xCurve_strictAntiOn : StrictAntiOn xCurve (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold xCurve f0
  apply Real.exp_lt_exp.mpr
  have h1 : a ^ 2 / 2 < b ^ 2 / 2 := by nlinarith [ha.1, hb.1]
  have h2 : a ^ 3 / 3 < b ^ 3 / 3 := by
    have : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := by ring
    have hpos : 0 < b ^ 2 + a * b + a ^ 2 := by nlinarith [ha.1, hb.1]
    nlinarith
  linarith

private lemma counterLoss_mixable : IsEtaMixable counterLoss 2 := by
  refine ⟨by norm_num, fun π => ?_⟩
  set xBar : ℝ := finExpect π (fun p => xCurve (p.prob 1))
  set yBar : ℝ := finExpect π (fun p => yCurve (p.prob 1))
  -- `xBar ∈ [xCurve 1, xCurve 0]`
  have hxBar_ge : xCurve 1 ≤ xBar := by
    have h1 : finExpect π (fun _ => xCurve 1) ≤ xBar := by
      unfold finExpect xBar
      apply Finset.sum_le_sum
      intro i _
      have hb := prob1_bounds (π.point i)
      exact mul_le_mul_of_nonneg_left
        (xCurve_antitoneOn ⟨hb.1, hb.2⟩ ⟨zero_le_one, le_refl 1⟩ hb.2) (π.nonneg i)
    unfold finExpect at h1
    rw [← Finset.sum_mul, π.sum_eq_one, one_mul] at h1
    exact h1
  have hxBar_le : xBar ≤ xCurve 0 := by
    have h1 : xBar ≤ finExpect π (fun _ => xCurve 0) := by
      unfold finExpect xBar
      apply Finset.sum_le_sum
      intro i _
      have hb := prob1_bounds (π.point i)
      exact mul_le_mul_of_nonneg_left
        (xCurve_antitoneOn ⟨le_refl 0, zero_le_one⟩ ⟨hb.1, hb.2⟩ hb.1) (π.nonneg i)
    unfold finExpect at h1
    rw [← Finset.sum_mul, π.sum_eq_one, one_mul] at h1
    exact h1
  -- By IVT on `xCurve` (continuous on `[0, 1]`), ∃ p₀ ∈ [0, 1] with `xCurve p₀ = xBar`
  have hcont : ContinuousOn xCurve (Set.Icc 0 1) := by
    unfold xCurve f0; exact Continuous.continuousOn (by fun_prop)
  have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont ⟨hxBar_ge, hxBar_le⟩
  rcases hivt with ⟨p₀, ⟨hp₀0, hp₀1⟩, hx_eq⟩
  -- Build the witness `p_π = (1 - p₀, p₀) ∈ Simplex 2`
  let p_π : Simplex 2 := {
    prob := fun k => if k = (0 : Fin 2) then 1 - p₀ else p₀
    nonneg := fun k => by fin_cases k <;> simp <;> linarith
    sum_eq_one := by simp [Fin.sum_univ_two]
  }
  refine ⟨p_π, fun y => ?_⟩
  fin_cases y
  · -- Outcome y = 0: equality `xBar = xCurve p₀`
    change finExpect π (fun p => Real.exp (-2 * counterLoss p 0)) ≤ Real.exp (-2 * counterLoss p_π 0)
    have hgoal : finExpect π (fun p => Real.exp (-2 * counterLoss p 0)) = xBar := rfl
    have hrhs : Real.exp (-2 * counterLoss p_π 0) = xCurve p₀ := by
      simp [counterLoss, xCurve, p_π]
    rw [hgoal, hrhs, hx_eq]
  · -- Outcome y = 1: `yBar ≤ yCurve p₀`
    change finExpect π (fun p => Real.exp (-2 * counterLoss p 1)) ≤ Real.exp (-2 * counterLoss p_π 1)
    have hgoal : finExpect π (fun p => Real.exp (-2 * counterLoss p 1)) = yBar := by
      unfold finExpect yBar yCurve counterLoss
      apply Finset.sum_congr rfl; intro i _; simp
    have hrhs : Real.exp (-2 * counterLoss p_π 1) = yCurve p₀ := by
      simp [counterLoss, yCurve, p_π]
    rw [hgoal, hrhs]
    by_cases h0 : p₀ = 0
    · -- `xBar = xCurve 0`, so every point with positive weight has `p.prob 1 = 0`
      subst h0
      have hterm : ∀ i : Fin π.size,
          π.weight i * yCurve ((π.point i).prob 1) = π.weight i * yCurve 0 := by
        intro i
        by_cases hw : π.weight i = 0
        · simp [hw]
        · have hw_pos : 0 < π.weight i := lt_of_le_of_ne (π.nonneg i) (Ne.symm hw)
          have hp_eq : (π.point i).prob 1 = 0 := by
            by_contra hne
            have hb := prob1_bounds (π.point i)
            have hpos : 0 < (π.point i).prob 1 := lt_of_le_of_ne hb.1 (Ne.symm hne)
            have hlt := xCurve_strictAntiOn ⟨le_refl 0, zero_le_one⟩ ⟨hb.1, hb.2⟩ hpos
            have hsum_lt : xBar < finExpect π (fun _ => xCurve 0) := by
              unfold xBar finExpect
              apply Finset.sum_lt_sum
              · intro j _
                have hbj := prob1_bounds (π.point j)
                exact mul_le_mul_of_nonneg_left
                  (xCurve_antitoneOn ⟨le_refl 0, zero_le_one⟩ ⟨hbj.1, hbj.2⟩ hbj.1) (π.nonneg j)
              · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hw_pos⟩
            unfold finExpect at hsum_lt
            rw [← Finset.sum_mul, π.sum_eq_one, one_mul] at hsum_lt
            linarith
          rw [hp_eq]
      unfold yBar finExpect
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, π.sum_eq_one, one_mul]
    · by_cases h1 : p₀ = 1
      · -- `xBar = xCurve 1`, so every point with positive weight has `p.prob 1 = 1`
        subst h1
        have hterm : ∀ i : Fin π.size,
            π.weight i * yCurve ((π.point i).prob 1) = π.weight i * yCurve 1 := by
          intro i
          by_cases hw : π.weight i = 0
          · simp [hw]
          · have hw_pos : 0 < π.weight i := lt_of_le_of_ne (π.nonneg i) (Ne.symm hw)
            have hp_eq : (π.point i).prob 1 = 1 := by
              by_contra hne
              have hb := prob1_bounds (π.point i)
              have hlt1 : (π.point i).prob 1 < 1 := lt_of_le_of_ne hb.2 hne
              have hlt := xCurve_strictAntiOn ⟨hb.1, hb.2⟩ ⟨zero_le_one, le_refl 1⟩ hlt1
              have hsum_gt : finExpect π (fun _ => xCurve 1) < xBar := by
                unfold xBar finExpect
                apply Finset.sum_lt_sum
                · intro j _
                  have hbj := prob1_bounds (π.point j)
                  exact mul_le_mul_of_nonneg_left
                    (xCurve_antitoneOn ⟨hbj.1, hbj.2⟩ ⟨zero_le_one, le_refl 1⟩ hbj.2) (π.nonneg j)
                · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hw_pos⟩
              unfold finExpect at hsum_gt
              rw [← Finset.sum_mul, π.sum_eq_one, one_mul] at hsum_gt
              linarith
            rw [hp_eq]
        unfold yBar finExpect
        rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, π.sum_eq_one, one_mul]
      · -- Interior case `0 < p₀ < 1`: sum the tangent-line inequality!
        have hp₀_lt0 : 0 < p₀ := lt_of_le_of_ne hp₀0 (Ne.symm h0)
        have hp₀_lt1 : p₀ < 1 := lt_of_le_of_ne hp₀1 h1
        have hsum : yBar ≤
            finExpect π (fun p => yCurve p₀ - slopeH p₀ * (xCurve (p.prob 1) - xCurve p₀)) := by
          unfold yBar finExpect
          apply Finset.sum_le_sum
          intro i _
          have hb := prob1_bounds (π.point i)
          exact mul_le_mul_of_nonneg_left
            (tangent_ineq hp₀_lt0 hp₀_lt1 hb.1 hb.2) (π.nonneg i)
        have hsimp :
            finExpect π (fun p => yCurve p₀ - slopeH p₀ * (xCurve (p.prob 1) - xCurve p₀)) =
              yCurve p₀ - slopeH p₀ * (xBar - xCurve p₀) := by
          unfold finExpect xBar
          have h1 : ∀ i : Fin π.size,
              π.weight i * (yCurve p₀ - slopeH p₀ * (xCurve ((π.point i).prob 1) - xCurve p₀)) =
              π.weight i * (yCurve p₀ + slopeH p₀ * xCurve p₀) -
                slopeH p₀ * (π.weight i * xCurve ((π.point i).prob 1)) := fun i => by ring
          rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib,
              ← Finset.sum_mul, π.sum_eq_one, one_mul, ← Finset.mul_sum]
          change yCurve p₀ + slopeH p₀ * xCurve p₀ - slopeH p₀ * xBar =
            yCurve p₀ - slopeH p₀ * (xBar - xCurve p₀)
          ring
        rw [hsimp, hx_eq, sub_self, mul_zero, sub_zero] at hsum
        exact hsum

-- ============================================================================
-- Proof that `counterLoss` is NOT η'-exp-concave for ANY η' > 0
-- ============================================================================

private lemma exp_add_exp_neg_ge_half (z : ℝ) : 2 + z ^ 2 / 2 ≤ Real.exp z + Real.exp (-z) := by
  by_cases hz : 0 ≤ z
  · have h1 := Real.sum_le_exp_of_nonneg hz 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 := Real.add_one_le_exp (-z)
    linarith
  · have hnz : 0 ≤ -z := by linarith
    have h1 := Real.sum_le_exp_of_nonneg hnz 3
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 := Real.add_one_le_exp z
    linarith

private lemma counterLoss_not_expConcave (η : ℝ) : ¬ IsEtaExpConcave counterLoss η := by
  intro ⟨hη, hexp⟩
  -- Pick `t = min (1/2) (min (η / 32) (1 / η))` > 0
  let t : ℝ := min ((1 : ℝ) / 2) (min (η / 32) (1 / η))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by linarith) (div_pos one_pos hη))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_eta : t ≤ η / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_inv : t ≤ 1 / η := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht_le1 : t ≤ 1 := by linarith
  -- Uniform 2-point distribution on `p_a = (1, 0)` and `p_b = (1 - t, t)`
  let p_a : Simplex 2 := {
    prob := fun k => if k = (0 : Fin 2) then 1 else 0
    nonneg := fun k => by fin_cases k <;> simp
    sum_eq_one := by simp [Fin.sum_univ_two]
  }
  let p_b : Simplex 2 := {
    prob := fun k => if k = (0 : Fin 2) then 1 - t else t
    nonneg := fun k => by fin_cases k <;> simp <;> linarith
    sum_eq_one := by simp [Fin.sum_univ_two]
  }
  let π : FinDist (Simplex 2) := {
    size := 2
    weight := fun _ => (1 : ℝ) / 2
    point := fun i => if i = (0 : Fin 2) then p_a else p_b
    nonneg := fun _ => by norm_num
    sum_eq_one := by norm_num
  }
  have hineq := hexp π (1 : Fin 2)
  have hmean1 : (simplexMean π).prob 1 = t / 2 := by
    unfold simplexMean finExpect π
    simp [Fin.sum_univ_two, p_a, p_b]
    ring
  have hLHS : finExpect π (fun p => Real.exp (-η * counterLoss p 1)) =
      ((1 : ℝ) / 2) * (Real.exp (-η * f1 0) + Real.exp (-η * f1 t)) := by
    unfold finExpect π counterLoss
    simp [Fin.sum_univ_two, p_a, p_b]
    ring
  have hRHS : Real.exp (-η * counterLoss (simplexMean π) 1) = Real.exp (-η * f1 (t / 2)) := by
    unfold counterLoss
    simp [hmean1]
  rw [hLHS, hRHS] at hineq
  -- Factor out `exp (-η * f1 (t / 2)) > 0`:
  -- `((1/2) (exp a + exp b)) = exp((a+b)/2) * ((exp z + exp(-z)) / 2)` where:
  -- `a = -η (f1 0 - f1 (t/2))`, `b = -η (f1 t - f1 (t/2))`,
  -- `(a + b)/2 = -η t³ / 8`, `z = (b - a)/2 = (η t / 2) * (1 - t² / 3)`.
  set a : ℝ := -η * (f1 0 - f1 (t / 2))
  set b : ℝ := -η * (f1 t - f1 (t / 2))
  set m : ℝ := (a + b) / 2
  set z : ℝ := (b - a) / 2
  have hm_val : m = -η * t ^ 3 / 8 := by dsimp [m, a, b, f1]; ring
  have hz_val : z = (η * t / 2) * (1 - t ^ 2 / 3) := by dsimp [z, a, b, f1]; ring
  have hfactor :
      ((1 : ℝ) / 2) * (Real.exp (-η * f1 0) + Real.exp (-η * f1 t)) =
      Real.exp (-η * f1 (t / 2)) * (Real.exp m * ((Real.exp z + Real.exp (-z)) / 2)) := by
    have ha : -η * f1 0 = -η * f1 (t / 2) + (m - z) := by dsimp [m, z, a, b]; ring
    have hb : -η * f1 t = -η * f1 (t / 2) + (m + z) := by dsimp [m, z, a, b]; ring
    rw [ha, hb, Real.exp_add, Real.exp_add, Real.exp_add, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hfactor] at hineq
  have hexp_pos : 0 < Real.exp (-η * f1 (t / 2)) := Real.exp_pos _
  have hle1 : Real.exp m * ((Real.exp z + Real.exp (-z)) / 2) ≤ 1 := by
    have hmul := (mul_le_iff_le_one_right hexp_pos).mp hineq
    exact hmul
  -- Lower bound `exp m ≥ 1 + m = 1 - η t³ / 8` and `(exp z + exp(-z))/2 ≥ 1 + z²/4`
  have h1 : 1 + m ≤ Real.exp m := by linarith [Real.add_one_le_exp m]
  have h2 : 1 + z ^ 2 / 4 ≤ (Real.exp z + Real.exp (-z)) / 2 := by
    linarith [exp_add_exp_neg_ge_half z]
  have hηt_le1 : η * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht_le_inv hη.le
    rwa [mul_one_div_cancel hη.ne'] at this
  have h1m_pos : 0 < 1 + m := by
    rw [hm_val]
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have hηt3 : η * t ^ 3 ≤ 1 / 4 := by
      have : η * t ^ 3 = (η * t) * t ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg t]
    linarith
  have hprod_gt : 1 < (1 + m) * (1 + z ^ 2 / 4) := by
    have hz_ge : η * t / 4 ≤ z := by
      rw [hz_val]
      have h1t : (1 : ℝ) / 2 ≤ 1 - t ^ 2 / 3 := by nlinarith
      have hηt_pos : 0 < η * t := mul_pos hη ht_pos
      nlinarith
    have hz_sq : (η * t) ^ 2 / 16 ≤ z ^ 2 := by
      have hnn : 0 ≤ η * t / 4 := by positivity
      have := mul_le_mul hz_ge hz_ge hnn (le_trans hnn hz_ge)
      linarith [show (η * t / 4) * (η * t / 4) = (η * t) ^ 2 / 16 by ring,
                show z * z = z ^ 2 by ring]
    have h2_ge : 1 + (η * t) ^ 2 / 64 ≤ 1 + z ^ 2 / 4 := by linarith
    have hprod1 : (1 + m) * (1 + (η * t) ^ 2 / 64) ≤ (1 + m) * (1 + z ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left h2_ge h1m_pos.le
    have hstrict : 1 < (1 + m) * (1 + (η * t) ^ 2 / 64) := by
      rw [hm_val]
      have hηt_pos : 0 < η * t := mul_pos hη ht_pos
      have hsq_pos : 0 < (η * t) ^ 2 := sq_pos_of_pos hηt_pos
      have hsq_le1 : (η * t) ^ 2 ≤ 1 := by
        have := mul_le_mul hηt_le1 hηt_le1 hηt_pos.le zero_le_one
        linarith [show (η * t) * (η * t) = (η * t) ^ 2 by ring]
      have hle_two : 1 + (η * t) ^ 2 / 64 ≤ 2 := by linarith
      have hterm : (η * t ^ 3 / 8) * (1 + (η * t) ^ 2 / 64) ≤ η * t ^ 3 / 4 := by
        have hnn : 0 ≤ η * t ^ 3 / 8 := by positivity
        have := mul_le_mul_of_nonneg_left hle_two hnn
        linarith
      have hcomp : η * t ^ 3 / 4 ≤ (η * t) ^ 2 / 128 := by
        have h1' : t * (η * t ^ 2) ≤ (η / 32) * (η * t ^ 2) :=
          mul_le_mul_of_nonneg_right ht_le_eta (by positivity)
        have heq1 : η * t ^ 3 = t * (η * t ^ 2) := by ring
        have heq2 : (η / 32) * (η * t ^ 2) = (η * t) ^ 2 / 32 := by ring
        linarith
      have hexp_prod : (1 + -η * t ^ 3 / 8) * (1 + (η * t) ^ 2 / 64) =
          1 + (η * t) ^ 2 / 64 - (η * t ^ 3 / 8) * (1 + (η * t) ^ 2 / 64) := by ring
      linarith
    linarith
  have hprod_le : (1 + m) * (1 + z ^ 2 / 4) ≤ Real.exp m * ((Real.exp z + Real.exp (-z)) / 2) :=
    mul_le_mul h1 h2 (by positivity) (Real.exp_pos m).le
  linarith

theorem refuteMixable : Statements.CoroUpperBoundMixableRefutation := by
  intro hClaim
  rcases hClaim 2 (le_refl 2) counterLoss ((5 : ℝ) / 6) 2
      counterLoss_proper counterLoss_convex counterLoss_bounded counterLoss_mixable with ⟨η', hExp⟩
  exact counterLoss_not_expConcave η' hExp

theorem refuteMultiMixable : Statements.CoroUpperBoundMultiMixableRefutation :=
  refuteMixable

end Proofs.RefuteMixable
