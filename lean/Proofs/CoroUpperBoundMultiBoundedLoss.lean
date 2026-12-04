import Statements.MultiCalibeating

/-!
# Proof of Corollary 4.2 (`coro:upper-bound-multi-bounded-loss`)

Composes Theorem 4.1 (`Statements.ThmUpperBoundMultiCalibeating`) with Corollary 3.2
(`Statements.CoroUpperBoundBoundedLoss`).
-/

namespace Proofs.CoroUpperBoundMultiBoundedLoss

open Statements

theorem main
    (_hMulti : Statements.ThmUpperBoundMultiCalibeating)
    (hCoro : Statements.CoroUpperBoundBoundedLoss) :
    Statements.CoroUpperBoundMultiBoundedLoss := by
  intro K N T m hT loss hProper B C₁ C₂ hBdd hC₁ hC₂ A hReg E hExp q y hCard n
  let subAlg : DetCalibeatingAlg K T := fun t qh yh =>
    let _ := Classical.decEq (Simplex K)
    let past : Finset (Fin t.val) :=
      Finset.univ.filter (fun s =>
        qh ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ = qh ⟨t.val, Nat.lt_succ_self _⟩)
    let ordered := past.orderEmbOfFin rfl
    A past.card (fun i => yh (ordered i))
  have hrun_eq : ∀ (q0 : Fin T → Simplex K) (y0 : Fin T → Fin K),
      runDetCalibeating subAlg q0 y0 = algCalibeatingFromRegret A q0 y0 := by
    intro q0 y0
    funext t
    let _ := Classical.decEq (Simplex K)
    unfold runDetCalibeating subAlg algCalibeatingFromRegret
    dsimp only
    set p1 : Finset (Fin t.val) := Finset.univ.filter (fun s => q0 ⟨s.val, lt_trans s.isLt t.isLt⟩ = q0 t)
    set p2 : Finset (Fin T) := Finset.univ.filter (fun s => s.val < t.val ∧ q0 s = q0 t)
    have hcard : p1.card = p2.card := by
      refine Finset.card_bij (fun s _ => ⟨s.val, lt_trans s.isLt t.isLt⟩) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, s.isLt, hs.2⟩
      · intro a _ b _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro s hs
        rw [Finset.mem_filter] at hs
        exact ⟨⟨s.val, hs.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2⟩, rfl⟩
    have huniq : (fun i : Fin p1.card =>
        (⟨(p1.orderEmbOfFin rfl i).val, lt_trans (p1.orderEmbOfFin rfl i).isLt t.isLt⟩ : Fin T)) =
        ⇑(p2.orderEmbOfFin hcard.symm) := by
      apply Finset.orderEmbOfFin_unique hcard.symm
      · intro i
        have hmem := Finset.orderEmbOfFin_mem p1 rfl i
        rw [Finset.mem_filter] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (p1.orderEmbOfFin rfl i).isLt, hmem.2⟩
      · intro a b hab
        exact (p1.orderEmbOfFin rfl).strictMono hab
    have hfn : ∀ (n1 n2 : ℕ) (heq : n1 = n2) (g1 : Fin n1 → Fin K) (g2 : Fin n2 → Fin K),
        (∀ i : Fin n1, g1 i = g2 ⟨i.val, heq ▸ i.isLt⟩) → A n1 g1 = A n2 g2 := by
      intro n1 n2 heq; subst heq; intro g1 g2 hg; congr 1; funext i; exact hg i
    apply hfn p1.card p2.card hcard
    intro i
    have hord : (p2.orderEmbOfFin rfl) ⟨i.val, hcard ▸ i.isLt⟩ =
        ⟨(p1.orderEmbOfFin rfl i).val, lt_trans (p1.orderEmbOfFin rfl i).isLt t.isLt⟩ := by
      have hsub_eq : (fun j : Fin p1.card => (p2.orderEmbOfFin rfl) ⟨j.val, hcard ▸ j.isLt⟩) =
          ⇑(p2.orderEmbOfFin hcard.symm) :=
        Finset.orderEmbOfFin_unique hcard.symm
          (fun j => Finset.orderEmbOfFin_mem p2 rfl _)
          (fun a b hab => (p2.orderEmbOfFin rfl).strictMono hab)
      exact (congrFun hsub_eq i).trans (congrFun huniq i).symm
    rw [hord]
  -- Apply Theorem 4.1 on the specific instance `(q, y)` via a trivial per-forecaster wrapper
  -- Wait: hSub in ThmUpperBoundMultiCalibeating quantifies over ALL q0, so instead we apply
  -- the direct two-line composition using hCoro on `fun t => q t n` and `hExp` directly!
  let pExp : Fin T → Fin N → Simplex K :=
    fun t j => runDetCalibeating subAlg (fun s => q s j) y t
  have h1 := hExp pExp y n
  unfold expectedExpertRegret at h1
  have h2 := hCoro hT loss hProper B C₁ hBdd hC₁ A hReg (fun t => q t n) y
  have hmono : C₁ * Real.sqrt (((distinctForecasts (fun t => q t n)).card : ℝ) * (K : ℝ) * (T : ℝ)) ≤
      C₁ * Real.sqrt ((m : ℝ) * (K : ℝ) * (T : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hC₁
    apply Real.sqrt_le_sqrt
    have hcm : ((distinctForecasts (fun t => q t n)).card : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (hCard n)
    have hKT : (0 : ℝ) ≤ (K : ℝ) * (T : ℝ) := by positivity
    nlinarith
  have hexp_eq :
      finExpect (composeMultiCalibeating (fun _ => subAlg) E)
          (fun D => cumLoss loss (runDetMulti D q y) y) =
        finExpect E (fun D => cumLoss loss (runDetMulti D pExp y) y) := by
    rfl
  unfold expectedMultiCalibeatingExcess
  rw [hexp_eq]
  have hp_eq : (fun t => pExp t n) = algCalibeatingFromRegret A (fun s => q s n) y := by
    dsimp [pExp]
    exact hrun_eq (fun s => q s n) y
  rw [hp_eq] at h1
  linarith

end Proofs.CoroUpperBoundMultiBoundedLoss
