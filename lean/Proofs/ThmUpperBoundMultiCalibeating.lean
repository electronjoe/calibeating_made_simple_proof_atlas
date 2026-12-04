import Statements.MultiCalibeating

/-!
# Proof of Theorem 4.1 (`thm:upper-bound-multi-calibeating`)

Composes the experts regret bound of `E` on expert predictions `p_t^(n)` with the
per-forecaster calibeating bound of `sub n`.
-/

namespace Proofs.ThmUpperBoundMultiCalibeating

open Statements

theorem main : Statements.ThmUpperBoundMultiCalibeating := by
  intro K N T loss αT γT sub hSub E hExp q y n
  let pExp : Fin T → Fin N → Simplex K :=
    fun t j => runDetCalibeating (sub j) (fun s => q s j) y t
  have hexp_eq :
      finExpect (composeMultiCalibeating sub E) (fun D => cumLoss loss (runDetMulti D q y) y) =
        finExpect E (fun D => cumLoss loss (runDetMulti D pExp y) y) := rfl
  have h1 := hExp pExp y n
  unfold expectedExpertRegret at h1
  have h2 := hSub n (fun t => q t n) y
  unfold expectedMultiCalibeatingExcess
  rw [hexp_eq]
  have hpExp_n : (fun t => pExp t n) = runDetCalibeating (sub n) (fun s => q s n) y := rfl
  rw [hpExp_n] at h1
  linarith

end Proofs.ThmUpperBoundMultiCalibeating
