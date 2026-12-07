> **Renamed to Proof Rosetta:** This project has moved to [**`electronjoe/calibeating-made-simple-proof-rosetta`**](https://github.com/electronjoe/calibeating-made-simple-proof-rosetta) and its live interactive site is now hosted at [**`https://electronjoe.github.io/calibeating-made-simple-proof-rosetta/`**](https://electronjoe.github.io/calibeating-made-simple-proof-rosetta/).  
> This repository is retained as a public archive copy so previously shared links continue to work; the old GitHub Pages URL automatically redirects to the new Proof Rosetta site.

# Proof Atlas: *Calibeating Made Simple* (`arXiv:2603.22167v1`)

[![Verify Lean claims](https://github.com/electronjoe/calibeating_made_simple_proof_atlas/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/electronjoe/calibeating_made_simple_proof_atlas/actions/workflows/verify-lean.yml)

**Live Proof Atlas Explorer & Dashboard:** https://electronjoe.github.io/calibeating_made_simple_proof_atlas/

Formal Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) verification and mathematical audit of **Yurong Chen, Zhiyi Huang, Michael I. Jordan, and Haipeng Luo**, *"Calibeating Made Simple"* ([arXiv:2603.22167v1](https://arxiv.org/abs/2603.22167), March 2026), executed in Proof Atlas **`quick`** triage mode with **`paranoid`** GitHub Actions Lean CI (offline network-isolated `unshare` + `Challenge`/`Solution` + independent kernel checking).

---

## Verification Manifest Summary

See [dist/VERIFICATION.md](dist/VERIFICATION.md) for the full machine-generated Verification Manifest, statement SHA-256 digests, and axiom profiles.

| Category | Count | Details |
| :--- | :---: | :--- |
| **Total manuscript claims inventoried** | **23** | 16 headline results + 7 supporting lemmas/facts (all 23 Gate-1 statement-locked in Lean 4) |
| **Unconditionally closed & assembled (`Assembly.lean` / `Challenge.lean` / `Solution.lean`)** | **9** | `thm:upper bound`, `coro:upper-bound-bounded-loss`, `thm:lower bound`, `coro:lower-bound-bounded-loss`, `coro:lower-bound-brier-log`, `thm:upper-bound-multi-calibeating`, `coro:upper-bound-multi-bounded-loss`, `thm:lower bound-multi-calibeating`, `lem:bm` |
| **Formally refuted in Lean 4 (literal statement kept intact; kernel-checked counterexamples)** | **8** | `coro:upper-bound-mixable`, `coro:upper-bound-multi-mixable`, `coro:lower-bound-multi-bounded`, `coro:lower-bound-multi-brier-log`, `thm:calibeating-calibration`, `lmm:multi-class-exante-to-expost`, `lmm:close-form-calibration` (Part 1 proved, Part 2 refuted), `lmm:single-class-calibration-conversion` |
| **Simultaneous calibration corollaries (parameter-tuning subproofs checked; parent open pending Theorem 5.1 repair)** | **3** | `coro:binary-calibeating-calibration`, `coro:multi-class-calibeating-calibration`, `coro:multi-class-calibeating-calibration-tradeoff` |
| **External literature lemmas (Gate-1 locked; `lem:lopsided` includes Subroutine 3.2 crash refutation)** | **3** | `lem:discretization` (Fishelson et al. 2025), `lem:lopsided` (Sani et al. 2014), `lmm:freedman` (Beygelzimer et al. 2011) |

- **Axiom profile:** Standard Lean classical axioms only (`propext`, `Classical.choice`, `Quot.sound`); **zero `sorry`**, **zero custom axioms**.
- **Blind clause-by-clause correspondence:** Recorded for all 23 claims in [comparisons.json](comparisons.json).
- **Verbatim manuscript edits:** 13 exact patch suggestions targeting every verified mathematical error, missing regime guard, and typo in [manuscript-edits.json](manuscript-edits.json).

---

## Verified Mathematical Findings & Formal Counterexamples

All five mathematical findings below were independently verified and **formally proved as zero-`sorry` Lean 4 theorems** (never weakening a false statement to fake a green check):

1. **Probability-1 Refutation of Lemma C.1 (`lmm:multi-class-exante-to-expost`), Fact C.2 (`lmm:close-form-calibration`), and Lemma C.3 (`lmm:single-class-calibration-conversion`):**
   - `sections/appendix_calibeating_calibration.tex:94` defines $\widetilde{K}_T$ with `\min_\sigma` instead of `\max_\sigma`, making $\widetilde{K}_T^{\text{lit}} \le 0$ and immediately refuting Fact C.2 (`Proofs.RefuteExAnteToExPost.refuteFactCloseFormTildeKT`), while Part 1 ($K_T$ closed form) is true and proved (`Proofs.FactCloseFormKT.main`).
   - **Even after repairing `\min_\sigma` to `\max_\sigma`**, Lemma C.1 and Lemma C.3 are **false with probability 1** for adaptive randomized algorithms (`Proofs.RefuteExAnteToExPost.refuteMultiClass`, `Proofs.RefuteExAnteToExPost.refuteSingleClass`): for $K=2, M=2, T=10000, \delta=1/2, \gamma=1/T$, an algorithm flipping one fair coin $B \in \{0,1\}$ at $t=0$ achieves marginal $\Pr(p_t = z_i) = 1/2$ and $\widetilde{K}_T = 2/T = 0.0002$, yet $K_T \ge 4998$ (vs. RHS $< 1345$) and $K_T(0) \ge 2499$ (vs. RHS $< 539$) for *both* outcomes of $B$. Additionally, the proof of Lemma C.3 plugs a random data-dependent $\mu_i$ into Freedman's inequality (Lemma C.4) without peeling.
   - *Repair:* Restrict Lemmas C.1 & C.3 to deterministic non-adaptive distributions $P_{1:T}$ (and in Theorem 5.1, condition on $\mathsf{A}^*$'s randomness before applying concentration).

2. **Mixability vs. Exp-Concavity Refutation of Corollaries 3.4 & 4.3 (`coro:upper-bound-mixable`, `coro:upper-bound-multi-mixable`):**
   - Definition 3.3 defines $\eta$-mixability (even labeled `\label{def:exp-concavity}`) and Corollaries 3.4 & 4.3 apply EWOO (Hazan et al. 2007), which outputs the posterior mean $\mathbb{E}_\pi[p]$ and requires $\eta$-exp-concavity.
   - `Proofs.RefuteMixable.refuteMixable` and `Proofs.RefuteMixable.refuteMultiMixable` formally prove that the binary loss $\ell(p,1) = \frac{2}{3} - p + \frac{p^3}{3}$, $\ell(p,0) = \frac{p^2}{2} + \frac{p^3}{3}$ on $p \in [0,1]$ is strictly proper, convex, bounded in $[0, 5/6]$, and **$2$-mixable**, yet **not $\eta'$-exp-concave for any $\eta' > 0$** (since $\ell''(0,1) = 0$ while $\ell'(0,1) = -1$).
   - *Repair:* Either replace $\eta$-mixability with $\eta$-exp-concavity, or replace EWOO + linear-mixture Hedge with Vovk's Aggregating Algorithm.

3. **Single-Bin ($|Q|=1$) Collapse Refutation of Corollaries 4.5 & 4.6 (`coro:lower-bound-multi-bounded`, `coro:lower-bound-multi-brier-log`):**
   - `Proofs.RefuteSingleBinMultiLower.refuteMultiBounded` and `refuteMultiBrierLog` prove that when $|Q|=1$, every external forecaster outputs a constant forecast with identical refinement score $\mathrm{bestConstLoss}$, enabling $N$-independent excess loss and refuting $\Omega(\sqrt{T\log N})$ and $\Omega(\log N)$ as $N \to \infty$.
   - *Repair:* Add explicit regime guards $|Q| \ge 2$, $\log N = O(T)$, and $|Q| \le T$ (resp. $|Q| \le T/2$).

4. **Theorem 5.1 (`thm:calibeating-calibration`) & Subroutine 3.2 (`alg:lopsided`) Weight-Freeze Crash:**
   - Theorem 5.1 drops the $+O(1)$ term from Eq. (6), claiming $O(\varepsilon^2 T)$ for all $\varepsilon \in (0,1)$ — formally refuted by `Proofs.RefuteLopsidedAndThm5.thmCalibeatingNoConstRefutation`.
   - Subroutine 3.2 allows $\eta \in (0, 1/2]$ with $s_{t+1} = s_t(1 + \eta(g_t^{(2)} - g_t^{(1)}))$ on squared-$\ell_2$ Brier losses taking values in $[0,2]$: at $\eta = 1/2$ and $\delta_t = -2$, $s_1 = 0$, permanently freezing $w_t = 0$ and incurring $\ge 2T - 4$ linear regret — formally proved in `Proofs.RefuteLopsidedAndThm5.algLopsidedCrash`.
   - *Repair:* Restore $+O(1)$ in Theorem 5.1, restrict $\eta \in (0, 1/4]$ (or normalize Brier loss by $1/2$) in Subroutine 3.2, and condition on $\mathsf{A}^*$'s randomness with a repaired non-adaptive concentration lemma.

5. **Implicit Anytime Hypothesis in Theorem 3.1 (`thm:upper bound`) & Minor Manuscript Typos:**
   - Theorem 3.1 instantiates $\mathsf{A}$ on each bin subsequence of unknown length $n_T(q)$, requiring $\mathsf{A}$ to be anytime (horizon-oblivious).
   - Four additional minor typos were caught and patched in [manuscript-edits.json](manuscript-edits.json) (`multi-calibeating.tex:58`, `appendix_calibeating_calibration.tex:64`, `:178`, `:222`).

---

## Local Reproduction & Paranoid Verification

Prerequisites: [`elan`](https://github.com/leanprover/elan) (which installs `leanprover/lean4:v4.33.1` from `lean/lean-toolchain`) and Python 3.10+.

```bash
# 1. Fetch prebuilt Mathlib v4.33.1 .olean cache and build all Lean libraries
cd lean
lake exe cache get
lake build Statements Routine Proofs Assembly Challenge Solution

# 2. Verify Challenge/Solution hash locks and Proof Atlas assembly consistency
cd ..
python3 tools/proof-atlas/scripts/atlas.py challenge . --check
python3 tools/proof-atlas/scripts/atlas.py release-check . --check

# 3. Run the paranoid offline verification pipeline (as executed in GitHub Actions)
python3 tools/proof-atlas/scripts/verify_ci.py --prepare-only
python3 tools/proof-atlas/scripts/verify_ci.py --install-paranoid-tools /tmp/paranoid-bin
PATH="/tmp/paranoid-bin:$PATH" python3 tools/proof-atlas/scripts/verify_ci.py --offline /tmp/lean-verification.json
```

---

## AI Provenance Disclosure

This Proof Atlas formalization, Lean 4 proof development, formal counterexample construction, blind correspondence review, and manuscript-edit extraction were authored with AI assistance using **Antigravity / Google Gemini 4 Neon (High effort)** under the Proof Atlas `quick` triage workflow. Every Lean proof and counterexample is mechanically kernel-checked by Lean `v4.33.1` (and independently re-checked in GitHub Actions paranoid CI with network isolation and an external Lean kernel checker).

## License

The Lean 4 formalization, Proof Atlas metadata, and tooling in this repository are released under the [MIT License](LICENSE). The original manuscript PDF and TeX sources in `manuscript/` remain copyright their respective authors (Chen, Huang, Jordan, Luo, [arXiv:2603.22167v1](https://arxiv.org/abs/2603.22167)).
