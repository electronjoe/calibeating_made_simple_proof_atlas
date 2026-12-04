# Lessons Learned for Proof Atlas

Feedback from executing a fast-mode (`quick`) Lean 4 formalization and mathematical audit of **arXiv:2603.22167v1** (*Calibeating Made Simple*, Chen, Huang, Jordan, Luo, 2026) under Lean `v4.33.1` and paranoid CI.

## 1. TeX Parser Gaps: `\begin{restatable}` and `\begin{fact}`

- **Observation:** `import_arxiv.py` and `atlas.py` did not automatically recognize `thmtools` `\begin{restatable}{...}{...}` environments (missing 6 of 23 claims in this paper: `thm:lower bound`, `thm:lower bound-multi-calibeating`, `coro:multi-class-calibeating-calibration-tradeoff`, `lem:bm`, `lmm:multi-class-exante-to-expost`, and `lmm:single-class-calibration-conversion`) or `\begin{fact}` (`lmm:close-form-calibration`).
- **Workaround:** Added `"fact"` to `environments` with `"environment_kinds": {"fact": "lemma"}` and manually entered all 6 restatable claims in `extra_claims` with verified line ranges.
- **Recommendation:** Add native `thmtools` `\begin{restatable}[opt]{env}{macro}` parsing (mapping the inner environment to its kind) and include `fact` in the default `environments` list.

## 2. First-Class `"refuted"` Claim Status & Paranoid CI Coverage of Counterexamples

- **Observation:** Eight claims in this paper have literal mathematical statements that are false and were **formally refuted in Lean 4** (kernel-checked proofs of `¬ Statements.<Claim>` or concrete counterexamples, e.g. `Proofs.RefuteMixable.refuteMixable`, `Proofs.RefuteExAnteToExPost.refuteMultiClass`, `Proofs.RefuteLopsidedAndThm5.algLopsidedCrash`). Proof Atlas currently lacks a first-class `"refuted"` status alongside `"closed"`, `"conditional"`, and `"blocked"`, so refuted claims must be recorded as `status: "blocked"` with checked `subproofs` and `comparisons.json` `weaker conclusion` differences. Furthermore, `atlas.py assemble` / `Challenge.lean` / `Solution.lean` only include `"closed"` claims, meaning kernel-checked formal counterexamples are not automatically re-checked inside `Challenge.lean`/`Solution.lean` under paranoid CI.
- **Recommendation:** Add a first-class `"refuted"` (or `"counterexample"`) claim status with a dedicated `refutation_declaration` target that `assemble`, `challenge`, and paranoid `verify_ci.py` verify against `¬ Statements.<Claim>` (or a declared refutation `Prop`) alongside positive closed claims.

## 3. Parent-Level vs. Per-Subproof `run_log` and `checked_inputs`

- **Observation:** When a claim has multiple independently audited `subproofs` (for example, `thm:calibeating-calibration` has two separate formal refutations and `lmm:close-form-calibration` has both a positive Part 1 proof and a Part 2 refutation), `atlas.py assemble` validates `run_log` and `checked_inputs` on the parent `work[cid]` entry rather than on each individual subproof entry, triggering validation errors unless parent `checked_inputs` is manually merged from all subproofs.
- **Recommendation:** Validate `run_log` and `checked_inputs` directly on each checked `subproof` object (falling back to the parent only for backward compatibility).

## 4. Barrel `Contracts/StatementContract.lean` Couples Gate-1 Hashes

- **Observation:** Having a single barrel `Contracts/StatementContract.lean` import `Statements` (which re-exports all four `Statements/*.lean` files) causes every claim's Gate-1 `statement_inputs` fingerprint to change whenever *any* single `Statements/*.lean` file is edited—even for unrelated claims in other sections.
- **Recommendation:** Recommend per-section or per-claim statement contract modules (or import only the specific `Statements.<Section>` module in `audit_lean.py --statement-only`) so editing one section's statement does not invalidate unrelated Gate-1 receipts.

## 5. `hosting.py` Workflow Setup Asymmetry

- **Observation:** `hosting.py --github OWNER/REPO --visibility public --pages` and `--lean-ci --lean-ci-level paranoid` are mutually exclusive CLI flags (requiring two invocations). More subtly, `--lean-ci` automatically installs `.github/workflows/verify-lean.yml`, whereas `--pages` does **not** automatically install `.github/workflows/pages.yml` or populate `tools/proof-atlas/`, even though `--publish` later requires `.github/workflows/pages.yml` to be committed on `main`.
- **Recommendation:** Either allow combining `--github ... --pages --lean-ci --lean-ci-level paranoid` in one call, or have `--pages` install `.github/workflows/pages.yml` (normalized to LF line endings; note `references/github-pages.yml` currently has CRLF line endings) and offer a `--sync-tools` flag to vendor `tools/proof-atlas/`.

## 6. Append-Only Friction When Re-Locking Gate-1 Receipts

- **Observation:** `audit_lean.py` refuses to overwrite an existing output JSON file—a good append-only safety default—but when a legitimate statement constant or signature adjustment requires re-locking Gate 1 before `compare`, agents must manually remove or version old `evidence/gate1/*.json` files.
- **Recommendation:** Add an explicit `--overwrite-gate1` flag (or automatic versioned suffixing) documented in `SKILL.md` for pre-proof Gate-1 updates, while keeping post-closure evidence strictly append-only.
