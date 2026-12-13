# AI-Assisted Lean 4 Proofs of Guillera's $1/\pi^2$ Identities

This repository provides **completely unconditional (zero-hypothesis) Lean 4 formal proofs** of Jesús Guillera's two 2002 Ramanujan-type central-binomial series identities for $1/\pi^2$:

$$\sum_{n=0}^{\infty} \frac{120n^2 + 34n + 3}{2^{16n}} \binom{4n}{2n} \binom{2n}{n}^4 = \frac{32}{\pi^2},$$

$$\sum_{n=0}^{\infty} (-1)^n \frac{820n^2 + 180n + 13}{2^{20n}} \binom{2n}{n}^5 = \frac{128}{\pi^2}.$$

It is packaged minimally for independent inspection and Palomar Registry submission (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, axiom audit, and single-command verification).

---

## Target Theorems (Zero Hypotheses)

In [`Challenge.lean`](./Challenge.lean) and proved in [`Solution.lean`](./Solution.lean) (via [`GuilleraPi2/GuilleraPi2Unconditional.lean`](./GuilleraPi2/GuilleraPi2Unconditional.lean)):

```lean
theorem guillera_120_series_identity :
    ∑' n : ℕ, (((120 * n ^ 2 + 34 * n + 3 : ℕ) : ℝ) / (2 ^ (16 * n) : ℝ)) *
      (Nat.centralBinom (2 * n) : ℝ) * (Nat.centralBinom n : ℝ) ^ 4 = 32 / (Real.pi ^ 2)

theorem guillera_820_series_identity :
    ∑' n : ℕ, ((-1 : ℝ) ^ n * ((820 * n ^ 2 + 180 * n + 13 : ℕ) : ℝ) / (2 ^ (20 * n) : ℝ)) *
      (Nat.centralBinom n : ℝ) ^ 5 = 128 / (Real.pi ^ 2)
```

Neither theorem carries any assumptions before the colon `:`.

---

## One-Command Reviewer Verification

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib4 revision:** pinned in [`lake-manifest.json`](./lake-manifest.json) (`6ac5f8c0c080241a2bb1a2241cbb1d5a067e4cd7`)

From a fresh clone:

```bash
lake exe cache get
./scripts/verify_lean.sh
```

[`scripts/verify_lean.sh`](./scripts/verify_lean.sh) checks:
1. Module headers and file size limits (`scripts/check-lean-sources.py`).
2. Zero `sorry`, `admit`, custom `axiom`, or `native_decide` across `GuilleraPi2/`, `GuilleraPi2Proof.lean`, and `Solution.lean`.
3. Clean compilation of `GuilleraPi2Proof` and `Solution`.
4. Kernel axiom inspection via [`GuilleraPi2/AxiomAudit.lean`](./GuilleraPi2/AxiomAudit.lean), confirming both main theorems (and `PeriodicCarlson.periodic_carlson_strip`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Palomar Comparator check

Requires `bwrap` (bubblewrap); can be run from a clean checkout or an existing workspace:

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

---

## Repository Map

| Path | Lines | Declarations | Role |
|---|---:|---:|---|
| `GuilleraPi2/PeriodicCarlson.lean` | 417 | 19 | Reusable 1-periodic Carlson strip theorem (`periodic_carlson_strip`) |
| `GuilleraPi2/GuilleraPi2Unconditional.lean` | 1,977 | 72 | Pole-free WZ pair, Beta & split-product strip bounds, diagonal WZ telescoping, both `1/π²` theorems |
| `GuilleraPi2/AxiomAudit.lean` | 15 | 3 `#print axioms` | Kernel dependency audit for main theorems |
| `GuilleraPi2Proof.lean` | 4 | — | Root Lake library target |
| `Challenge.lean` | 30 | 2 | Palomar Comparator statement surface (deliberate `sorry`) |
| `Solution.lean` | 26 | 2 | Palomar Comparator proved solution declarations |
| `scripts/verify_lean.sh` | 43 | — | Single-command build and axiom gate |
| `scripts/verify-comparator.sh` | 40 | — | Palomar Comparator verification (Lean, nanoda, con-ron kernels) |

---

## AI-Assisted Provenance & Black-Box Workflow

- **Mathematical Lineage:** The two $1/\pi^2$ series identities and their WZ pairs are from Jesús Guillera (2002/2003; `arXiv:math/0503345`), while the periodic Carlson-strip closure follows Guillera (2025; `arXiv:2503.00570`). Note that Google DeepMind's `formal-conjectures` repository does not currently include conjectures for Guillera's $1/\pi^2$ series.
- **AI-Assisted Disclosure:** Constructed using **Google Antigravity Orchestrator with Gemini 4 Neon Medium** (subscription-based usage), with Python/SymPy used solely as an untrusted cross-check of WZ polynomial identities before Lean kernel compilation, and **GitHub Copilot Fusion (free tier)** additionally used for an independent pre-submission review of repository structure, statement fidelity, and Palomar metadata. The human author is not a specialist in the complex-analytic, Wilf–Zeilberger, and Carlson-theorem techniques inside the proof and follows a kernel-checked black-box approach—inspecting the zero-hypothesis statements in `Challenge.lean`, the axiom audit, and automated build/comparator gates—while the internal Lean proofs and technical exposition in the accompanying paper were drafted by AI from the verified Lean artifact.
- **Paper:** [`paper/GuilleraPi2.pdf`](./paper/GuilleraPi2.pdf)

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
