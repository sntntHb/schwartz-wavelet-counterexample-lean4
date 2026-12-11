# Negative Resolution of Problem 3.6: Schwartz-Class Orthonormal Wavelets Without Compact Frequency Support (`arXiv:1905.08230`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4735](https://img.shields.io/badge/unsolved--science-PR%20%234735-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4735)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990786.svg)](https://doi.org/10.5281/zenodo.24990786)
[![Verify Lean 4](https://github.com/sntntHb/schwartz-wavelet-counterexample-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/schwartz-wavelet-counterexample-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) negative resolution of **Problem 3.6 (Section 3.5)** of M. Bownik and Z. Rzeszotnik, *Open problems in wavelet theory* (`arXiv:1905.08230`, `ARXM-30007`).

## Main Result

Problem 3.6 asks whether an orthonormal wavelet $\psi$ belonging to the Schwartz class $\mathcal{S}(\mathbb{R})$ must have compactly supported Fourier transform $\hat{\psi}$.

**Theorem (Answer: NO):** Perturbing a standard $1$-periodic $C^{\infty}$ Meyer low-pass filter on pairwise disjoint dyadic intervals $I_n = (x_n - \delta_n, x_n + \delta_n) \subset [49/128, 1/2)$ with $x_n = 1/2 - 7 \cdot 2^{-(n+5)}$, $\delta_n = 2^{-(n+6)}$, and $\varepsilon_n = 2^{-(n^2 + 10)}$ yields a $C^{\infty}$ QMF low-pass filter $m_0$ satisfying Cohen's condition whose MRA wavelet $\psi$ belongs to $\mathcal{S}(\mathbb{R})$ (via doubling-map kill-zone landing in $(17/32, 19/32)$ at step $r = n + 1$), while satisfying $\lvert \hat{\psi}(2^{n+1} - 7/8) \rvert \ge 2^{-(n+1)/2}\varepsilon_n > 0$ for every $n \ge 1$ — hence $\mathrm{supp}(\hat{\psi})$ is unbounded.

*Scope note:* Completely disjoint from Bownik–Weber Problem 2.7 (open PR `#2632`).

## Files

- [`SchwartzWaveletCounterexample.lean`](SchwartzWaveletCounterexample.lean) — 765-line standalone pure Lean 4 (`Init`-only) formalization (`#print axioms`: `[propext, Quot.sound]`, zero `Classical.choice`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only exact rational geometry/orbit, QMF/orthonormality/Calderón, and unbounded-support verifier.
- [`REPORT.md`](REPORT.md) — complete mathematical proof and verification summary.

## Verification

```bash
lean SchwartzWaveletCounterexample.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
