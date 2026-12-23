# A smaller constant in the CLR bound in three dimensions

**Author:** Lucian Jasper Domeisen

**This is an AI-assisted proof.** AI tools were used to find the argument, write it up, check it and formalize it in Lean. The models were Claude Opus 5.6 (max effort) and ChatGPT Astra 6.3 (extra high effort).

**DOI:** [10.5281/zenodo.25528419](https://doi.org/10.5281/zenodo.25528419)

**Lean proof on Palomar:** [PALOMAR-2026-12-23-000120](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000120)

The Cwikel–Lieb–Rozenblum (CLR) bound controls the number $N(V)$ of negative eigenvalues of the Schrödinger operator $-\Delta-V$ on $\mathbb R^3$:

```math
N(V)\le C\int_{\mathbb R^3}V_+^{3/2}\,dx .
```

The best published constant is still the one Lieb found in 1976, as far as a literature search on 22 December 2026 could tell. This repository contains a proof that a smaller one works, and a Lean 4 formalization of the main theorem.

| Constant in three dimensions | $C$ | $C/L_{\mathrm{cl}}$ |
| :--- | :--- | :--- |
| Lieb 1976 | 0.115622 | 6.84686 |
| **New, short certificate** (can be checked by hand) | 444925/(1259712π) ≈ **0.112426** | **6.65758** |
| **New, long certificate** (exact computer check) | **0.111193** | **6.58458** |
| No constant below this can hold (Sobolev) | 0.077997 | 4.61880 |

Here $L_{\mathrm{cl}}=1/(6\pi^2)$ is the semiclassical constant.

- **Introduction:** [intro.pdf](work/intro.pdf) (7 pages, for readers with undergraduate mathematical physics)
- **Paper:** [proof.pdf](work/proof.pdf) (10 pages, [LaTeX source](work/proof.tex))
- **Lean:** [the formal statement](work/lean/BeatLieb/Theorem1.lean) and a [report on what it covers and what you still have to trust](work/lean/TRUST_REPORT.md)

> **Status (22 December 2026).** Theorem 1, the bound above, is fully checked in Lean with both constants. The paper has not been refereed, and no human expert has read it yet. Comments and corrections are welcome as [issues](https://github.com/lucianjasperdomeisen/beat-lieb/issues).

## The idea

For $V\ge0$ let $\kappa_j$ be the eigenvalues of $-\Delta u=\kappa Vu$. Then $N(V)$ is at most the number of $\kappa_j$ below 1.

**1. A monotone quantity (Theorem 2).** The function

```math
P(\alpha)=\sum_j\frac{\sqrt\alpha}{\kappa_j(\kappa_j+\alpha)}
```

is nondecreasing in $\alpha$ and never exceeds its limit $\frac{1}{4\pi}\int V^{3/2}$. For smooth $V$ this follows from an identity whose right-hand side is an integral of squares:

```math
\alpha^{5/2}P'(\alpha)=2\int_0^\infty\Bigl\lVert\sum_{i=1}^3[\partial_i,G_E]\,\partial_i\,G_E^{1/2}\Bigr\rVert_{\mathrm{HS}}^2\,dE,
\qquad G_E=(-\Delta+\alpha V+E)^{-1}.
```

Dimension three is special here: in other dimensions the same computation leaves an extra term.

**2. A certificate.** The function

```math
\Psi(\kappa)=\frac{34225}{729}\,\frac{(\kappa-28)^2}{\kappa(\kappa+4)^2(\kappa+36)^2}
```

is at least 1 on $(0,1]$ and never negative, so $N(V)\le\sum_j\Psi(\kappa_j)$. That sum is a positive multiple of $P(36)$ minus positive multiples of $P'(36)$ and $P'(4)$. By step 1 the derivatives can be dropped and $P(36)$ is bounded by its limit, which gives $C=444925/(1259712\pi)$. The long certificate does the same with more terms.

## What Lean checks

```lean
theorem theorem1 (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞)
      ≤ ENNReal.ofReal (444925 / (1259712 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ))
```

`N V` is the largest dimension of a space of test functions on which $\int|\nabla u|^2<\int Vu^2$, as in the paper. `theorem1'` is the same statement with the constant 0.1112. There is no `sorry`, no added axiom, and none of the five facts that the paper cites from the literature is assumed.

| | Checked in Lean | Only in the paper |
| :--- | :--- | :--- |
| **Theorem 1** (the bound) | completely, with both constants | |
| **Theorem 2** (monotonicity) | the form Theorem 1 needs, for $V=\varphi^2$ with $\varphi$ smooth and compactly supported | general $V\in L^{3/2}$, and the formula for $P'$ |
| **Commutator identity** (Lemma 3) | yes, with the paper's own algebra | |
| **Improvement on Lieb** | | Lieb's value is taken from the literature |

Some steps are proved in Lean by a different route than in the paper. The [report](work/lean/TRUST_REPORT.md) goes through all 25 steps.

## Run the checks

**Lean.** You need [elan](https://github.com/leanprover/elan) and several GB of disk space for Mathlib. From the repository root:

```bash
cd work/lean
lake exe cache get        # download the compiled Mathlib
lake build                # check every proof
lake env lean Audit.lean  # print the statement and its axioms
```

The last command must report `AXIOM CHECK PASSED`. On macOS, `zsh work/lean/check.sh` does all of this from scratch and also runs a second, independent proof checker.

**Python.** You need Python 3 with `numpy`, `scipy` and `sympy`. From the repository root:

```bash
# both certificates and the algebra of Lemma 3 (exact), then numerical tests
python3 -B work/verify.py

# the commutator identity again, over the rationals in a different algebra
python3 -B work/search/exact_identity.py
```

`verify.py` ends with `all checks passed`, and `exact_identity.py` with `IDENTITY HOLDS EXACTLY`. The numerical tests are sanity checks and not part of the proof.

## Files

```text
work/
├── proof.pdf, proof.tex        the full proof, in 25 numbered steps
├── intro.pdf, intro.tex        introduction to the problem and the ideas
├── verify.py                   exact checks and numerical tests
├── lean/                       Lean 4 formalization of Theorem 1
│   ├── BeatLieb/Theorem1.lean  the statement, start here
│   ├── Challenge.lean          the statement alone, without the proof
│   ├── formalization.yaml      sources, tools used and what is not covered
│   ├── TRUST_REPORT.md         what is checked, step by step
│   ├── NOTES.md                guide to the Lean files
│   └── check.sh                the complete check
├── search/                     how the proof was found (not needed to check it)
└── conjecture/                 notes on a stronger inequality (not used by the proof)
```

## Limits and an open question

- **This method is nearly used up.** Numerically, Theorem 2 alone cannot give less than about $6.584 L_{\mathrm{cl}}$.
- **A stronger inequality would give more.** Write $L(\alpha)=\sum_j\bigl[\alpha/\kappa_j-\ln(1+\alpha/\kappa_j)\bigr]$ and $R=\alpha L'-\frac32L$. Theorem 2 says that $R'\ge0$. The conjecture is $\alpha R'\ge\frac12R$, which would lower the bound to about $6.02 L_{\mathrm{cl}}$. A numerical search over 780 radial potentials found no counterexample, but there is no proof. See the [notes](work/conjecture/notes.md).

## References

- E. H. Lieb, *Bounds on the eigenvalues of the Laplace and Schroedinger operators*, Bull. Amer. Math. Soc. **82** (1976), 751–753. [doi:10.1090/S0002-9904-1976-14149-3](https://doi.org/10.1090/S0002-9904-1976-14149-3)
- R. L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems*, 2020. [arXiv:2007.09326](https://arxiv.org/abs/2007.09326)
- L. Schimmer, *The state of the Lieb–Thirring conjecture*, 2022. [arXiv:2203.06051](https://arxiv.org/abs/2203.06051)

---

© 2026 Lucian Jasper Domeisen. Licensed under the [Apache License 2.0](LICENSE).
