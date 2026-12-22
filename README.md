# A smaller constant in the CLR bound in three dimensions

**Author:** Lucian Jasper Domeisen

**This is an AI-assisted proof.** AI tools were used to find the argument, write it up and check it.

The Cwikel–Lieb–Rozenblum (CLR) bound controls the number $N(V)$ of negative eigenvalues of the Schrödinger operator $-\Delta-V$ on $\mathbb R^3$:

```math
N(V)\le C\int_{\mathbb R^3}V_+^{3/2}\,dx .
```

The best published constant is still the one Lieb found in 1976, as far as a literature search on 22 December 2026 could tell. This repository contains a proof that a smaller one works.

| Constant in three dimensions | $C$ | $C/L_{\mathrm{cl}}$ |
| :--- | :--- | :--- |
| Lieb 1976 | 0.115622 | 6.84686 |
| **New, short certificate** (can be checked by hand) | 444925/(1259712π) ≈ **0.112426** | **6.65758** |
| **New, long certificate** (exact computer check) | **0.111193** | **6.58458** |
| No constant below this can hold (Sobolev) | 0.077997 | 4.61880 |

Here $L_{\mathrm{cl}}=1/(6\pi^2)$ is the semiclassical constant.

**Read the proof: [proof.pdf](work/proof.pdf)** (10 pages, [LaTeX source](work/proof.tex)). It has 25 numbered steps, each marked as proved there or checked by exact computation. Besides textbook analysis it uses five facts from the literature, listed in Section 2, and Section 9 shows what rests on what.

> **Status (22 December 2026).** The proof is complete and written out, but no human expert has checked it yet. Two separate AI reviews found no error in either bound. The second one found missing details and two statements worded too broadly, which are now fixed.

## The idea

For $V\ge0$ let $\kappa_j$ be the eigenvalues of $-\Delta u=\kappa Vu$. Then $N(V)$ is at most the number of $\kappa_j$ below 1.

**1. A monotone quantity.** The function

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

## What is checked, and how

| Part of the proof | Proof by hand | Exact computer check | Numerical test |
| :--- | :---: | :---: | :---: |
| Short certificate (Step 5) | yes | yes | |
| Long certificate (Step 25) | | yes, by two methods | |
| Algebra of the commutator identity (Lemma 3, Steps 19–20) | yes | yes, in two different algebras | yes |
| Trace formulas in $\alpha$ and $E$ (Lemma 2, Steps 12–15) | yes | | yes |
| Monotonicity and upper bound (Theorem 2, Steps 21–23) | yes | | yes |
| Analysis: trace-class rules, limits in $E$, Lemma 1, general $V\in L^{3/2}$ (Steps 1–4, 6–11, 16–18) | yes | | |

The numerical tests use floating point and a few explicit potentials. They are sanity checks and not part of the proof. The analysis in the last row rests on the written proof alone, so it needs a careful reader most, together with Lemmas 2 and 3.

## Run the checks

You need Python 3 with `numpy`, `scipy` and `sympy` (tested with Python 3.14). From the repository root:

```bash
# both certificates and the algebra of Lemma 3 (exact), then the numerical tests
python3 -B work/verify.py

# the commutator identity again, over the rationals in a different algebra
python3 -B work/search/exact_identity.py
```

Each takes a few seconds. `verify.py` ends with `all checks passed`, and `exact_identity.py` with `IDENTITY HOLDS EXACTLY`.

## Files

```text
work/
├── proof.pdf, proof.tex      the full proof
├── verify.py                 exact checks and numerical tests
├── search/                   how the proof was found (not needed to check it)
│   ├── words.py, solve.py    search for sum-of-squares identities
│   ├── exact_identity.py     exact check of the identity that was found
│   ├── graph_search.py       smaller search, without derivatives of V
│   └── best_constant.py      linear program for the best constant from Theorem 2
└── conjecture/               notes and tests for a stronger inequality (not used by the proof)
```

## Limits and an open question

- **This method is nearly used up.** Numerically, Theorem 2 alone cannot give less than about $6.584 L_{\mathrm{cl}}$.
- **A stronger inequality would give more.** Write $L(\alpha)=\sum_j\bigl[\alpha/\kappa_j-\ln(1+\alpha/\kappa_j)\bigr]$ and $R=\alpha L'-\frac32L$. Theorem 2 says that $R'\ge0$. The conjecture is $\alpha R'\ge\frac12R$, which would lower the bound to about $6.02 L_{\mathrm{cl}}$. A numerical search over 780 radial potentials found no counterexample, but there is no proof. See the [notes](work/conjecture/notes.md).

## References

- E. H. Lieb, *Bounds on the eigenvalues of the Laplace and Schroedinger operators*, Bull. Amer. Math. Soc. **82** (1976), 751–753. [doi:10.1090/S0002-9904-1976-14149-3](https://doi.org/10.1090/S0002-9904-1976-14149-3)
- R. L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems*, 2020. [arXiv:2007.09326](https://arxiv.org/abs/2007.09326)
- L. Schimmer, *The state of the Lieb–Thirring conjecture*, 2022. [arXiv:2203.06051](https://arxiv.org/abs/2203.06051)

---

© 2026 Lucian Jasper Domeisen. All rights reserved.
