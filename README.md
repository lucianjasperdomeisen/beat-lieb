# A smaller constant in the CLR bound in three dimensions

**Author:** Lucian Jasper Domeisen

**DOI:** [10.5281/zenodo.25528419](https://doi.org/10.5281/zenodo.25528419)

**Lean proof of the first paper on Palomar:** [PALOMAR-2026-12-23-000120](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000120)

The Cwikel–Lieb–Rozenblum (CLR) bound controls the number $N(V)$ of negative eigenvalues of the Schrödinger operator $-\Delta-V$ on $\mathbb R^3$:

```math
N(V)\le C\int_{\mathbb R^3}V_+^{3/2}\,dx .
```

The proofs are AI-assisted (Claude Opus 5.6 and ChatGPT Astra 6.3).

The best constant in the literature is still the one Lieb found in 1976, as far as a search on 22 December 2026 could tell. This repository contains two papers with smaller constants, and Lean 4 proofs of both bounds. The second paper builds on the first.

| Constant in three dimensions | $C$ | $C/L_{\mathrm{cl}}$ |
| :--- | :--- | :--- |
| Lieb 1976 | 0.115622 | 6.84686 |
| First paper, short certificate (can be checked by hand) | 444925/(1259712π) ≈ 0.112426 | 6.65758 |
| First paper, long certificate (exact computer check) | 0.111193 | 6.58458 |
| **Second paper** (exact computer check) | 10551/(40000π) ≈ **0.083962** | **4.97204** |
| No constant below this can hold (Sobolev) | 0.077997 | 4.61880 |

Here $L_{\mathrm{cl}}=1/(6\pi^2)$ is the semiclassical constant. Of the distance between Lieb's constant and the Sobolev limit, 84% is gone.

- **Second paper, constant 0.084:** [proof3.pdf](work/round2/proof3.pdf) (8 pages, [LaTeX source](work/round2/proof3.tex)). Lean: [the formal statement](work/lean/Challenge2.lean) and a [report on what is checked](work/lean/ROUND2.md)
- **First paper, constant 0.1112:** [proof.pdf](work/proof.pdf) (10 pages, [LaTeX source](work/proof.tex)). Lean: [the formal statement](work/lean/BeatLieb/Theorem1.lean) and a [report on what it covers and what you still have to trust](work/lean/TRUST_REPORT.md)

> **Status (23 December 2026).** The bound (Theorem 1 of each paper) is fully checked in Lean with all three constants. The papers have not been refereed, and no human expert has read them yet. Comments and corrections are welcome as [issues](https://github.com/lucianjasperdomeisen/beat-lieb/issues).

## The idea

For $V\ge0$ let $\kappa_j$ be the eigenvalues of $-\Delta u=\kappa Vu$. Then $N(V)$ is at most the number of $\kappa_j$ below 1.

### First paper: 0.1112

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

is at least 1 on $(0,1]$ and never negative, so $N(V)\le\sum_j\Psi(\kappa_j)$. That sum is a positive multiple of $P(36)$ minus positive multiples of $P'(36)$ and $P'(4)$. By step 1 the derivatives can be dropped and $P(36)$ is bounded by its limit, which gives $C=444925/(1259712\pi)$. The long certificate does the same with more terms. This is nearly all that the method can give: numerically, Theorem 2 alone does not get below about $6.584 L_{\mathrm{cl}}$.

### Second paper: 0.084

**3. Two stronger inequalities.** Let

```math
R(\alpha)=\sum_j\rho\Bigl(\frac{\alpha}{\kappa_j}\Bigr),\qquad \rho(x)=\frac{x^2}{1+x}-\frac32\bigl(x-\ln(1+x)\bigr),\qquad \theta=\alpha\frac{d}{d\alpha}.
```

Step 1 is the same as $\theta R\ge0$. The second paper proves $p(\theta)R\ge0$ for two explicit polynomials $p$ of degree six. Each inequality follows from an algebraic identity that writes the left side as a sum of squares of words in resolvents and derivatives, plus terms that integrate to zero. The identities were found by semidefinite programming. They have rational coefficients and are checked in exact arithmetic.

**4. A better certificate.** With eight terms of this kind there is an explicit function $\Phi$ that is at least 1 on $(0,1]$ and never negative, and

```math
N(V)\le\sum_j\Phi(\kappa_j)=A\,P(17^2)-\sum_{i=1}^{8}c_i\,\bigl(p_{(i)}(\theta)R\bigr)(\alpha_i)\le\frac{A}{4\pi}\int V^{3/2},\qquad A=1.0551,\quad c_i>0 .
```

## What Lean checks

The second paper:

```lean
theorem BeatLieb.V2.theorem1 (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (10551 / (40000 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ))
```

The first paper:

```lean
theorem BeatLieb.theorem1 (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞)
      ≤ ENNReal.ofReal (444925 / (1259712 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ))
```

`N V` is the largest dimension of a space of test functions on which $\int|\nabla u|^2<\int Vu^2$, as in the papers. `BeatLieb.theorem1'` is the same statement with the constant 0.1112. There is no `sorry`, no added axiom, and none of the facts that the papers cite from the literature is assumed.

| | Checked in Lean | Only on paper |
| :--- | :--- | :--- |
| **Theorem 1** of both papers (the bound) | completely, with all three constants | |
| **Second paper, Theorem 2** (the inequalities for $R$) | the form Theorem 1 needs: averaged over short intervals of $\ln\alpha$, for $V=\varphi^2$ with $\varphi$ smooth and compactly supported | the inequalities at every $\alpha$ and for general $V\in L^{3/2}$ |
| **Second paper, certificates** | the same polynomials and identities, with matrices rounded again to shorter numbers | the published files `ineq_b8_*.json`, which `verify3.py` checks |
| **First paper, Theorem 2** (monotonicity) | the form Theorem 1 needs, for $V=\varphi^2$ with $\varphi$ smooth and compactly supported | general $V\in L^{3/2}$, and the formula for $P'$ |
| **First paper, commutator identity** (Lemma 3) | yes, with the paper's own algebra | |
| **Improvement on Lieb** | | Lieb's value is taken from the literature |

Many steps are proved in Lean by a different route than in the papers. The reports go through all steps of the [first](work/lean/TRUST_REPORT.md) and the [second](work/lean/ROUND2.md) paper.

## Run the checks

**Lean.** You need [elan](https://github.com/leanprover/elan) and several GB of disk space for Mathlib. From the repository root:

```bash
cd work/lean
lake exe cache get        # download the compiled Mathlib

lake build                # first paper, about 1 minute
lake env lean Audit.lean  # print the statement and its axioms

lake build Solution2      # second paper, about 7 minutes and 3 GB of memory
lake env lean Audit2.lean
```

Both `Audit` files must report `AXIOM CHECK PASSED`. On macOS, `zsh work/lean/check.sh` (first paper) and `zsh work/lean/check2.sh` (second paper) do all of this from scratch and also run a second, independent proof checker.

**Python, second paper.** The first command needs only Python 3, the second also `numpy`. Each takes less than a minute.

```bash
cd work/round2

# the certificates and the one-variable inequality, in exact arithmetic
python3 -B verify3.py certs/ineq_b8_1.json certs/ineq_b8_2.json certs/onevar_b8.json

# the same identities once more, on random matrices modulo primes
python3 -B matcheck3.py verify3.py certs/ineq_b8_1.json certs/ineq_b8_2.json
```

`verify3.py` ends with `ALL CHECKS PASSED` and the constant. `matcheck3.py` must print difference 0 (the last number) four times.

**Python, first paper.** You need Python 3 with `numpy`, `scipy` and `sympy`. From the repository root:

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
├── proof.pdf, proof.tex        first paper, in 25 numbered steps
├── verify.py                   first paper: exact checks and numerical tests
├── round2/                     second paper
│   ├── proof3.pdf, proof3.tex  the paper, in 16 numbered steps
│   ├── certs/                  the certificates
│   ├── verify3.py              exact check of the certificates
│   └── matcheck3.py            independent check of the identities (uses matcheck.py)
├── lean/                       Lean 4 proofs of Theorem 1 of both papers
│   ├── Challenge.lean          first paper: the statement alone, without the proof
│   ├── Challenge2.lean         second paper: the same
│   ├── TRUST_REPORT.md         first paper: what is checked, step by step
│   ├── ROUND2.md               second paper: the same
│   ├── NOTES.md                guide to the Lean files of the first paper
│   ├── BeatLieb/               the proofs (second paper: BeatLieb/V2/)
│   ├── tools/                  programs that write the Lean data files
│   ├── check.sh, check2.sh     the complete checks
│   └── formalization.yaml      sources and tools used (second paper: round2/)
├── search/                     how the first proof was found (not needed to check it)
└── conjecture/                 notes on a stronger inequality (not used by the proofs)
```

The programs that searched for the certificates of the second paper are not included. They are not needed to check it.

## What is left

The constant is now $4.972 L_{\mathrm{cl}}$, and nothing below $4.619 L_{\mathrm{cl}}$ is possible. Numerically, longer identities of the same kind seem to gain very little, so closing the rest of the gap probably needs a new idea.

## References

- E. H. Lieb, *Bounds on the eigenvalues of the Laplace and Schroedinger operators*, Bull. Amer. Math. Soc. **82** (1976), 751–753. [doi:10.1090/S0002-9904-1976-14149-3](https://doi.org/10.1090/S0002-9904-1976-14149-3)
- R. L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems*, 2020. [arXiv:2007.09326](https://arxiv.org/abs/2007.09326)
- L. Schimmer, *The state of the Lieb–Thirring conjecture*, 2022. [arXiv:2203.06051](https://arxiv.org/abs/2203.06051)

---

© 2026 Lucian Jasper Domeisen. Licensed under the [Apache License 2.0](LICENSE).
