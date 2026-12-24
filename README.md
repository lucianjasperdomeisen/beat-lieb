# A smaller constant in the Cwikel–Lieb–Rozenblum (CLR) bound

**Author:** Lucian Jasper Domeisen

**DOI (first two papers):** [10.5281/zenodo.25528419](https://doi.org/10.5281/zenodo.25528419)

**Lean proofs on Palomar:** [PALOMAR-2026-12-23-000120](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000120) (first paper), [PALOMAR-2026-12-24-000147](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000147) (second paper)

The Cwikel–Lieb–Rozenblum (CLR) bound controls the number $N(V)$ of negative eigenvalues of the Schrödinger operator $-\Delta-V$ on $ℝ^d$ for $d\ge3$:

```math
N(V)\le C\int_{ℝ^d}V_+^{d/2}\,dx .
```

For $d=1$ and $d=2$ no such bound can hold, because there every attractive potential has a bound state, however weak.

The proofs are AI-assisted (Claude Opus 5.6 and ChatGPT Astra 6.3).

This repository contains five papers with smaller constants, each building on the ones before.

- The first two are about three dimensions.
- The third extends the three-dimensional bound to operator-valued potentials, and a bound in all dimensions $d\ge4$ follows as a corollary.
- The fourth is about three dimensions with an arbitrary magnetic field.
- The fifth is about four dimensions with an arbitrary magnetic field. Without a field it also gives a better constant in all dimensions $d\ge4$.

The main theorems of all five papers are also proved in Lean 4. For $d=3$ and $d=4$ the best bounds below are proved without any assumption. For $d\ge5$ the Lean proof assumes one published theorem, the sharp Lieb–Thirring inequality of Laptev and Weidl.

### Without a magnetic field

In three dimensions the best constant in the literature is still the one Lieb found in 1976, as far as a search on 23 December 2026 could tell.

| Constant in three dimensions | $C$ | $C/L_{\mathrm{cl}}$ |
| :--- | :--- | :--- |
| Lieb 1976 | 0.115622 | 6.84686 |
| First paper, short certificate (can be checked by hand) | 444925/(1259712π) ≈ 0.112426 | 6.65758 |
| First paper, long certificate (exact computer check) | 0.111193 | 6.58458 |
| **Second paper** (exact computer check) | 10551/(40000π) ≈ **0.083962** | **4.9721** |
| No constant below this can hold (Sobolev) | 0.077997 | 4.61880 |

Here $L_{\mathrm{cl}}=1/(6\pi^2)$ is the semiclassical constant. Of the distance between Lieb's constant and the Sobolev limit, 84% is gone.

In higher dimensions the constants are given in units of $L_{\mathrm{cl}}(d)=(4\pi)^{-d/2}/\Gamma(1+d/2)$:

| Constant in units of $L_{\mathrm{cl}}(d)$ | $d=3$ | 4 | 5 | 6 | 7 | 8 | 9 | $d\to\infty$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Best before, scalar $V$ | 6.84686 | 6.03398 | 5.88812 | 5.70334 | 5.60029 | 5.53645 | 5.49398 | 5.34282 |
| Best before, operator-valued $V$ | 7.51651 | 6.28319 | 5.88812 | 5.70334 | 5.60029 | 5.53645 | 5.49398 | 5.34282 |
| Third paper, both cases | **4.9721** | 4.9721 | 4.9721 | 4.9721 | 4.9721 | 4.9721 | 4.9721 | 4.9721 |
| **Fifth paper**, both cases | | **3.9530** | **3.9530** | **3.9530** | **3.9530** | **3.9530** | **3.9530** | **3.9530** |
| No constant below this can hold | 4.6188 | 3 | 2.2033 | 1.6667 | 1.4701 | 1.3605 | 1.2903 | 1 |

All values are rounded. The new constants are $31653\pi/20000=4.97204\ldots$, rounded up to 4.9721, and $197649938375553/(5\cdot10^{13})=3.952998\ldots$, rounded up to 3.9530. The older values are due to Lieb (scalar $V$, $d=3,4$) and to Carvalho Corso and Ried (all others). The last row is from Glaser, Grosse and Martin (for $d\le6$ it is the Sobolev bound). An unrefereed [preprint of 22 December 2026](https://zenodo.org/records/25523248) claims 6.757, 5.839 and 5.705 for scalar $V$ in $d=3,4,5$.

### With a magnetic field

Now $N_A(V)$ is the number of negative eigenvalues of $(-i\nabla-A)^2-V$. The bounds hold for every vector potential $A$ whose components are locally square integrable. The constant does not depend on $A$.

| Constant for every magnetic field, in units of $L_{\mathrm{cl}}(d)$ | $d=3$ | 4 | 5 | 6 | 7 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Best before, as far as we know (Lieb) | 6.84686 | 6.03398 | 5.96675 | 6.07490 | 6.24463 |
| **Fourth and fifth paper** | **5.0541** | **4.1251** | | | |
| No constant below this can hold | 4.6188 | 3 | 2.2033 | 1.6667 | 1.4701 |

In three dimensions this is $C=429/(1600\pi)\approx0.085347$ instead of 0.115622, and the factor is $5.05403\ldots$, rounded up to 5.0541. In four dimensions the factor is $16500113199971/(4\cdot10^{12})=4.12502\ldots$, rounded up to 4.1251. If $A$ has Hermitian $\nu\times\nu$ matrices as values, there is an extra factor $\nu$.

For $d\ge5$ there are results only for special smooth fields $B_{ij}=\partial_iA_j-\partial_jA_i$, and these are proved only on paper. If $B_{ij}=0$ for all $i,j\le4$, the constant 3.9530 without a field remains true. This includes every constant field in $d\ge7$, after a rotation. If $B_{ij}=0$ only for $i,j\le3$, then 4.9721 remains true. This includes every constant field in $d\ge5$.

### The papers

- **Fifth paper, four dimensions and $d\ge4$:** [proof6.pdf](work/dim4/proof6.pdf) (8 pages, [LaTeX source](work/dim4/proof6.tex)). Lean: [the formal statements](work/lean/ChallengeDim4.lean) and a [report on what is checked](work/lean/ROUND4.md)
- **Fourth paper, magnetic fields in three dimensions:** [proof5.pdf](work/magnetic/proof5.pdf) (10 pages, [LaTeX source](work/magnetic/proof5.tex)). Lean: [the formal statement](work/lean/ChallengeMagnetic.lean) and the [same report](work/lean/ROUND4.md)
- **Third paper, all dimensions:** [proof4.pdf](work/ndim/proof4.pdf) (15 pages, [LaTeX source](work/ndim/proof4.tex)). Lean: [the theorems](work/lean/BeatLieb/Nd/Theorem1.lean), [the definitions and the assumption](work/lean/BeatLieb/Nd/Stat.lean) and a [report on what is checked](work/lean/ROUND3.md)
- **Second paper, constant 0.084:** [proof3.pdf](work/round2/proof3.pdf) (8 pages, [LaTeX source](work/round2/proof3.tex)). Lean: [the formal statement](work/lean/Challenge2.lean) and a [report on what is checked](work/lean/ROUND2.md)
- **First paper, constant 0.1112:** [proof.pdf](work/proof.pdf) (10 pages, [LaTeX source](work/proof.tex)). Lean: [the formal statement](work/lean/BeatLieb/Theorem1.lean) and a [report on what it covers and what you still have to trust](work/lean/TRUST_REPORT.md)

> **Status (24 December 2026).** The bounds of the first two papers (Theorem 1 of each) are fully checked in Lean with all three constants. Theorems 1 and 2 of the third paper are checked too, for $d\ge4$ under the assumption of the inequality of Laptev and Weidl. Theorem 1 of the fourth paper and Theorems 1 and 2 of the fifth paper are checked as well, and only Theorem 2 of the fifth paper needs this assumption, for $d\ge5$. The other theorems on special magnetic fields are proved only on paper. Claude reviewed the fourth and fifth paper step by step. The papers have not been refereed, and no human expert has read them yet. Comments and corrections are welcome as [issues](https://github.com/lucianjasperdomeisen/beat-lieb/issues).

## The idea

For $V\ge0$ on $ℝ^3$ let $\kappa_j$ be the eigenvalues of $-\Delta u=\kappa Vu$. Then $N(V)$ is at most the number of $\kappa_j$ below 1.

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

### Third paper: all dimensions

The core is a theorem in three dimensions, for matrix-valued potentials (Theorem 2 of the paper, idea 5). All dimensions $d\ge4$ follow from it and a published inequality (idea 6). The scalar bound of the second paper would not be enough, because the lifting turns even a scalar $V$ into an operator-valued potential on $ℝ^3$. The constant is the same in every dimension because it is the three-dimensional one carried up. It is not optimized for each $d$. The fifth paper improves it for $d\ge4$.

**5. Matrices in three dimensions.** The proof of the second paper still works if $V(x)$ is a nonnegative symmetric matrix and $V^{3/2}$ is replaced by its trace, with the same constant for matrices of every size. The identities stay the same, because they never exchange the values of $V$ at two different points. The upper bound for $P$ now uses Hölder's inequality for traces, as in the work of Frank, Lieb and Seiringer, instead of Jensen's inequality.

**6. Lifting.** Following Laptev and Weidl, write $x=(y,z)$ with $y\in ℝ^3$ and $z\in ℝ^{d-3}$. For every $y$ the negative part of $-\Delta_z-V(y,z)$ is an operator, and together these operators are an operator-valued potential on $ℝ^3$. The sharp Lieb–Thirring inequality with exponent $3/2$ controls its trace, and the constants multiply to

```math
C=\frac{31653\,\pi}{20000}\,L_{\mathrm{cl}}(d)<4.9721\,L_{\mathrm{cl}}(d)\qquad\text{for all }d\ge3 .
```

### Fourth paper: magnetic fields in three dimensions

**7. Comparing sums instead of numbers.** The proof of the second paper uses dilations and $\partial_i\partial_j=\partial_j\partial_i$, and both fail with a field. The inequality $N_A(V)\le N_0(V)$ is false in general. But the diamagnetic inequality and an argument of Rozenblum show that a field can only lower the sums $\sum_je^{-s\kappa_j}$. So with the eigenvalues $\kappa_j$ without a field

```math
N_A(V)\le\sum_je^{\frac32(1-\kappa_j)}\le\frac{429}{1600\pi}\int V^{3/2} .
```

The second inequality is proved with the method of the second paper, with two new polynomials $p$ of degree six. The constant is only 1.7% larger than without a field.

### Fifth paper: four dimensions

**8. A simpler formula.** In four dimensions the commutators give

```math
\frac12\int_0^\infty\sum_{j=1}^4\bigl\lVert[\partial_j,(-\Delta+\alpha V+E)^{-1}]\bigr\rVert_{\mathrm{HS}}^2\,dE
=L_{\mathrm{cl}}(4)\,\alpha^2\int V^2-\sum_jg\Bigl(\frac\alpha{\kappa_j}\Bigr)=:R_4(\alpha),
\qquad g(x)=1+x-\frac1{1+x}-2\ln(1+x).
```

So $\int V^2$ appears by itself, and no separate upper bound such as the one for $P$ is needed. The paper proves $q(\theta)R_4\ge0$ for four polynomials $q$ of degree five, again with sums of squares that are checked in exact arithmetic. Two of them bound $\sum_je^{2(1-\kappa_j)}$, which gives 4.1251 for every magnetic field as in idea 7. The other two bound the number of $\kappa_j\le1$ itself, which gives 3.9530 without a field, also for matrix-valued $V$. Lifting from $ℝ^4$ instead of $ℝ^3$, as in idea 6, carries 3.9530 to all $d\ge4$.

## What Lean checks

The fifth paper, for scalar $V$ without a magnetic field (`theorem2_op` and `theorem2_op_complex` are the versions for operator-valued $V$):

```lean
theorem BeatLieb.Dim4.theorem2 (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidl 2 (d - 4))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume) :
    (NA (ν := ν) (fun _ _ => 0) V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (197649938375553 / 50000000000000 * Lcl 0 d) * ∫ x, max (V x) 0 ^ (d / 2 : ℝ))
```

The hypothesis `LaptevWeidl 2 (d - 4)` is the inequality of Laptev and Weidl with exponent 2 in dimension $d-4$. It is needed only for $d\ge5$. For $\nu=1$ this is the statement in the paper.

The fourth paper (`BeatLieb.Dim4.theorem1` is the same for $d=4$):

```lean
theorem BeatLieb.Mag.theorem1_mag3 {ν : ℕ}
    (A : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin ν) (Fin ν) ℂ) (hA : IsPotential A)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (NA A V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (429 / (1600 * π)) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ))
```

`IsPotential A` says that the components of $A$ are Hermitian matrices with locally square integrable entries. No theorem from the literature is assumed.

The third paper, for scalar $V$ (`theorem1b` is the version for operator-valued $V$):

```lean
theorem BeatLieb.V2.Nd.theorem1a (hd : 3 ≤ d) (hLW : 4 ≤ d → LaptevWeidl (d - 3))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (beta * Lcl 0 d * ∫ x, max (V x) 0 ^ (d / 2 : ℝ))
```

Here `beta` is $31653\pi/20000$ and `Lcl 0 d` is $L_{\mathrm{cl}}(d)$. The hypothesis `LaptevWeidl (d - 3)` is the inequality of Laptev and Weidl with exponent $3/2$ in dimension $d-3$. It is needed only for $d\ge4$.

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

`N V` is the largest dimension of a space of test functions on which $\int|\nabla u|^2<\int Vu^2$, as in the papers. `NA A V` is the same with $\nabla-iA$ and complex functions. `BeatLieb.theorem1'` is the same statement with the constant 0.1112. There is no `sorry` and no added axiom. Apart from `LaptevWeidl`, none of the facts that the papers cite from the literature is assumed.

| | Checked in Lean | Only on paper |
| :--- | :--- | :--- |
| **First and second paper, Theorem 1** (the bound) | completely, with all three constants | |
| **Second paper, Theorem 2** (the inequalities for $R$) | the form Theorem 1 needs: averaged over short intervals of $\ln\alpha$, for $V=\varphi^2$ with $\varphi$ smooth and compactly supported | the inequalities at every $\alpha$ and for general $V\in L^{3/2}$ |
| **Second paper, certificates** | the same polynomials and identities, with matrices rounded again to shorter numbers | the published files `ineq_b8_*.json`, which `verify3.py` checks |
| **First paper, Theorem 2** (monotonicity) | the form Theorem 1 needs, for $V=\varphi^2$ with $\varphi$ smooth and compactly supported | general $V\in L^{3/2}$, and the formula for $P'$ |
| **First paper, commutator identity** (Lemma 3) | yes, with the paper's own algebra | |
| **Third paper, Theorems 1 and 2** (the bounds) | completely for $d=3$, and for $d\ge4$ everything except the inequality of Laptev and Weidl | the inequality of Laptev and Weidl, and the min–max argument that gives the form assumed in Lean |
| **Third paper, Theorem 3** (the inequalities for matrices) | the form Theorem 2 needs: for $V=\varphi^2$ with a smooth, compactly supported matrix function $\varphi$, and part (c) averaged over short intervals of $\ln\alpha$ | part (c) at every $\alpha$, and $V$ without a smooth square root |
| **Fourth paper, Theorem 1** (every magnetic field, $d=3$) | completely | |
| **Fifth paper, Theorem 1** (every magnetic field, $d=4$) | completely | |
| **Fifth paper, Theorem 2** (no field, $d\ge4$) | completely for $d=4$, and for $d\ge5$ everything except the inequality of Laptev and Weidl | the inequality of Laptev and Weidl, and the min–max argument as above |
| **Fourth paper, Theorem 2, and fifth paper, Theorem 4** (exponential sums, the inequalities for $R$ and $R_4$, the formula for $R_4$) | the form the main theorems need: for $V=\varphi^2$ with $\varphi$ smooth and compactly supported, and averaged over short intervals of $\ln\alpha$ | the statements as they stand, and the published certificate files, which `verify5.py` and `verify6.py` check |
| **Theorem 3 of the fourth and of the fifth paper** (special magnetic fields in higher dimensions) | | completely |
| **Improvement on earlier constants** | | the earlier values are taken from the literature |

Many steps are proved in Lean by a different route than in the papers. The reports go through all steps of the [first](work/lean/TRUST_REPORT.md), the [second](work/lean/ROUND2.md), the [third](work/lean/ROUND3.md) and the [fourth and fifth](work/lean/ROUND4.md) paper.

## Run the checks

**Lean.** You need [elan](https://github.com/leanprover/elan) and several GB of disk space for Mathlib. From the repository root:

```bash
cd work/lean
lake exe cache get        # download the compiled Mathlib

lake build                # first paper, about 1 minute
lake env lean Audit.lean  # print the statement and its axioms

lake build Solution2      # second paper, about 7 minutes and 3 GB of memory
lake env lean Audit2.lean

lake build BeatLieb.Nd.Theorem1  # third paper, about 5 minutes and 3 GB of memory
lake env lean Audit3.lean

# fourth and fifth paper, about 10 minutes and 3 GB of memory
lake build BeatLieb.Mag.Thm3 BeatLieb.Mag.Sanity BeatLieb.Dim4
lake env lean Audit4.lean
```

All four `Audit` files must report `AXIOM CHECK PASSED`. On macOS, `zsh work/lean/check.sh` (first paper), `zsh work/lean/check2.sh` (second paper), `zsh work/lean/check3.sh` (third paper) and `zsh work/lean/check4.sh` (fourth and fifth paper) do all of this from scratch and also run a second, independent proof checker.

**Python, fourth and fifth paper.** The two `verify` programs need only Python 3, the tests also `numpy`. Each takes less than a minute.

```bash
# in exact arithmetic: the certificates, the inequalities of one variable
# and the constants
python3 -B work/magnetic/verify5.py
python3 -B work/dim4/verify6.py

# numerical tests with magnetic fields
python3 -B work/magnetic/test_mag.py
python3 -B work/dim4/test_dim4.py

# the computations of both papers once more, with other methods
# (needs numpy, python-flint and a C++ compiler, about 2 minutes)
sh work/dim4/review/review.sh python3
```

The `verify` programs end with `ALL CHECKS PASSED` and the constant, and `review.sh` with `REVIEW: ALL CHECKS FINISHED`. The numerical tests are sanity checks and not part of the proof.

**Python, third paper.** The first command needs only Python 3, the others also `numpy`. Each takes less than a minute.

```bash
cd work/ndim

# in exact arithmetic: the constants, the identity in Step 23
# and the certificates of the second paper
python3 -B verify4.py

# numerical tests with matrix-valued potentials
python3 -B test_spin.py
python3 -B test_order4.py
python3 -B test_matrix.py
```

`verify4.py` ends with `ALL CHECKS PASSED`. The numerical tests are sanity checks and not part of the proof.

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
├── ndim/                       third paper
│   ├── proof4.pdf, proof4.tex  the paper, in 25 numbered steps
│   ├── verify4.py              exact check (uses verify3.py and the certificates in round2/)
│   └── test_*.py               numerical tests with matrix-valued potentials
├── magnetic/                   fourth paper
│   ├── proof5.pdf, proof5.tex  the paper, in 11 numbered steps
│   ├── certs/                  the certificates
│   ├── verify5.py              exact check (uses verify3.py in round2/)
│   └── test_mag.py             numerical tests with magnetic fields
├── dim4/                       fifth paper
│   ├── proof6.pdf, proof6.tex  the paper, in 14 numbered steps
│   ├── certs/                  the certificates
│   ├── verify6.py              exact check (uses verify3.py in round2/)
│   ├── test_dim4.py            numerical tests
│   └── review/                 second check of the fourth and fifth paper, with other methods
├── lean/                       Lean 4 proofs of the main theorems of all five papers
│   ├── Challenge.lean          first paper: the statement alone, without the proof
│   ├── Challenge2.lean         second paper: the same
│   ├── ChallengeMagnetic.lean  fourth paper: the same
│   ├── ChallengeDim4.lean      fifth paper: the same
│   ├── TRUST_REPORT.md         first paper: what is checked, step by step
│   ├── ROUND2.md, ROUND3.md    second and third paper: the same
│   ├── ROUND4.md               fourth and fifth paper: the same
│   ├── NOTES.md                guide to the Lean files of the first paper
│   ├── BeatLieb/               the proofs (second paper: V2/, third: Nd/, fourth: Mag/, fifth: D4/)
│   ├── tools/                  programs that write the Lean data files
│   ├── check*.sh               the complete checks (check4.sh: fourth and fifth paper)
│   └── formalization.yaml      sources and tools used (later papers: round2/, magnetic/, dim4/)
├── search/                     how the first proof was found (not needed to check it)
└── conjecture/                 notes on a stronger inequality (not used by the proofs)
```

The programs that searched for the certificates of the second, fourth and fifth paper are not included. They are not needed to check them.

## What is left

Without a field, the constant in three dimensions is now $4.9721 L_{\mathrm{cl}}$, and nothing below $4.6188 L_{\mathrm{cl}}$ is possible. Numerically, longer identities of the same kind seem to gain very little, so closing the rest of the gap probably needs a new idea. In four dimensions the constant is $3.9530 L_{\mathrm{cl}}$, and the limit is $3 L_{\mathrm{cl}}$. For $d\ge5$ the gap is wider, because the four-dimensional constant is only carried over.

With a magnetic field, the constants are $5.0541 L_{\mathrm{cl}}$ for $d=3$ and $4.1251 L_{\mathrm{cl}}$ for $d=4$. The comparison of sums cannot give less than about $4.67 L_{\mathrm{cl}}$ and $3.69 L_{\mathrm{cl}}$ (numerical values). For arbitrary fields in $d\ge5$ Lieb's constants are still the best ones we know. Matrix-valued potentials together with a magnetic field are open too.

## References

- E. H. Lieb, *Bounds on the eigenvalues of the Laplace and Schroedinger operators*, Bull. Amer. Math. Soc. **82** (1976), 751–753. [doi:10.1090/S0002-9904-1976-14149-3](https://doi.org/10.1090/S0002-9904-1976-14149-3)
- E. H. Lieb, *The number of bound states of one-body Schroedinger operators and the Weyl problem*, Proc. Sympos. Pure Math. **36** (1980), 241–252
- V. Glaser, H. Grosse and A. Martin, *Bounds on the number of eigenvalues of the Schrödinger operator*, Comm. Math. Phys. **59** (1978), 197–212
- A. Laptev and T. Weidl, *Sharp Lieb–Thirring inequalities in high dimensions*, Acta Math. **184** (2000), 87–111. [arXiv:math-ph/9903007](https://arxiv.org/abs/math-ph/9903007)
- G. V. Rozenblum, *Domination of semigroups and estimates for eigenvalues*, St. Petersburg Math. J. **12** (2001), 831–845
- R. L. Frank, E. H. Lieb and R. Seiringer, *Number of bound states of Schrödinger operators with matrix-valued potentials*, Lett. Math. Phys. **82** (2007), 107–116. [arXiv:0710.1877](https://arxiv.org/abs/0710.1877)
- R. L. Frank, *Remarks on eigenvalue estimates and semigroup domination*, Contemp. Math. **500** (2009), 63–86. [arXiv:0903.0561](https://arxiv.org/abs/0903.0561)
- T. Carvalho Corso and T. Ried, *On a variational problem related to the Cwikel–Lieb–Rozenblum and Lieb–Thirring inequalities*, Comm. Math. Phys. **406** (2025), article 50. [arXiv:2403.04347](https://arxiv.org/abs/2403.04347)
- R. L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems*, 2020. [arXiv:2007.09326](https://arxiv.org/abs/2007.09326)
- L. Schimmer, *The state of the Lieb–Thirring conjecture*, 2022. [arXiv:2203.06051](https://arxiv.org/abs/2203.06051)

---

© 2026 Lucian Jasper Domeisen. Licensed under the [Apache License 2.0](LICENSE).
