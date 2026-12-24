# Second check of `proof5.tex` and `proof6.tex`

Programs written for the review on 2026-12-24. They share no code with `verify3.py`, `verify5.py` and `verify6.py` and use other methods.

```bash
sh review.sh PYTHON
```

`PYTHON` needs numpy and python-flint, and a C++ compiler is needed too. One process, about 2 minutes on a MacBook Air (M2). The output of the last run is in `review.log`, its last line is `REVIEW: ALL CHECKS FINISHED`.

| Program | What it checks | Kind |
|---|---|---|
| `ffprep.py`, `ff.cpp` | The identity q(Θ)r = Q + Σλ𝒢 + Ωf for all six certificates. A random symmetric matrix replaces u and random diagonal matrices replace P_j, all numbers modulo a prime. Squares are matrix products, gauge terms are a derivation, Θ is the derivative along a flow. No word is expanded or sorted. The projections onto the tensor types are built from their description. Every row vanishes for V = 0 | exact modulo two primes, so wrong only with probability about 10⁻⁷ |
| `control.py` | Five damaged versions of a certificate (one digit in q, in a matrix, in a gauge factor, in a row, a wrong trace part) are rejected | test of the test |
| `cond.py` | Conditions (iii) to (v): orders, admissible words, form of the gauge and Euler terms, all matrices positive definite. Prints the polynomials to compare with the papers | exact, ball arithmetic (FLINT) |
| `onevar.py` | The three inequalities of one variable (Φ₀, Φ and Ψ) for all κ > 0 and the constants β₄, β₀ and 429/(1600π) | exact, ball arithmetic |
| `op4.py`, `oprun.py`, `op.cpp` | The analysis in d = 4 on one model with real operators: ½∫F dE from its definition and from the formula of Steps 10–12, and q_i(θ)R₄ from this formula and from the squares of the certificates | floating point, relative differences below 3·10⁻⁵ |
