# Round 2 in Lean: N(V) ≤ 10551/(40000π) ∫V₊^{3/2}

23 December 2026. AI-assisted, not refereed.
Version checked: `work/round2/proof3.tex` with SHA-256 `376183235ecea4c4553bea9a1137070eac118c7eab919cef4d62f947f7f4e6f4` (16 steps).

## Result

**Theorem 1 of `proof3.tex` is machine-checked completely:** C = 10551/(40000π) < 0.083963, that is less than 4.9721 L_cl. The check runs from the definition of N(V) to the final number. There is no gap (`sorry`) and no axiom of its own.

```lean
theorem theorem1 (V : ℝ³ → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (10551 / (40000 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ))
```

This is `BeatLieb.V2.theorem1` in `BeatLieb/V2/Final.lean` (`ℝ³` stands for `EuclideanSpace ℝ (Fin 3)`). `N V` and the assumptions are literally those of round 1, only the constant is new. What the symbols mean is explained in `TRUST_REPORT.md`.

**Not machine-checked:**

1. **Theorem 2 as it stands in the paper.** Lean proves p(θ)R ≥ 0 only in the form that Theorem 1 needs: for V = φ² with a real test function φ, and averaged over short intervals of ln α (`weak` in `WeakR.lean`).
2. **The text of the paper.** Lean checked the theorem, often by another route (see the table). The paper's own arguments were read while formalizing. No error and no gap was found, but reading is not a check.
3. **The published certificate files.** Lean uses the same polynomials, monomials, rows, identities, couplings and multipliers c_i. The matrices and the multipliers of the identities were rounded again and solved exactly, so that the numbers are short (75 and 70 bits instead of 260 digits; the matrix entries change by less than 5·10⁻¹⁰). Lean checks its own numbers. `certs/ineq_b8_*.json` are checked by `verify3.py` only.
4. **The comparison with Lieb's constant**, which comes from the literature.

## What you still have to trust

- **The statement above**, together with the definitions `Admissible` and `N` in `BeatLieb/Theorem1.lean`.
- **Lean and the definitions in Mathlib.** The axioms used are the three standard ones: `propext`, `Classical.choice`, `Quot.sound`.
- **Not the AI, not the Python programs, and not one single checker.** The programs in `tools/v2/` only write data. Every number is checked by Lean's kernel (`decide +kernel`, no `native_decide`), and the theorem with everything it depends on (63,766 declarations) was checked a second time by *nanoda*, an independent checker written in Rust.

## Step by step

| Step | Content | Status | Where, and what differs |
|---|---|---|---|
| 1 | differentiation term by term | Lean, other route | `One`, `Cnt`. θ^kρ = x·q_k(x/(1+x)) as in the paper, but only averages of R are differentiated |
| 2 | function of one variable | Lean, other route | `Tay`, `OneC`–`OneE`, `OneD`. Taylor's formula of order 8 in ln μ at 74 centres, with fractions. Not a copy of `verify3.py` |
| 3 | Theorem 2 implies Theorem 1 | Lean | `Cnt`, `CntR`, `Gen`, `Thm`, at energy E > 0 and then E → 0, as in round 1 |
| 4 | smooth V suffice for Theorem 2 | paper only | not needed. √V₊ is approximated in L³ directly in the count (`Gen`) |
| 5–7 | order of operators, trace class, cyclicity | Lean, other route | `Weight`, `Ring`, `KTr`, `Fou`, `Res`. An operator is a multiplication plus a kernel in momentum space. The trace is the integral over the diagonal, cyclicity is Fubini |
| 8, 10 | commutators with x_j, gauge identities | Lean, other route | `Gauge`, `TwG`. Invariance under translations in momentum space |
| 9 | the functional τ_E | Lean | `Word`, `Tw` |
| 11 | derivatives in α and E | Lean | `Jet`, `Dif`, `TwD` |
| 12 | E → 0 and E → ∞ | Lean, other route | `Lim`. Bounds for the kernels with explicit weights |
| 13 | formula for R | Lean | `Link`, `Ray` |
| 14 | Proposition 1 | Lean, weak form | `Crt`, `Weak`, `WeakR`. Integration against (S² − s²)⁷ and its derivatives instead of pointwise derivatives |
| 15 | two kinds of squares | Lean | `Sq`, `Idx`, `Form`, `Gram` |
| 16 | exact computation | Lean, own numbers | `Pk`, `Rpk`, `Psd`, `Sqz`, `Idn`, `Asm` (checker and its proof), `Dat*` (data), `CrtF` |

From round 1 the proof uses the resolvent, the formula of Lemma 2, the eigenvalues of the Birman–Schwinger operator and the bound S₀(a)/√a ≤ ∫V^{3/2}/(4π).

**How the exact computation works.** Every word gets a class number, and a word of class i gets the value 2^(100i). Then a linear combination of words is one integer. If its coefficients are small and the integer is zero, the combination is zero (`Rp.eq_zero`). The kernel evaluates 24 pieces of the sums of squares and 8 groups of identities this way (66,000 and 16,000 words), runs an integer Cholesky test for each of the 72 matrices, and checks a table of 15,027 words with their symmetries.

## Run it yourself

```bash
zsh work/lean/check2.sh
```

Run it from the repository root. It takes about 8 minutes on a MacBook Air (M2) and needs about 3 GB of memory. It copies the sources to `~/lean-builds/beat-lieb/check2`, searches for `sorry` and similar tricks, compiles everything, prints the statement and its axioms, and runs the independent checker. The last line must be `ALL CHECKS PASSED`.

`tools/v2/crt_data.py` and `tools/v2/one_data.py` write the data files again (half a minute, no extra packages). `check.sh` still checks round 1 alone.
