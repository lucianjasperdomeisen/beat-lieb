# All dimensions d ≥ 3 in Lean: N(V) ≤ β L_cl(d) ∫ tr V^{d/2}, β = 31653π/20000

24 December 2026. AI-assisted, not refereed.
Version checked: `work/ndim/proof4.tex` with SHA-256 `095bc1857f90abd5b61bdcc2ecdeaec58d80f346f1b00fad2909ac1b3e08315d` (25 steps).

## Result

**Theorems 1 and 2 of `proof4.tex` are machine-checked, with one assumption for d ≥ 4:** the sharp Lieb–Thirring inequality of Laptev and Weidl, (C1) in the paper. For d = 3 nothing is assumed. There is no gap (`sorry`) and no axiom of its own.

| Paper | Lean (`BeatLieb/Nd/Theorem1.lean`) | Assumes |
|---|---|---|
| Theorem 1(a), scalar V, V₊ ∈ L^{d/2}, V₋ ∈ L¹_loc | `theorem1a` | (C1) in dimension d−3 if d ≥ 4 |
| Theorem 1(b), operator-valued V | `theorem1b` | (C1) in dimension d−3 if d ≥ 4 |
| Theorem 1 for d = 3, constant 10551/(40000π) | `theorem1a_three`, `theorem1b_three` | nothing |
| Theorem 2, 0 ≤ V ∈ C_c^∞(ℝ³; Sym_ν) | `theorem2` | nothing |
| 4.97204 < β < 4.97205 | `beta_bounds` | nothing |

```lean
theorem theorem1b (hd : 3 ≤ d) (hLW : 4 ≤ d → LaptevWeidl (d - 3))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [SeparableSpace G] (V : ℝ^d → G →L[ℝ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => ⟪f, V x g⟫_ℝ) volume) :
    (NOp V : ℝ≥0∞) ≤ ENNReal.ofReal (beta * Lcl 0 d) * ∫⁻ x, trp (d / 2) (V x)
```

**The assumption.** `LaptevWeidl k` in `BeatLieb/Nd/Stat.lean` is a definition, not an axiom, and it is visible in the statement of `theorem1a` and `theorem1b`. It says tr(−Δ−U)₋^{3/2} ≤ L_cl(3/2,k) ∫ tr U^{(3+k)/2} for matrix-valued 0 ≤ U ∈ C_c^∞(ℝ^k), written for finite orthonormal families of test functions: if the form of −Δ−U is diagonal on φ₁, …, φₙ with entries −eᵢ ≤ 0, then ∑ eᵢ^{3/2} is at most the right side. By the min–max principle this follows from Theorem 3.1 of Laptev and Weidl. That last sentence is not machine-checked.

**Not machine-checked:**

1. (C1) and its translation into finite families, see above.
2. **Theorem 3 as it stands in the paper.** As in round 2, Lean proves p(θ)R ≥ 0 only in the form that is needed: V = φ² with a smooth symmetric matrix function φ, averaged over short intervals of ln α (`weak` in `WeakR.lean`).
3. The remarks (complex spaces, moments of the eigenvalues, the numerical examples) and the table of other bounds.
4. The text of the paper. Lean often takes another route, see below.

## What you still have to trust

- **The statements** in `Nd/Theorem1.lean` and the definitions in `Nd/Stat.lean` (about 100 lines, only notions of Mathlib): `Lcl`, `N`, `NOp`, `trp`, `LaptevWeidl`. `trp p A` is a supremum over finite orthonormal families. `trp_eq` in `Nd/Tr.lean` proves that it is ∑ λᵢ^p if there is an orthonormal basis of eigenvectors, as for every compact A ≥ 0.
- **Lean and the definitions in Mathlib.** The axioms used are the three standard ones: `propext`, `Classical.choice`, `Quot.sound`. The theorems with everything they depend on (67,858 declarations) were checked a second time by *nanoda*, an independent checker written in Rust.

`theorem1b` does not ask that V(x) is compact or that the integral is finite. If the integral is infinite, the bound says nothing.

## Step by step

| Step | Content | Status | Where (`BeatLieb/Nd/`), and what differs |
|---|---|---|---|
| 1 | smooth matrix-valued V suffice | Lean | `GenV`, `FinS`, `FinO`, `FinP`, `Tr`. S = √V is approximated in L^d. Operators are compressed to finitely many basis vectors |
| 2, 3 | splitting off three variables | Lean, other route | `Spl`, `Tens`, `Onb`, `Lift`, `LW`, `BdAll`. The functions u are approximated by finite sums ∑ C_l(y) φ_l(z) with orthonormal φ_l. So W(y) is a matrix, and no unbounded operator occurs |
| 4 | Birman–Schwinger bound | Lean | `Bir`, `Ops` |
| 5 | Theorem 3 implies Theorem 2 | Lean, other route | `CntR`, `Smooth3`, `Thm3`. The function of one variable is that of round 2 |
| 6–8 | operators of finite order, trace, commutators | Lean, other route | `Mat`, `Ring`, `Reso`, `Gauge`. Matrices over the ring of kernels in momentum space of round 2 |
| 9–14 | L, R and the formula for R | Lean, other route | `Ops`, `Upp`, `Link` |
| 15–17, 23, 24 | bound for P | Lean, other route | `Upp`. No semigroups: P is nondecreasing, and the resolvent kernel is compared with the free one along the eigenvectors of V(x) |
| 18–20 | words, gauge identities, derivatives, limits | Lean | `Word`, `TwG`, `Jet`, `Dif`, `TwD`, `Lim` |
| 21 | Proposition 2 (certificates) | Lean, weak form | `Crt`, `Weak`, `WeakR` |
| 22 | squares | Lean | `Sq`, `Form`, `Gram` |
| 25 | exact computation | Lean, own numbers | the certificates of round 2 and their checker, unchanged (`V2/CrtF.lean`) |

The 39 new files have 9,300 lines. They import files of rounds 1 and 2, and none of those was changed.

## Run it yourself

```bash
zsh work/lean/check3.sh
```

Run it from the repository root. It takes about 9 minutes on a MacBook Air (M2) and needs about 3 GB of memory. It copies the sources to `~/lean-builds/beat-lieb/check3`, searches for `sorry` and similar tricks, compiles everything, prints the statements and their axioms, and runs *nanoda*. The last line must be `ALL CHECKS PASSED`.
