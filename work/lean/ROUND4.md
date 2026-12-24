# Magnetic fields in d = 3 and d = 4, and all d ≥ 4 without a field, in Lean

24 December 2026. AI-assisted, not refereed.
Versions checked:

- `work/magnetic/proof5.tex` with SHA-256 `370c6f79aa6d4bf234ebcde40e3781b5be6d554bc049fc703ab0af919a377a31` (11 steps)
- `work/dim4/proof6.tex` with SHA-256 `44eab1fe1df86dddebb3a8522899c62d7c961c6c8513adeaf83f9342de5415de` (14 steps)

## Result

**The main theorems of both papers are machine-checked from start to end.** There is no gap (`sorry`) and no axiom of its own. Only for d ≥ 5 there is an assumption: the sharp Lieb–Thirring inequality of Laptev and Weidl for the exponent 2.

| Paper | Lean | Assumes |
|---|---|---|
| `proof5`, Theorem 1: d = 3, every field A ∈ L²_loc, N_A(V) ≤ ν·429/(1600π) ∫V₊^{3/2} | `BeatLieb.Mag.theorem1_mag3` | nothing |
| `proof6`, Theorem 1: d = 4, every field A ∈ L²_loc, N_A(V) ≤ ν·β₄/(32π²) ∫V₊² | `BeatLieb.Dim4.theorem1` | nothing |
| `proof6`, Theorem 2: d ≥ 4, no field, scalar V, N(V) ≤ β₀ L_cl(d) ∫V₊^{d/2} | `BeatLieb.Dim4.theorem2` | nothing for d = 4, Laptev–Weidl in dimension d−4 for d ≥ 5 |
| the same for V(x) ≥ 0 with operators on a real Hilbert space as values | `BeatLieb.Dim4.theorem2_op` | as above |
| the same for a complex Hilbert space | `BeatLieb.Dim4.theorem2_op_complex` | as above |

Here β₄ = 16500113199971/(4·10¹²) = 4.12502…, β₀ = 197649938375553/(5·10¹³) = 3.95299…, L_cl(d) = (4π)^{−d/2}/Γ(1+d/2).

```lean
theorem theorem1_mag3 {ν : ℕ}
    (A : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin ν) (Fin ν) ℂ) (hA : IsPotential A)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (NA A V : ℝ≥0∞) ≤ ENNReal.ofReal (ν * (429 / (1600 * π)) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ))
```

**The assumption for d ≥ 5.** `LaptevWeidl 2 (d-4)` is a definition, not an axiom, and it is visible in the statements. It says tr(−Δ−U)₋² ≤ L_cl(2,k) ∫ tr U^{2+k/2} for matrix-valued 0 ≤ U ∈ C_c^∞(ℝ^k), k = d−4, written for finite orthonormal families of test functions: if the form of −Δ−U is diagonal on φ₁, …, φₙ with entries −eᵢ ≤ 0, then ∑ eᵢ² is at most the right side. By the min–max principle this follows from Theorem 3.1 of Laptev and Weidl. That last sentence is not machine-checked.

**Not machine-checked:**

1. The inequality of Laptev and Weidl and its translation into finite families, see above. It is used only for d ≥ 5.
2. **Theorem 3 of both papers and the corollary of `proof5`** (special fields in higher dimensions, constant fields). They are proved only on paper.
3. **Theorem 2 of `proof5` and Theorem 4 of `proof6` as they stand** (exponential sums, the inequalities q(θ)R ≥ 0, the formula for R₄). Lean proves them in the form that the main theorems need: V = φ² with smooth φ, eigenvalues at an energy E > 0 and then E → 0, the inequalities averaged over short intervals of ln α, and in the formula for R₄ only "≤" for the factor of α².
4. That N_A(V), defined as the largest dimension of a space on which the form is negative, is the number of negative eigenvalues.
5. The published certificate files themselves. Lean uses the same polynomials, monomials, rows and identities, but matrices and multipliers that were rounded again to shorter numbers. The files are checked by `verify5.py` and `verify6.py`.
6. The remarks, the comparisons with other constants, and the text of the papers. Lean often takes another route, see below.

**Found on the way:** no error in a proof. In Theorem 2 of `proof6` the words "and ν = 1" were missing. Without them the bound would need the factor ν. This is corrected in the version above.

## What you still have to trust

- **The statements.** `ChallengeMagnetic.lean` and `ChallengeDim4.lean` contain them together with all definitions and import only Mathlib. Read these two files. `tools/Compare.lean` checks that exactly these statements are proved.
- **Lean and the definitions in Mathlib.** The axioms used are the three standard ones: `propext`, `Classical.choice`, `Quot.sound`. The theorems with everything they depend on (71,239 declarations) were checked a second time by *nanoda*, an independent checker written in Rust.

Four points of the statements:

- `trp p A` and `trpC p A` (for tr A^p) are suprema over finite orthonormal families. `trp_eq` and `trpC_eq` prove that they are ∑ λᵢ^p if there is an orthonormal basis of eigenvectors, as for every compact A ≥ 0.
- A_j(x) is Hermitian and V(x) ≥ 0 at every point x, not only almost everywhere. This is no restriction, because A and V can be changed on a set of measure zero.
- The operator-valued versions do not ask that V(x) is compact or that the integral is finite. If the integral is infinite, the bound says nothing. `theorem2` has no condition on V₋.
- The statements are not empty: `exists_one_le_NA` in `Mag/Sanity.lean` gives for every A (and ν ≥ 1) a continuous V ≥ 0 with compact support and N_A(V) ≥ 1.

## `proof5.tex`, step by step

| Step | Content | Status | Where (`BeatLieb/Mag/`), and what differs |
|---|---|---|---|
| 1 | bounded V, positive E | Lean, other route | `Stat`, `Red`. √V₊ is approximated in L^d by smooth v ≥ 0, for every d ≥ 3 |
| 2 | diamagnetic inequality | Lean, other route | `Pt`, `Jt`, `Fd`, `Dia`. Kato's inequality is proved pointwise for test functions. The resolvent comes from the projection onto the closure of the vectors (√E u, √a v u, D₁u, …, D_d u). So there are no weak derivatives and no operator domains |
| 3 | Hilbert–Schmidt norms | Lean, other route | `Hs`. A bound at almost every point instead of cubes |
| 4 | sums of exponentials | Lean | `Sm`, `Fs`, `Count`. Powers 2^j instead of all m |
| 5 | counting | Lean, other route | `Count`, `Lk`, `Cut`, `Link3`. The powers of the operator are applied directly to the functions vu, without the min–max principle. The numbers κ_j do not occur, only the eigenvalues at E > 0 |
| 6 | Ψ(κ) ≥ e^{(3/2)(1−κ)} | Lean, other method | `Cell`, `One3`, `OneD3`. Same couplings and multipliers. Taylor's formula in ln κ and rational arithmetic |
| 7 | (b) implies (a) | Lean, weak form | `Sum3`, `Thm3` |
| 8 | Theorem 2(b), certificates | Lean, weak form, own numbers | `Crt3` with `DatP3`, `DatC30` … `DatC35`, `DatI3`. Table of words, rows and checker are those of round 2 (`V2/`) |
| 9–11 | Theorem 3, constant fields | only on paper | |

## `proof6.tex`, step by step

| Step | Content | Status | Where (`BeatLieb/D4/`), and what differs |
|---|---|---|---|
| 1 | K_V and its eigenvalues | Lean, other route | `Nd/KRep`, `Nd/Cube`, `Nd/Eig`. Only at energies E > 0: φ(−Δ+E)⁻¹φ has a basis of eigenvectors because its third power is a Hilbert–Schmidt operator, and ∑ μᵢ³ < ∞ |
| 2 | Theorem 1 | Lean | `Mag/Link4`, `Mag/OneD4`, `Mag/Thm4`. The other files for Steps 1–5 of `proof5` (all except `Link3`) hold for every d ≥ 3 and are used again |
| 3 | Theorem 2 | Lean, for d ≥ 5 with Laptev–Weidl | d = 4: `Nd/Bir`, `Nd/Thm4`, `Nd/Smooth4`, `Nd/Four`. d ≥ 5: `Nd/StatG`, `Nd/LWG`, `Nd/LiftG`, `Nd/All`. The functions u are approximated by finite sums ∑ C_l(y) φ_l(z), so no unbounded operator occurs. Complex spaces: `Nd/Cplx`, `Mag/Zero` |
| 3 | Theorem 3 | only on paper | |
| 4 | (b) and (c) imply (a) | Lean, other method | `OneG`, `OneC`, `OneS`, `OneE`, `OneD`, `OneL`, `Mag/One4`, `Mag/OneD4`, then `Tay`, `Nd/Cnt`, `Nd/CntR`. Taylor's formula in ln κ and rational arithmetic |
| 5 | trace class | Lean, other route | `Weight`, `Ring`, `KTr`, `Kernel`, `Nd/Ring`. Kernels in momentum space with explicit decay instead of operators of finite order |
| 6 | words and τ_E | Lean, other route | `Word`, `Res`, `Nd/Reso`, `Nd/Word`. Every kernel carries its part of first order in V, and the trace leaves this part out |
| 7 | gauge identities, derivatives | Lean | `Gauge`, `Jet`, `Dif`, `TwG`, `TwD` and the files with the same names in `Nd/` |
| 8 | limits | Lean | `Lim`, `Nd/Lim` |
| 9 | squares | Lean | `Sq`, `Form`, `Idx`, `Gram`, `Nd/Sq`, `Nd/Form`, `Nd/Gram` |
| 10–12 | formula (c) for R₄ | Lean, other route | `Nd/VWord`, `Nd/VDer`, `Nd/VEst`, `Nd/VCon`, `Nd/VFor`, `Rad`. With G = (−Δ+aV+E)⁻¹ and the trace of Step 6, a primitive of ½F in E is E·tr G + ∫₀^α 2a(α−a) tr(GV)³ da, and the integral is the sum over g(αμᵢ) |
| 13 | reduction to an identity | Lean, weak form | `Crt`, `Nd/Crt`, `Nd/Weak`, `Nd/WeakR` |
| 14 | certificates | Lean, own numbers | `CrtX` (q₃, q₄), `CrtY` (q₁, q₂) with the data in `Dat*`. Checker: `Pk`, `Rpk`, `Sqz`, `Idn`, `Asm` |

The 119 new files have 35,413 lines. About 16,000 of them are certificate data, written by the programs in `tools/d4/`. No file of papers 1 to 3 was changed. Many files in `D4/` were made from those files, with ℝ⁴ instead of ℝ³.

## Run it yourself

```bash
zsh work/lean/check4.sh
```

Run it from the repository root. It takes about 12 minutes on a MacBook Air (M2) and needs about 3 GB of memory. It copies the sources to `~/lean-builds/beat-lieb/check4`, searches for `sorry` and similar tricks, compiles everything, prints the statements and their axioms, compares the statement files with the proofs, and runs *nanoda*. The last line must be `ALL CHECKS PASSED`.
