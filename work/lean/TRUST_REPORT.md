# Trust report: the Lean check of `work/proof.tex`

22 December 2026. AI-assisted, not refereed.
Version checked: `proof.tex` with SHA-256 `c760a15ef9d8e24f91b0ea4ea16267d7d34a56be7d6c955ff985e2876a27b8bf` (25 steps, 22 Dec 2026; since 03:07 only the licence in the date line has changed).

## Result

**Theorem 1 is machine-checked completely, with both constants:** C₀ = 444925/(1259712 π) < 0.11243, and 0.1112. The check runs from the definition of N(V) to the final number. It has no gap (`sorry`), no axiom of its own, and it uses none of the paper's five cited facts as an assumption.

**Not everything in the paper is machine-checked:**

1. **Theorem 2 is checked only in the form that Theorem 1 needs:** for V = φ² with φ real, smooth and compactly supported, at energy E > 0 and then in the limit E → 0 (`RT.S0_mono` and `RT.S0_upper`). For general V ∈ L^{3/2}, and for the eigenvalues κⱼ themselves, it is argued on paper only.
2. **Lean checked the theorem, not the text.** Of the 25 steps, 11 are checked with the paper's argument, 12 are proved in Lean by another route, and 2 are not needed (see the table). For the last 14, the paper's own argument has only been read. The AI that wrote the Lean proof read all 25 steps and found no error and no gap, but a reading is not a check.
3. **The comparison with Lieb is outside Lean.** Lieb's constant 0.11562 comes from the literature. Only the number was recomputed from Lieb's formula. Whether someone has found a better constant since is also a question for the literature.

## What the formal statement says

From `BeatLieb/Theorem1.lean` (shortened, `ℝ³` stands for `EuclideanSpace ℝ (Fin 3)`):

```lean
def Admissible (V : ℝ³ → ℝ) (M : Submodule ℝ (ℝ³ → ℝ)) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2

def N (V : ℝ³ → ℝ) : ℕ∞ := ⨆ (M) (_ : Admissible V M), Cardinal.toENat (Module.rank ℝ M)

theorem theorem1 (V : ℝ³ → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (444925 / (1259712 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ))
```

In words:

- `Admissible V M`: M is a linear space of real C_c^∞ functions on ℝ³, and ∫|∇u|² < ∫Vu² for every u ≠ 0 in M.
- `N V`: the largest dimension of such a space. A priori it may be ∞. The theorem shows that it is finite.
- `hplus`, `hminus`: V₊ ∈ L^{3/2} and V₋ ∈ L¹_loc, exactly the paper's assumptions.
- Conclusion: N(V) ≤ C₀ ∫V₊^{3/2} dx. `ENNReal.ofReal` only turns the number into an element of [0,∞]. `theorem1'` is the same with 0.1112.

Traps, and why they do no harm here:

- `3 / 2` in the exponent is the real number 1.5, not integer division. The check prints the types.
- `ContDiff ℝ ∞` means C^∞, not analytic. Otherwise only u = 0 would qualify and the theorem would be empty. `Sanity.lean` proves that some V has N(V) ≥ 1.
- The constant depends on the normalisation of volume and gradient. `Sanity.lean` proves that a ball has volume 4πr³/3 and that |∇u|² = Σ(∂ⱼu)².
- Lean sets ∫f = 0 if f is not integrable. Here every integral converges by the assumptions, so this plays no role.

Not part of the formal statement: that N(V) counts the negative eigenvalues of −Δ−V. The paper uses this as background, not in the proof.

## What you still have to trust

- **The statement above.** These few lines must mean what the paper means. You can check that yourself. The other files need not be read.
- **Lean and the definitions in Mathlib**, its standard library (integral, gradient, dimension). The three axioms used (`propext`, `Classical.choice`, `Quot.sound`) are the standard ones behind all of Mathlib.
- **Not the AI, and not one single program.** The theorem and everything it depends on, 61,196 declarations down to the axioms, were checked a second time by *nanoda*, an independent checker written in Rust. It found no error.

Lean's own list of what the results rest on:

```text
'BeatLieb.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
'BeatLieb.theorem1'' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A gap would show up here as `sorryAx`, an extra assumption under its own name.

## Step by step

- **Lean**: machine-checked with essentially the paper's argument.
- **Lean, other route**: what the step achieves for Theorem 1 is machine-checked, by a different argument. The paper's own argument has only been read.
- **Paper only**: not machine-checked, and not needed by the Lean proof of Theorem 1.

| Step | Content | Status | Where, and what differs |
|---|---|---|---|
| 1 | reduction to V ≥ 0 | Lean | `Main` |
| 2 | K_V is Hilbert–Schmidt | paper only | rests on Facts I, II. Lean stays at E > 0, where this is elementary (`Green`) |
| 3 | Birman–Schwinger bound | Lean, other route | for −Δ+E, then E → 0 (`Birman`, `Count`, `CountLimit`) |
| 4 | derivative of P | Lean | `Deduction`, for any sequence κⱼ with Σκⱼ⁻² < ∞. The final proof uses difference quotients |
| 5 | short certificate | Lean | `Certificate`, `Main` |
| 6, 7 | from smooth V to general V | Lean, other route | √V₊ is approximated in L³ directly in the count (`Stab`, `General`). For Theorem 2: paper only |
| 8 | kernels, trace class, Schwartz space | Lean, other route | trace class theory built from zero (`Trace`), resolvent (`OpData`, `FreeOps`, `Concrete`). No Feynman–Kac |
| 9 | Lemma 1(a) | Lean, other route | `OpN`, `OpEnergy`, `EnergyInst` |
| 10 | Lemma 1(b) | Lean, other route | as a limit E → 0 (`Monotone`). That the limit is the sum over the κⱼ: paper only |
| 11 | Lemma 1(c), Lieb's bound | Lean, other route | resolvent kernels are compared at a frozen potential, instead of Feynman–Kac and Jensen (`Gamma`, `EInt`, `Upper`) |
| 12–14 | translations, virial, dilations | Lean, other route | one conjugation by e^{ihxⱼ} replaces them (`OpLemma2`) |
| 15 | Lemma 2 | Lean, other route | the identity for F is `lemma2`. The energy integral is replaced by a convexity argument (`Monotone`) |
| 16 | blocks | Lean | `OpData`, `Concrete`, for the operators that occur in Steps 17–20 |
| 17 | trace rules T1–T3 | Lean | `Trace`, `OpMod`. T3 uses e^{ihxⱼ} instead of the unbounded xⱼ |
| 18 | commutators | Lean | `Lemma3`, `OpMod` |
| 19 | main identity a = s − f/4 | Lean | `Lemma3`, `OpMod` |
| 20 | Lemma 3 | Lean | `OpDeriv`, `OpLemma3` |
| 21 | monotonicity | Lean | `Monotone`, `EnergyInst`, for V = φ² as above, by convexity instead of differentiating P |
| 22 | formula for P′ | paper only | the paper does not use it for either theorem |
| 23 | upper bound | Lean, other route | together with Step 11 (`Upper`), for V = φ² |
| 24 | Proposition 1 | Lean | `clr_of_cert` in `Main`, in full generality |
| 25 | long certificate | Lean | `CertificateLong`, exact rational arithmetic |

So the new idea of the paper, the commutator identity and the monotonicity (Steps 16–21), is checked with the paper's own algebra.

| Cited fact | Source | Role in Lean |
|---|---|---|
| I Sobolev | Lieb–Loss, *Analysis*, Thm 8.3 | not used |
| II Hardy–Littlewood–Sobolev | Lieb–Loss, *Analysis*, Thm 4.3 | not used |
| III free resolvent | Lieb–Loss, *Analysis*, Sec. 6.23 | not assumed. The one integral needed, 1/(8π√E), is proved (`Radial`) |
| IV Feynman–Kac | Simon, *Functional Integration*; *Schrödinger semigroups* | not used |
| V trace ideals | Simon, *Trace Ideals* | not assumed. The parts needed are proved (`Trace`) |

`Deduction` also checks the paper's own way from Theorem 2 to both constants, with Theorem 2 as a visible hypothesis. The final theorem does not depend on it.

## Run it yourself

```bash
zsh work/lean/check.sh
```

Run it from the repository root. It takes about 2 minutes once Mathlib is there; the first run downloads it (several GB). It copies the sources to `~/lean-builds/beat-lieb/check`, deletes old results, searches for `sorry` and similar tricks, compiles everything, prints the statement and its axioms, and runs the independent checker. The last line must be `ALL CHECKS PASSED`. As a test, faked proofs were put in: the word search, the axiom check and the independent checker each rejected one.
