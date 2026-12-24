"""One text with the notions and statements of the theorems in proof6.tex.
Written twice: `BeatLieb/Dim4.lean` (with the proofs) and `ChallengeDim4.lean` (only Mathlib, `sorry`)."""
import pathlib
from paths import LEAN, WORK
R = pathlib.Path(LEAN)
DST = pathlib.Path(WORK) / 'lean'

IMPORTS = '''public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.SetTheory.Cardinal.ENat
'''

DOC = '''/-!
# The Cwikel–Lieb–Rozenblum bound in four dimensions with a magnetic field, and for all `d ≥ 4`

The CLR bound says that the number of negative eigenvalues of `-Δ - V` on `ℝ^d` is at most
`β · L_cl(d) ∫ V₊^(d/2)` with the semiclassical constant `L_cl(d) = 1/((4π)^(d/2) Γ(1+d/2))`. In dimension four
`L_cl(4) = 1/(32π²)`.

* `theorem1`: `d = 4`, every magnetic field, `β = 16500113199971/(4·10¹²) = 4.12502…`. Nothing is assumed.
* `theorem2`, `theorem2_op`, `theorem2_op_complex`: all `d ≥ 4`, no field,
  `β = 197649938375553/(5·10¹³) = 3.95299…`, for scalar potentials and for potentials whose values are operators
  on a separable real or complex Hilbert space. For `d = 4` nothing is assumed. For `d ≥ 5` the sharp
  Lieb–Thirring inequality of Laptev and Weidl (Acta Math. 184, 2000) for the exponent `2` in dimension `d - 4` is
  a hypothesis of the theorem. It is written out in `LaptevWeidl`.

The number of negative eigenvalues is defined as the largest dimension of a linear space of test functions on
which the quadratic form is negative. By the min-max principle this is the same whenever the operator is defined
by this form (this remark is background, it is not formalized). Lieb's factor in dimension four is `6.034`; that
comparison is taken from the literature and is not part of the statements.

* `EuclideanSpace ℝ (Fin d)` is `ℝ^d`, `EuclideanSpace ℂ (Fin ν)` is `ℂ^ν`, both with the usual length, and `∫` is
  the Lebesgue integral.
* `ContDiff ℝ ∞ u`: `u` is infinitely differentiable (not analytic). `HasCompactSupport u`: `u` vanishes outside a
  bounded set. `∇ u x` is the gradient, `fderiv ℝ u x (EuclideanSpace.single j 1)` is `∂ⱼu(x)`.
* `MemLp f p`: `f` is measurable and `∫|f|^p < ∞`. `LocallyIntegrable f`: `f ∈ L¹_loc`.
%s-/
'''

DEFS = '''
@[expose] public section

namespace BeatLieb.Dim4

open MeasureTheory Real
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix

variable {d ν : ℕ}

noncomputable section

/-- the semiclassical constant `L_cl(γ,d) = Γ(γ+1) / ((4π)^(d/2) Γ(γ+1+d/2))`. In the bounds `γ = 0`. -/
def Lcl (γ : ℝ) (d : ℕ) : ℝ :=
  Gamma (γ + 1) / ((4 * π) ^ (d / 2 : ℝ) * Gamma (γ + 1 + d / 2))

/-! ### Scalar potentials, with or without a magnetic field -/

/-- **Magnetic vector potentials.** `A₁, …, A_d` have Hermitian `ν × ν` matrices as values, and the
entries are in `L²_loc(ℝ^d)`. For `ν = 1` this is a magnetic field in the usual sense. -/
structure IsPotential (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin ν) (Fin ν) ℂ) : Prop where
  hermitian : ∀ j x, (A j x).IsHermitian
  measurable : ∀ j a b, AEStronglyMeasurable (fun x => A j x a b) volume
  sq_loc : ∀ j a b, LocallyIntegrable (fun x => ‖A j x a b‖ ^ 2) volume

/-- the derivative with a field, `D_j u = ∂_j u - i A_j u` -/
def covD (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin ν) (Fin ν) ℂ) (j : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin ν) :=
  fderiv ℝ u x (EuclideanSpace.single j 1) - Complex.I • WithLp.toLp 2 (A j x *ᵥ (u x).ofLp)

/-- `M` is one of the spaces in the definition of `N_A(V)`: a complex linear space of functions in
`C_c^∞(ℝ^d; ℂ^ν)` with `∑ⱼ ∫|D_j u|² < ∫ V|u|²` for all `0 ≠ u ∈ M`. -/
def AdmissibleMag (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin ν) (Fin ν) ℂ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν))) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ∑ j, ‖covD A j u x‖ ^ 2 < ∫ x, V x * ‖u x‖ ^ 2

/-- `N_A(V)`: the largest dimension of such a space (`⊤ = ∞` if the dimensions are unbounded). It is the
number of negative eigenvalues of `(-i∇ - A)² - V`, counted with multiplicity. -/
def NA (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin ν) (Fin ν) ℂ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℕ∞ :=
  ⨆ (M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν))) (_ : AdmissibleMag A V M),
    Cardinal.toENat (Module.rank ℂ M)

/-! ### Potentials with values in the operators on a real Hilbert space -/

section real
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- `M` is one of the spaces in the definition of `N(V)` for a function `V` whose values are operators
on `G`: a linear space of functions in `C_c^∞(ℝ^d; G)` with `∫|∇u|² < ∫⟨u, Vu⟩` for all
`0 ≠ u ∈ M`. Here `|∇u|² = ∑ⱼ |∂ⱼu|²`. -/
def AdmissibleOp (V : EuclideanSpace ℝ (Fin d) → G →L[ℝ] G)
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin d) → G)) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ∑ j, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2
      < ∫ x, ⟪u x, V x (u x)⟫_ℝ

/-- `N(V)`: the largest dimension of such a space (`⊤ = ∞` if the dimensions are unbounded). -/
def NOp (V : EuclideanSpace ℝ (Fin d) → G →L[ℝ] G) : ℕ∞ :=
  ⨆ (M : Submodule ℝ (EuclideanSpace ℝ (Fin d) → G)) (_ : AdmissibleOp V M),
    Cardinal.toENat (Module.rank ℝ M)

/-- `tr A^p` for an operator `A ≥ 0` and `p ≥ 1`: the supremum of `∑ᵢ ⟨eᵢ, A eᵢ⟩^p` over all finite
orthonormal families. If `G` has an orthonormal basis of eigenvectors of `A`, as it does for compact
`A`, this is the sum of the `p`-th powers of the eigenvalues. -/
def trp (p : ℝ) (A : G →L[ℝ] G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → G) (_ : Orthonormal ℝ e), ∑ i, ENNReal.ofReal (⟪e i, A (e i)⟫_ℝ ^ p)

end real

/-! ### Potentials with values in the operators on a complex Hilbert space -/

section complex
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- the same for a complex Hilbert space `G` and complex linear spaces of functions -/
def AdmissibleOpC (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G)
    (M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → G)) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ∑ j, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2
      < ∫ x, (inner ℂ (u x) (V x (u x))).re

/-- `N(V)`: the largest complex dimension of such a space (`⊤ = ∞` if the dimensions are unbounded). -/
def NOpC (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G) : ℕ∞ :=
  ⨆ (M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → G)) (_ : AdmissibleOpC V M),
    Cardinal.toENat (Module.rank ℂ M)

/-- `tr A^p` for an operator `A ≥ 0` on a complex Hilbert space and `p ≥ 1`, defined as `trp` -/
def trpC (p : ℝ) (A : G →L[ℂ] G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → G) (_ : Orthonormal ℂ e),
    ∑ i, ENNReal.ofReal ((inner ℂ (e i) (A (e i))).re ^ p)

end complex

/-! ### The only assumption, for `d ≥ 5` -/

/-- Theorem 3.1 of A. Laptev and T. Weidl, *Sharp Lieb–Thirring inequalities in high dimensions*, Acta Math.
184 (2000), for the exponent `σ` and matrix-valued `0 ≤ U ∈ C_c^∞(ℝ^k)`:
`tr(-Δ-U)₋^σ ≤ L_cl(σ,k) ∫ tr U(z)^(σ+k/2) dz`. They prove it for every `σ ≥ 3/2`. Here `σ = 2` is used.

It is stated for finite families: `φ₁, …, φₙ ∈ C_c^∞(ℝ^k; ℝ^ν)` are orthonormal in `L²`, `φ i a` is the
`a`-th component of `φᵢ`, and the form of `-Δ-U` is diagonal with entries `-eᵢ ≤ 0` on their span.
By the min–max principle `eᵢ` is at most the `i`-th eigenvalue of `(-Δ-U)₋` (both in decreasing
order), so the inequality for the operator gives this one. -/
def LaptevWeidl (σ : ℝ) (k : ℕ) : Prop :=
  ∀ (ν n : ℕ) (U : EuclideanSpace ℝ (Fin k) → Matrix (Fin ν) (Fin ν) ℝ)
    (φ : Fin n → Fin ν → EuclideanSpace ℝ (Fin k) → ℝ) (e : Fin n → ℝ)
    (hU : ∀ z, (U z).PosSemidef),
    (∀ a b, ContDiff ℝ ∞ (fun z => U z a b) ∧ HasCompactSupport fun z => U z a b) →
    (∀ i a, ContDiff ℝ ∞ (φ i a) ∧ HasCompactSupport (φ i a)) →
    (∀ i j, ∑ a, ∫ z, φ i a z * φ j a z = if i = j then 1 else 0) →
    (∀ i j, (∑ a, ∫ z, ⟪∇ (φ i a) z, ∇ (φ j a) z⟫_ℝ)
      - (∑ a, ∑ b, ∫ z, φ i a z * U z a b * φ j b z) = if i = j then -e i else 0) →
    (∀ i, 0 ≤ e i) →
    ∑ i, e i ^ σ ≤ Lcl σ k * ∫ z, ∑ c, (hU z).isHermitian.eigenvalues c ^ (σ + k / 2 : ℝ)

end

/-! ### The theorems -/
'''

# (statement, proof)
THMS = [('''
/-- **Theorem 1 of `proof6.tex`: the bound in four dimensions for every magnetic field.** If
`A₁, …, A₄ ∈ L²_loc(ℝ⁴)` have Hermitian `ν × ν` matrices as values, `V₊ ∈ L²(ℝ⁴)` and `V₋ ∈ L¹_loc(ℝ⁴)`, then
`N_A(V) ≤ ν · β₄/(32π²) · ∫ V₊² dx` with `β₄ = 16500113199971/(4·10¹²)`. Under the hypotheses the integral on the
right converges, and `ENNReal.ofReal` only regards it as an element of `[0, ∞]`. -/
theorem theorem1 (A : Fin 4 → EuclideanSpace ℝ (Fin 4) → Matrix (Fin ν) (Fin ν) ℂ) (hA : IsPotential A)
    (V : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) 2 volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (NA A V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (16500113199971 / 4000000000000 / (32 * π ^ 2)) * ∫ x, max (V x) 0 ^ 2) :=''',
'''BeatLieb.Mag.theorem1_mag4 A ⟨hA.hermitian, hA.measurable, hA.sq_loc⟩ V hplus hminus'''),
('''
/-- **Theorem 2 of `proof6.tex`, scalar potentials.** Let `d ≥ 4` and `V₊ ∈ L^(d/2)(ℝ^d)`. The number `N_A(V)` for
`A = 0` is at most `ν β₀ L_cl(d) ∫ V₊^(d/2) dx` with `β₀ = 197649938375553/(5·10¹³)`. The exponent `d / 2` is a real
number. For `ν = 1` this is the statement in the paper. -/
theorem theorem2 (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidl 2 (d - 4))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume) :
    (NA (ν := ν) (fun _ _ => 0) V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (197649938375553 / 50000000000000 * Lcl 0 d) * ∫ x, max (V x) 0 ^ (d / 2 : ℝ)) :=''',
'''BeatLieb.Mag.theorem2_zero_field hd hLW V hplus'''),
('''
/-- **Theorem 2 of `proof6.tex`, operator-valued potentials.** Let `d ≥ 4`, and let the values of `V` be operators
`≥ 0` on a separable real Hilbert space `G`. If `V` is weakly measurable, then
`N(V) ≤ β₀ L_cl(d) ∫ tr V(x)^(d/2) dx`. (If the integral is infinite, the bound says nothing.) -/
theorem theorem2_op (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidl 2 (d - 4))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (V : EuclideanSpace ℝ (Fin d) → G →L[ℝ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => ⟪f, V x g⟫_ℝ) volume) :
    (NOp V : ℝ≥0∞)
      ≤ ENNReal.ofReal (197649938375553 / 50000000000000 * Lcl 0 d) * ∫⁻ x, trp (d / 2) (V x) :=''',
'''BeatLieb.D4.Nd.theorem2b hd hLW V hV hm'''),
('''
/-- **Theorem 2 of `proof6.tex`, operator-valued potentials on a separable complex Hilbert space.** -/
theorem theorem2_op_complex (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidl 2 (d - 4))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => inner ℂ f (V x g)) volume) :
    (NOpC V : ℝ≥0∞)
      ≤ ENNReal.ofReal (197649938375553 / 50000000000000 * Lcl 0 d) * ∫⁻ x, trpC (d / 2) (V x) :=''',
'''BeatLieb.D4.Nd.theorem2b_complex hd hLW V hV hm''')]

END = '\nend BeatLieb.Dim4\n'
NOTE = '''
The notions are defined here once more, so that everything a reader has to compare with the paper is in one file.
They are word for word those of `Mag/Stat.lean`, `Nd/Stat.lean`, `D4/Nd/StatG.lean` and `D4/Nd/Cplx.lean`, and Lean
checks this when it accepts the proofs below. The statements alone, with imports from Mathlib only, are in
`ChallengeDim4.lean`. Both files are written by `tools/d4/challenge.py`.
'''
(R / 'BeatLieb/Dim4.lean').write_text('module\n\npublic import BeatLieb.Mag.Thm4\npublic import BeatLieb.Mag.Zero\n' + IMPORTS + '\n' + DOC % NOTE + DEFS
    + ''.join(s + '\n  ' + p + '\n' for s, p in THMS) + END)
(DST / 'ChallengeDim4.lean').write_text('module\n\n' + IMPORTS + '\n' + DOC % '' + DEFS + ''.join(s + ' by\n  sorry\n' for s, _ in THMS) + END)
(DST / 'SolutionDim4.lean').write_text('''module

public import BeatLieb.Dim4

/-!
The proofs of the statements in `ChallengeDim4.lean`. The definitions and the theorems `BeatLieb.Dim4.theorem1`,
`theorem2`, `theorem2_op` and `theorem2_op_complex` are in `BeatLieb/Dim4.lean`.
-/
''')
