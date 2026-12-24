module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.SetTheory.Cardinal.ENat

/-!
# The notions in the theorems of `proof4.tex`

Only notions of Mathlib are used.

* `EuclideanSpace ℝ (Fin d)` is `ℝ^d` with the usual length, `∫` is the Lebesgue integral.
* `ContDiff ℝ ∞ u`: `u` is infinitely differentiable. `HasCompactSupport u`: `u` vanishes outside a
  bounded set. `∇ u x` is the gradient, `fderiv ℝ u x (EuclideanSpace.single j 1)` is `∂ⱼu(x)`.
* `MemLp f p`: `f` is measurable and `∫|f|^p < ∞`. `LocallyIntegrable f`: `f ∈ L¹_loc`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real
open scoped ContDiff Gradient ENNReal InnerProductSpace

noncomputable section

/-- the semiclassical constant `L_cl(γ,d) = Γ(γ+1) / ((4π)^(d/2) Γ(γ+1+d/2))` -/
def Lcl (γ : ℝ) (d : ℕ) : ℝ :=
  Gamma (γ + 1) / ((4 * π) ^ (d / 2 : ℝ) * Gamma (γ + 1 + d / 2))

variable {d : ℕ}

/-! ### Scalar potentials -/

/-- `M` is one of the spaces in the definition of `N(V)` for a function `V`: a linear space of real
functions in `C_c^∞(ℝ^d)` with `∫|∇u|² < ∫Vu²` for all `0 ≠ u ∈ M`. -/
def Admissible (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2

/-- `N(V)`: the largest dimension of such a space (`⊤ = ∞` if the dimensions are unbounded). -/
def N (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℕ∞ :=
  ⨆ (M : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) (_ : Admissible V M),
    Cardinal.toENat (Module.rank ℝ M)

/-! ### Operator-valued potentials -/

section op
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
`A`, this is the sum of the `p`-th powers of the eigenvalues (theorem `trp_eq` in `Nd/Tr.lean`). -/
def trp (p : ℝ) (A : G →L[ℝ] G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → G) (_ : Orthonormal ℝ e), ∑ i, ENNReal.ofReal (⟪e i, A (e i)⟫_ℝ ^ p)

end op

/-! ### The Lieb–Thirring inequality of Laptev and Weidl -/

/-- **The only result that is used without proof**: Theorem 3.1 of A. Laptev and T. Weidl, *Sharp
Lieb–Thirring inequalities in high dimensions*, Acta Math. 184 (2000), for the exponent `3/2` and
matrix-valued `0 ≤ U ∈ C_c^∞(ℝ^k)`:
`tr(-Δ-U)₋^(3/2) ≤ L_cl(3/2,k) ∫ tr U(z)^((3+k)/2) dz`.

It is stated for finite families: `φ₁, …, φₙ ∈ C_c^∞(ℝ^k; ℝ^ν)` are orthonormal in `L²`, `φ i a` is the
`a`-th component of `φᵢ`, and the form of `-Δ-U` is diagonal with entries `-eᵢ ≤ 0` on their span.
By the min–max principle `eᵢ` is at most the `i`-th eigenvalue of `(-Δ-U)₋` (both in decreasing
order), so the inequality for the operator gives this one. Conversely, `tr(-Δ-U)₋^(3/2)` is the
supremum of the left sides, because `C_c^∞` is a form core. -/
def LaptevWeidl (k : ℕ) : Prop :=
  ∀ (ν n : ℕ) (U : EuclideanSpace ℝ (Fin k) → Matrix (Fin ν) (Fin ν) ℝ)
    (φ : Fin n → Fin ν → EuclideanSpace ℝ (Fin k) → ℝ) (e : Fin n → ℝ)
    (hU : ∀ z, (U z).PosSemidef),
    (∀ a b, ContDiff ℝ ∞ (fun z => U z a b) ∧ HasCompactSupport fun z => U z a b) →
    (∀ i a, ContDiff ℝ ∞ (φ i a) ∧ HasCompactSupport (φ i a)) →
    (∀ i j, ∑ a, ∫ z, φ i a z * φ j a z = if i = j then 1 else 0) →
    (∀ i j, (∑ a, ∫ z, ⟪∇ (φ i a) z, ∇ (φ j a) z⟫_ℝ)
      - (∑ a, ∑ b, ∫ z, φ i a z * U z a b * φ j b z) = if i = j then -e i else 0) →
    (∀ i, 0 ≤ e i) →
    ∑ i, e i ^ (3 / 2 : ℝ)
      ≤ Lcl (3 / 2) k * ∫ z, ∑ c, (hU z).isHermitian.eigenvalues c ^ ((3 + k) / 2 : ℝ)

end

end BeatLieb.V2.Nd
