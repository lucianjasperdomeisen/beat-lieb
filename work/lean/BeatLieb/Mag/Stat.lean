module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.SetTheory.Cardinal.ENat

/-!
# The notions in the theorems with a magnetic field

Only notions of Mathlib are used.

* `EuclideanSpace ℝ (Fin d)` is `ℝ^d`, `EuclideanSpace ℂ (Fin ν)` is `ℂ^ν`, both with the usual length,
  and `∫` is the Lebesgue integral.
* `ContDiff ℝ ∞ u`: `u` is infinitely differentiable. `HasCompactSupport u`: `u` vanishes outside a
  bounded set. `fderiv ℝ u x (EuclideanSpace.single j 1)` is `∂ⱼu(x)`.
* `LocallyIntegrable f`: `f ∈ L¹_loc`.
-/

@[expose] public section

namespace BeatLieb.Mag

open MeasureTheory
open scoped ContDiff Matrix

noncomputable section

variable {d ν : ℕ}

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

end

end BeatLieb.Mag
