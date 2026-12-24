module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.SetTheory.Cardinal.ENat

/-!
# The Cwikel–Lieb–Rozenblum bound in three dimensions with a magnetic field

Let `A = (A₁, A₂, A₃)` be a vector potential on `ℝ³` with components in `L²_loc`, and let `D_j = ∂_j - i A_j`.
For a real potential `V` let `NA A V` be the largest dimension of a complex linear space of test functions on
which the quadratic form `∑ⱼ ∫|D_j u|² - ∫V|u|²` of `(-i∇ - A)² - V` is negative. By the min-max principle this
is the number of negative eigenvalues of that operator, whenever it is defined by this form (this remark is
background, it is not formalized).

The theorem below says `NA A V ≤ ν · C ∫ V₊^(3/2)` with `C = 429/(1600π) = 0.085346…`, for every `A`. The values
of `A_j` may be Hermitian `ν × ν` matrices. For `ν = 1` this is a magnetic field in the usual sense. Lieb's
constant from 1976, `0.115622…`, also holds with a magnetic field; that comparison is taken from the literature
and is not part of the statement.

* `EuclideanSpace ℝ (Fin d)` is `ℝ^d`, `EuclideanSpace ℂ (Fin ν)` is `ℂ^ν`, both with the usual length, and `∫` is
  the Lebesgue integral.
* `ContDiff ℝ ∞ u`: `u` is infinitely differentiable (not analytic). `HasCompactSupport u`: `u` vanishes outside a
  bounded set. `fderiv ℝ u x (EuclideanSpace.single j 1)` is `∂ⱼu(x)`.
* `MemLp f p`: `f` is measurable and `∫|f|^p < ∞`. `LocallyIntegrable f`: `f ∈ L¹_loc`.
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

open Real
open scoped ENNReal

/-- **The bound in three dimensions for every magnetic field.** If `A₁, A₂, A₃ ∈ L²_loc(ℝ³)` have Hermitian
`ν × ν` matrices as values, `V₊ ∈ L^(3/2)(ℝ³)` and `V₋ ∈ L¹_loc(ℝ³)`, then
`N_A(V) ≤ ν · 429/(1600π) · ∫ V₊^(3/2) dx`. The exponent `3 / 2` is the real number 1.5. Under the hypotheses the
integral on the right converges, and `ENNReal.ofReal` only regards it as an element of `[0, ∞]`. -/
theorem theorem1_mag3 {ν : ℕ}
    (A : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin ν) (Fin ν) ℂ) (hA : IsPotential A)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (NA A V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (429 / (1600 * π)) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) := by
  sorry

end BeatLieb.Mag
