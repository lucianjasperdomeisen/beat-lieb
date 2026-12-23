module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The Cwikel–Lieb–Rozenblum bound in three dimensions with constant 0.084

For a real potential `V` on `ℝ³` let `N V` be the largest dimension of a linear space of real test
functions on which the quadratic form `∫|∇u|² - ∫Vu²` of `-Δ - V` is negative. By the min-max
principle this is the number of negative eigenvalues of the Schrödinger operator `-Δ - V`, whenever
that operator is defined by this form (this remark is background, it is not formalized).

The CLR bound says `N V ≤ C ∫ V₊^(3/2)`. The theorem below proves it with
`C = 10551/(40000π) = 0.083962…`. The constant that Lieb published in 1976 is `0.115622…`; that
comparison is taken from the literature and is not part of the statement. The definitions are those
of `Challenge.lean`, which states the same bound with the earlier constant `0.1112`.

`EuclideanSpace ℝ (Fin 3)` is `ℝ³` with the usual length, `∫` is the Lebesgue integral, `∇ u x` is
the gradient, `ContDiff ℝ ∞` means infinitely differentiable (not analytic).
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real
open scoped ContDiff Gradient ENNReal

noncomputable section

/-- `M` is one of the spaces in the definition of `N V`: a linear space of real functions in
`C_c^∞(ℝ³)` with `∫|∇u|² < ∫Vu²` for all `0 ≠ u ∈ M`. -/
def Admissible (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ)) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2

/-- `N V`: the largest dimension of such a space, a natural number or `⊤ = ∞`. A priori it may be
infinite. The theorem shows that it is finite. -/
def N (V : EuclideanSpace ℝ (Fin 3) → ℝ) : ℕ∞ :=
  ⨆ (M : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ)) (_ : Admissible V M),
    Cardinal.toENat (Module.rank ℝ M)

end

namespace V2

/-- **CLR bound with constant `C = 10551/(40000π) < 0.084`.** If `V₊ ∈ L^(3/2)(ℝ³)` and
`V₋ ∈ L¹_loc(ℝ³)`, then `N V ≤ C ∫ V₊^(3/2) dx`. The exponent `3 / 2` is the real number 1.5. Under
the hypotheses the integral on the right converges, and `ENNReal.ofReal` only regards it as an
element of `[0, ∞]`. -/
theorem theorem1 (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (10551 / (40000 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) := by
  sorry

end V2

end BeatLieb
