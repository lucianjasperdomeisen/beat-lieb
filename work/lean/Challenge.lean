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
# A smaller constant in the Cwikel–Lieb–Rozenblum bound in three dimensions

For a real potential `V` on `ℝ³` let `N V` be the largest dimension of a linear space of real test
functions on which the quadratic form `∫|∇u|² - ∫Vu²` of `-Δ - V` is negative. By the min-max
principle this is the number of negative eigenvalues of the Schrödinger operator `-Δ - V`, whenever
that operator is defined by this form (this remark is background, it is not formalized).

The CLR bound says `N V ≤ C ∫ V₊^(3/2)`. The two theorems below prove it with
`C = 444925/(1259712π) = 0.112426…` and with `C = 0.1112`. The constant that Lieb published in 1976
is `0.115622…`; that comparison is taken from the literature and is not part of the statement.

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
infinite. The theorems show that it is finite. -/
def N (V : EuclideanSpace ℝ (Fin 3) → ℝ) : ℕ∞ :=
  ⨆ (M : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ)) (_ : Admissible V M),
    Cardinal.toENat (Module.rank ℝ M)

/-- **CLR bound with the short constant.** If `V₊ ∈ L^(3/2)(ℝ³)` and `V₋ ∈ L¹_loc(ℝ³)`, then
`N V ≤ C₀ ∫ V₊^(3/2) dx` with `C₀ = 444925/(1259712π) < 0.11243`. The exponent `3 / 2` is the real
number 1.5. Under the hypotheses the integral on the right converges, and `ENNReal.ofReal` only
regards it as an element of `[0, ∞]`. -/
theorem theorem1 (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞)
      ≤ ENNReal.ofReal (444925 / (1259712 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) := by
  sorry

/-- **CLR bound with the smaller constant.** Under the same hypotheses
`N V ≤ 0.1112 ∫ V₊^(3/2) dx`. -/
theorem theorem1' (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (0.1112 * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) := by
  sorry

end

end BeatLieb
