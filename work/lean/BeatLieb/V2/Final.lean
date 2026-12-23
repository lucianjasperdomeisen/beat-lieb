module

public import BeatLieb.V2.CrtF

/-!
# Theorem 1 of `proof3.tex`

`N V` is defined in `Theorem1.lean`: the largest dimension of a space of test functions on which
`∫|∇u|² < ∫Vu²`. The hypotheses are the same as in `BeatLieb.theorem1`, only the constant is new.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real
open scoped ENNReal

/-- **Theorem 1**: `N(V) ≤ C ∫ V₊^(3/2) dx` with `C = 10551/(40000 π)`, for `V₊ ∈ L^(3/2)(ℝ³)` and
`V₋ ∈ L¹_loc(ℝ³)`. -/
theorem theorem1 (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (10551 / (40000 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) :=
  thm_of crt1 crt2 V hplus hminus

/-- `C < 0.083963` -/
theorem C_lt : 10551 / (40000 * π) < 0.083963 := by
  have := pi_gt_d6
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- `C < 4.9721 L_cl`, where `L_cl = 1/(6π²)` -/
theorem C_lt_cl : 10551 / (40000 * π) < 4.9721 * (1 / (6 * π ^ 2)) := by
  have h1 := pi_lt_d6
  have h0 := pi_pos
  have e : 4.9721 * (1 / (6 * π ^ 2)) = 4.9721 / (6 * π) / π := by field_simp
  have e2 : 10551 / (40000 * π) = 10551 / 40000 / π := by field_simp
  rw [e, e2]
  refine div_lt_div_of_pos_right ?_ h0
  rw [lt_div_iff₀ (by positivity)]
  linarith

end BeatLieb.V2
