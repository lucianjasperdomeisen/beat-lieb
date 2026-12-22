module

public import BeatLieb.Main

/-!
# Theorem 1 of `proof.tex`, word for word

The statements below use only notions of Mathlib and the two definitions `Admissible` and `N`.

* `EuclideanSpace ℝ (Fin 3)` is `ℝ³` with the usual length, `∫` is the Lebesgue integral.
* `ContDiff ℝ ∞ u`: `u` is infinitely differentiable. `HasCompactSupport u`: `u` vanishes outside a
  bounded set. `∇ u x` is the gradient.
* `MemLp f p`: `f` is measurable and `∫|f|^p < ∞`. `LocallyIntegrable f`: `f ∈ L¹_loc`.
* `max (V x) 0` is `V₊(x)`, `max (-V x) 0` is `V₋(x)`.
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real
open scoped ContDiff Gradient ENNReal

noncomputable section

/-- `M` is one of the spaces in the definition of `N(V)`: a linear space of real functions in
`C_c^∞(ℝ³)` with `∫|∇u|² < ∫Vu²` for all `0 ≠ u ∈ M`. -/
def Admissible (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ)) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2

/-- `N(V)`: the largest dimension of such a space (`⊤ = ∞` if the dimensions are unbounded). -/
def N (V : EuclideanSpace ℝ (Fin 3) → ℝ) : ℕ∞ :=
  ⨆ (M : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ)) (_ : Admissible V M),
    Cardinal.toENat (Module.rank ℝ M)

/-- the paper's hypotheses `V₊ ∈ L^(3/2)`, `V₋ ∈ L¹_loc` give the hypotheses used in `Main.lean` -/
theorem hyp {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    LocallyIntegrable V volume ∧
      Integrable (fun x => max (V x) 0 ^ (3 / 2 : ℝ)) (volume : Measure E3) := by
  have h32 : ((3 / 2 : ℝ≥0∞)).toReal = 3 / 2 := by norm_num
  have h1 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  constructor
  · have h2 : V = (fun x => max (V x) 0) - fun x => max (-V x) 0 := by
      funext x
      rcases le_total (V x) 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    rw [h2]
    exact (hplus.locallyIntegrable h1).sub hminus
  · have h3 := hplus.integrable_norm_rpow (by norm_num) (by finiteness)
    refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [h32, Real.norm_eq_abs, abs_of_nonneg (le_max_right (V x) 0)]

theorem N_le {V : EuclideanSpace ℝ (Fin 3) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ M, Admissible V M → FiniteDimensional ℝ M ∧ (Module.finrank ℝ M : ℝ) ≤ c) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal c := by
  have h1 : N V ≤ ((⌊c⌋₊ : ℕ) : ℕ∞) := by
    refine iSup₂_le fun M hM => ?_
    obtain ⟨h2, h3⟩ := h M hM
    rw [← Module.finrank_eq_rank ℝ M, Cardinal.toENat_nat]
    exact_mod_cast Nat.le_floor h3
  calc (N V : ℝ≥0∞) ≤ (((⌊c⌋₊ : ℕ) : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h1
    _ = ENNReal.ofReal (⌊c⌋₊ : ℝ) := by rw [ENNReal.ofReal_natCast]; rfl
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (Nat.floor_le hc)

theorem int_nonneg (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) :=
  integral_nonneg fun _ => rpow_nonneg (le_max_right _ _) _

/-- **Theorem 1**: `N(V) ≤ C₀ ∫ V₊^(3/2) dx` with `C₀ = 444925/(1259712 π)`. -/
theorem theorem1 (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞)
      ≤ ENNReal.ofReal (444925 / (1259712 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) :=
  N_le (mul_nonneg (by positivity) (int_nonneg V)) fun M hM =>
    clr_short (hyp hplus hminus).1 (hyp hplus hminus).2 M hM.1 hM.2

/-- **Theorem 1, last sentence**: `C₀` can be replaced by `0.1112`. -/
theorem theorem1' (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (0.1112 * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) :=
  N_le (mul_nonneg (by norm_num) (int_nonneg V)) fun M hM => by
    have h := clr_long (hyp hplus hminus).1 (hyp hplus hminus).2 M hM.1 hM.2
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right long_constant_lt.le (int_nonneg V))⟩

/-- `C₀ < 0.11243` -/
theorem C0_lt : 444925 / (1259712 * π) < 0.11243 := short_constant_lt

end

end BeatLieb
