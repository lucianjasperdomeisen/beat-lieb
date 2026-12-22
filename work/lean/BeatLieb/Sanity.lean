module

public import BeatLieb.Theorem1
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests of the statement of Theorem 1

They are not part of the proof. They guard against a statement that is empty or wrongly normalised:
there are potentials with `N(V) ≥ 1`, a ball has the volume `4πr³/3`, and `|∇u|² = ∑ⱼ (∂ⱼu)²`.
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Set
open scoped ContDiff Gradient

theorem hypotheses_satisfiable : ∃ (V : E3 → ℝ) (S : Submodule ℝ (E3 → ℝ)),
    LocallyIntegrable V volume ∧
    Integrable (fun x => max (V x) 0 ^ (3 / 2 : ℝ)) (volume : Measure E3) ∧
    (∀ u ∈ S, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    (∀ u ∈ S, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2) ∧
    Module.finrank ℝ S = 1 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : E3 → ℝ := b
  have hf1 : ContDiff ℝ ∞ f := b.contDiff
  have hf2 : HasCompactSupport f := b.hasCompactSupport
  have hf0 : ∀ x, 0 ≤ f x := fun x => b.nonneg
  have hfz : f 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hfne : f ≠ 0 := fun h => by rw [h] at hfz; simp at hfz
  have hc3 : HasCompactSupport fun x => f x ^ 3 :=
    hf2.comp_left (g := fun t : ℝ => t ^ 3) (by simp)
  have hI : 0 < ∫ x, f x ^ 3 :=
    (hf1.continuous.pow 3).integral_pos_of_hasCompactSupport_nonneg_ne_zero hc3
      (fun x => pow_nonneg (hf0 x) 3) (x := 0) (by simp only [hfz]; norm_num)
  set D := ∫ x, ‖∇ f x‖ ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => by positivity
  set A := (D + 1) / ∫ x, f x ^ 3 with hA
  have hA0 : 0 < A := by positivity
  have hVc : Continuous fun x => A * f x := continuous_const.mul hf1.continuous
  refine ⟨fun x => A * f x, Submodule.span ℝ {f}, hVc.locallyIntegrable, ?_, ?_, ?_,
    finrank_span_singleton hfne⟩
  · have h1 : Continuous fun x => max (A * f x) 0 ^ (3 / 2 : ℝ) :=
      (hVc.max continuous_const).rpow_const fun x => Or.inr (by norm_num)
    have h2 : HasCompactSupport fun x => max (A * f x) 0 ^ (3 / 2 : ℝ) :=
      hf2.comp_left (g := fun t : ℝ => max (A * t) 0 ^ (3 / 2 : ℝ))
        (by simp only [mul_zero, max_self]; exact zero_rpow (by norm_num))
    exact h1.integrable_of_hasCompactSupport h2
  · intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨hf1.const_smul c, hf2.comp_left (g := fun t : ℝ => c • t) (by simp)⟩
  · intro u hu hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc : c ≠ 0 := fun h => hne (by rw [h, zero_smul])
    have hdf : Differentiable ℝ f := hf1.differentiable (by simp)
    have e1 : ∀ x, ‖∇ (c • f) x‖ ^ 2 = c ^ 2 * ‖∇ f x‖ ^ 2 := fun x => by
      rw [← sum_sq_fderiv, ← sum_sq_fderiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_const_smul (hdf x)]
      change (c * fderiv ℝ f x (ej j)) ^ 2 = _
      ring
    have e2 : ∀ x, A * f x * (c • f) x ^ 2 = A * c ^ 2 * f x ^ 3 := fun x => by
      change A * f x * (c * f x) ^ 2 = _
      ring
    simp only [e1, e2]
    rw [integral_const_mul, integral_const_mul, ← hD]
    have e3 : A * c ^ 2 * ∫ x, f x ^ 3 = c ^ 2 * (D + 1) := by rw [hA]; field_simp
    rw [e3]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- There are potentials with the hypotheses of Theorem 1 and `N(V) ≥ 1`. -/
theorem exists_one_le_N : ∃ V : E3 → ℝ,
    MemLp (fun x => max (V x) 0) (3 / 2) volume ∧
    LocallyIntegrable (fun x => max (-V x) 0) volume ∧ 1 ≤ N V := by
  obtain ⟨V, S, h1, h2, h3, h4, h5⟩ := hypotheses_satisfiable
  have h32 : ((3 / 2 : ENNReal)).toReal = 3 / 2 := by norm_num
  have hm : AEStronglyMeasurable V (volume : Measure E3) := h1.aestronglyMeasurable
  refine ⟨V, ?_, ?_, ?_⟩
  · have h8 : AEStronglyMeasurable (fun x => max (V x) 0) (volume : Measure E3) :=
      hm.sup aestronglyMeasurable_const
    have h9 : (3 / 2 : ENNReal) ≠ ⊤ := by finiteness
    rw [← integrable_norm_rpow_iff h8 (by norm_num) h9]
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [h32, Real.norm_eq_abs, abs_of_nonneg (le_max_right (V x) 0)]
  · refine h1.mono (hm.neg.sup aestronglyMeasurable_const) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  · have h6 : FiniteDimensional ℝ S := FiniteDimensional.of_finrank_pos (by rw [h5]; exact one_pos)
    have h7 : Cardinal.toENat (Module.rank ℝ S) = 1 := by
      rw [← Module.finrank_eq_rank ℝ S, h5]; simp
    calc (1 : ℕ∞) = Cardinal.toENat (Module.rank ℝ S) := h7.symm
      _ ≤ N V := le_iSup₂_of_le S ⟨h3, h4⟩ le_rfl

/-- The measure in the integrals is the usual volume. -/
theorem volume_of_ball (x : E3) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (π * 4 / 3) :=
  EuclideanSpace.volume_ball_fin_three x r

/-- `|∇u|²` is the sum of the squares of the partial derivatives. -/
theorem norm_sq_gradient (u : E3 → ℝ) (x : E3) :
    ‖∇ u x‖ ^ 2 = ∑ j : Fin 3, (fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2 :=
  (sum_sq_fderiv u x).symm

end BeatLieb
