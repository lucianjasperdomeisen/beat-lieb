module

public import BeatLieb.Mag.Stat
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A test of the statements with a magnetic field

It is not part of the proof. It guards against a statement that is empty: for every vector potential there are
potentials `V` with the hypotheses of the theorems and `N_A(V) ≥ 1`.
-/

@[expose] public section

namespace BeatLieb.Mag

open MeasureTheory Real
open scoped ContDiff ENNReal Matrix

variable {d ν : ℕ}

theorem covD_smul (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin ν) (Fin ν) ℂ) (j : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν)} (hu : Differentiable ℝ u) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : covD A j (c • u) x = c • covD A j u x := by
  have h1 : fderiv ℝ (c • u) x = c • fderiv ℝ u x := fderiv_const_smul (hu x) c
  rw [covD, covD, h1, smul_sub, Pi.smul_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
    smul_comm Complex.I c]
  rfl

/-- **The statements are not empty**: for every `A` there is a bounded continuous `V ≥ 0` with compact support
and `N_A(V) ≥ 1`. -/
theorem exists_one_le_NA (hν : 0 < ν) (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin ν) (Fin ν) ℂ) :
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ, Continuous V ∧ HasCompactSupport V ∧ (∀ x, 0 ≤ V x) ∧ 1 ≤ NA A V := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := b
  have hf1 : ContDiff ℝ ∞ f := b.contDiff
  have hf2 : HasCompactSupport f := b.hasCompactSupport
  have hf0 : ∀ x, 0 ≤ f x := fun x => b.nonneg
  have hfz : f 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hc3 : HasCompactSupport fun x => f x ^ 3 := hf2.comp_left (g := fun t : ℝ => t ^ 3) (by simp)
  have hI : 0 < ∫ x, f x ^ 3 :=
    (hf1.continuous.pow 3).integral_pos_of_hasCompactSupport_nonneg_ne_zero hc3
      (fun x => pow_nonneg (hf0 x) 3) (x := 0) (by simp only [hfz]; norm_num)
  let e : EuclideanSpace ℂ (Fin ν) := EuclideanSpace.single ⟨0, hν⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν) := fun x => f x • e
  have hu1 : ContDiff ℝ ∞ u := hf1.smul contDiff_const
  have hu2 : HasCompactSupport u := hf2.smul_right
  have hun : ∀ x, ‖u x‖ = f x := fun x => by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
  have hune : u ≠ 0 := fun h => by
    have h1 := hun 0
    rw [h, hfz, Pi.zero_apply, norm_zero] at h1
    exact zero_ne_one h1
  set D := ∫ x, ∑ j, ‖covD A j u x‖ ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  set a := (D + 1) / ∫ x, f x ^ 3 with ha
  have ha0 : 0 < a := by positivity
  let M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν)) := Submodule.span ℂ {u}
  have hM : AdmissibleMag A (fun x => a * f x) M := by
    refine ⟨fun w hw => ?_, fun w hw hne => ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨hu1.const_smul c, hu2.comp_left (g := fun t => c • t) (smul_zero c)⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hc : c ≠ 0 := fun h => hne (by rw [h, zero_smul])
      have e1 : ∀ x, ∑ j, ‖covD A j (c • u) x‖ ^ 2 = ‖c‖ ^ 2 * ∑ j, ‖covD A j u x‖ ^ 2 := fun x => by
        simp only [covD_smul A _ (hu1.differentiable (by simp)), norm_smul, mul_pow, Finset.mul_sum]
      have e2 : ∀ x, a * f x * ‖(c • u) x‖ ^ 2 = a * ‖c‖ ^ 2 * f x ^ 3 := fun x => by
        rw [Pi.smul_apply, norm_smul, hun]; ring
      simp only [e1, e2]
      rw [integral_const_mul, integral_const_mul, ← hD]
      have e3 : a * ‖c‖ ^ 2 * ∫ x, f x ^ 3 = ‖c‖ ^ 2 * (D + 1) := by rw [ha]; field_simp
      rw [e3]
      have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  refine ⟨fun x => a * f x, continuous_const.mul hf1.continuous, hf2.mul_left, fun x =>
    mul_nonneg ha0.le (hf0 x), ?_⟩
  have h5 : Module.finrank ℂ M = 1 := finrank_span_singleton hune
  have h6 : FiniteDimensional ℂ M := FiniteDimensional.of_finrank_pos (by rw [h5]; exact one_pos)
  have h7 : Cardinal.toENat (Module.rank ℂ M) = 1 := by
    rw [← Module.finrank_eq_rank ℂ M, h5]; simp
  exact h7.symm.le.trans (le_iSup₂_of_le M hM le_rfl)

end BeatLieb.Mag
