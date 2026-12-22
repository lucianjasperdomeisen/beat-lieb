module

public import BeatLieb.Fourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# `∫ dξ/((2π|ξ|)²+E)² = 1/(8π√E)`
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology Set

noncomputable section

/-- antiderivative of `r²/((2πr)²+E)²` -/
def radP (E r : ℝ) : ℝ :=
  1 / (16 * π ^ 3) * (arctan (2 * π * r / √E) / √E - 2 * π * r / ((2 * π * r) ^ 2 + E))

theorem hasDerivAt_radP {E : ℝ} (hE : 0 < E) (r : ℝ) :
    HasDerivAt (radP E) (r ^ 2 * (((2 * π * r) ^ 2 + E)⁻¹) ^ 2) r := by
  have hs : 0 < √E := sqrt_pos.mpr hE
  have hsq : √E ^ 2 = E := sq_sqrt hE.le
  have h1 : HasDerivAt (fun r : ℝ => 2 * π * r) (2 * π) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * π)
  have h2 := ((h1.div_const (√E)).arctan).div_const (√E)
  have h3 : HasDerivAt (fun r : ℝ => (2 * π * r) ^ 2 + E) (2 * (2 * π * r) * (2 * π)) r := by
    simpa using (h1.pow 2).add_const E
  have hd : 0 < (2 * π * r) ^ 2 + E := by positivity
  have h4 := h1.div h3 hd.ne'
  refine ((h2.sub h4).const_mul (1 / (16 * π ^ 3))).congr_deriv ?_
  have hd' : 0 < (2 * π * r) ^ 2 + √E ^ 2 := by rw [hsq]; exact hd
  have hpi := pi_ne_zero
  rw [← hsq]
  rw [Real.sqrt_sq hs.le]
  field_simp
  ring

theorem radP_zero (E : ℝ) : radP E 0 = 0 := by simp [radP]

theorem tendsto_radP {E : ℝ} (hE : 0 < E) :
    Tendsto (radP E) atTop (𝓝 (1 / (32 * π ^ 2 * √E))) := by
  have hs : 0 < √E := sqrt_pos.mpr hE
  have hpi : 0 < 2 * π := by positivity
  have h1 : Tendsto (fun r : ℝ => 2 * π * r) atTop atTop := tendsto_id.const_mul_atTop hpi
  have h2 : Tendsto (fun r : ℝ => arctan (2 * π * r / √E)) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp (h1.atTop_div_const hs)
  have h3 : Tendsto (fun r : ℝ => 2 * π * r / ((2 * π * r) ^ 2 + E)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp h1)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      positivity
    · filter_upwards [eventually_gt_atTop 0] with r hr
      have : 0 < 2 * π * r := by positivity
      simp only [Function.comp_apply]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) this]
      nlinarith
  have h4 := ((h2.div_const (√E)).sub h3).const_mul (1 / (16 * π ^ 3))
  have h5 : 1 / (16 * π ^ 3) * (π / 2 / √E - 0) = 1 / (32 * π ^ 2 * √E) := by
    have := pi_ne_zero
    field_simp; ring
  rw [h5] at h4
  exact h4

section
variable {E : ℝ} (hE : 0 < E)
include hE

theorem radial_integrable :
    IntegrableOn (fun r : ℝ => r ^ 2 * (((2 * π * r) ^ 2 + E)⁻¹) ^ 2) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_radP hE x)
    (fun x _ => by positivity) (tendsto_radP hE)

theorem radial_integral :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (((2 * π * r) ^ 2 + E)⁻¹) ^ 2 = 1 / (32 * π ^ 2 * √E) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hasDerivAt_radP hE x)
    (fun x _ => by positivity) (tendsto_radP hE), radP_zero, sub_zero]

omit hE in
theorem norm_gs_sq (ξ : E3) :
    ‖gs E ξ‖ ^ 2 = (fun r : ℝ => (((2 * π * r) ^ 2 + E)⁻¹) ^ 2) ‖ξ‖ := by
  rw [gs, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem integrable_gs_sq : Integrable (fun ξ : E3 => ‖gs E ξ‖ ^ 2) volume := by
  simp_rw [norm_gs_sq]
  refine (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (((2 * π * r) ^ 2 + E)⁻¹) ^ 2)).mpr ?_
  rw [finrank_euclideanSpace_fin]
  exact radial_integrable hE

theorem integral_gs_sq : ∫ ξ : E3, ‖gs E ξ‖ ^ 2 = 1 / (8 * π * √E) := by
  simp_rw [norm_gs_sq]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => (((2 * π * r) ^ 2 + E)⁻¹) ^ 2),
    finrank_euclideanSpace_fin]
  have h1 : (volume : Measure E3).real (Metric.ball 0 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (((2 * π * y) ^ 2 + E)⁻¹) ^ 2
      = 1 / (32 * π ^ 2 * √E) := radial_integral hE
  rw [h1, h2, nsmul_eq_mul, smul_eq_mul]
  have := pi_ne_zero
  have hs : √E ≠ 0 := (sqrt_pos.mpr hE).ne'
  field_simp
  norm_num

theorem memLp_gs : MemLp (gs E) 2 (volume : Measure E3) :=
  (memLp_two_iff_integrable_sq_norm (BC_gs hE).cont.aestronglyMeasurable).mpr (integrable_gs_sq hE)

end

end

end BeatLieb
