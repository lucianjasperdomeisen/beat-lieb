module

public import BeatLieb.D4.KTr
public import BeatLieb.D4.Fourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The integral `w(E, k) = ∫ g₀(p)² g₀(p+k) dp` in four dimensions

`w(E, k) ≤ ∫ g₀³ = 1/(32π²E)`, and `E w(E, k) → 0` for `E → 0` if `k ≠ 0`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology Set

noncomputable section

/-- `g₀(p) = 1/((2π|p|)² + E)` -/
def gR (E : ℝ) (p : E4) : ℝ := ((2 * π * ‖p‖) ^ 2 + E)⁻¹

theorem gs_gR (E : ℝ) (p : E4) : gs E p = (gR E p : ℂ) := rfl

/-- antiderivative of `r³/((2πr)²+E)³` -/
def radP (E r : ℝ) : ℝ := (1 - E * ((2 * π * r) ^ 2 + E)⁻¹) ^ 2 / (64 * π ^ 4 * E)

section
variable {E : ℝ} (hE : 0 < E)
include hE

theorem gR_pos (p : E4) : 0 < gR E p := by unfold gR; positivity

theorem continuous_gR : Continuous (gR E) := by
  unfold gR
  exact Continuous.inv₀ (by fun_prop) fun p => by positivity

theorem hasDerivAt_radP (r : ℝ) :
    HasDerivAt (radP E) (r ^ 3 * (((2 * π * r) ^ 2 + E)⁻¹) ^ 3) r := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * π * r) (2 * π) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * π)
  have h3 : HasDerivAt (fun r : ℝ => (2 * π * r) ^ 2 + E) (2 * (2 * π * r) * (2 * π)) r := by
    simpa using (h1.pow 2).add_const E
  have hd : 0 < (2 * π * r) ^ 2 + E := by positivity
  have h4 := ((((h3.inv hd.ne').const_mul E).const_sub 1).pow 2).div_const (64 * π ^ 4 * E)
  refine h4.congr_deriv ?_
  simp only [Pi.inv_apply]
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * π * r) ^ 2 + E := ⟨_, rfl⟩
  rw [← hD] at hd ⊢
  have hpi := pi_ne_zero
  have hE' := hE.ne'
  have hd' := hd.ne'
  have h5 : 1 - E * D⁻¹ = (2 * π * r) ^ 2 * D⁻¹ := by
    field_simp; linarith
  have h6 : D * D⁻¹ = 1 := mul_inv_cancel₀ hd'
  rw [h5]
  field_simp
  linear_combination (64 * π ^ 2 * r ^ 3) * h6

theorem radP_zero : radP E 0 = 0 := by simp [radP, hE.ne']

omit hE in
theorem tendsto_radP : Tendsto (radP E) atTop (𝓝 (1 / (64 * π ^ 4 * E))) := by
  have hpi : 0 < 2 * π := by positivity
  have h1 : Tendsto (fun r : ℝ => (2 * π * r) ^ 2 + E) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_id.const_mul_atTop hpi))
  have h2 := (((tendsto_inv_atTop_zero.comp h1).const_mul E).const_sub 1).pow 2
  have h3 : Tendsto (radP E) atTop (𝓝 ((1 - E * 0) ^ 2 / (64 * π ^ 4 * E))) :=
    h2.div_const (64 * π ^ 4 * E)
  rwa [mul_zero, sub_zero, one_pow] at h3

theorem integrable_gR : Integrable (fun p => gR E p ^ 3) (volume : Measure E4) := by
  refine (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (((2 * π * r) ^ 2 + E)⁻¹) ^ 3)).mpr ?_
  rw [finrank_euclideanSpace_fin]
  exact integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_radP hE x)
    (fun x hx => by have := mem_Ioi.mp hx; positivity) tendsto_radP

/-- `∫ g₀³ = 1/(32π²E)` -/
theorem integral_gR : ∫ p, gR E p ^ 3 = 1 / (32 * π ^ 2 * E) := by
  have h0 : ∫ p, gR E p ^ 3 = ∫ p : E4, (fun r : ℝ => (((2 * π * r) ^ 2 + E)⁻¹) ^ 3) ‖p‖ := rfl
  rw [h0, integral_fun_norm_addHaar volume (fun r : ℝ => (((2 * π * r) ^ 2 + E)⁻¹) ^ 3),
    finrank_euclideanSpace_fin]
  have h1 : (volume : Measure E4).real (Metric.ball 0 1) = π ^ 2 / 2 := by
    have h2 : √π ^ 4 = π ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt pi_pos.le]
    have h3 : Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
      rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial]
      norm_num
    have h4 : (0 : ℝ) ≤ π ^ 2 / 2 := by positivity
    rw [Measure.real, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
      Fintype.card_fin, h2, h3, ENNReal.toReal_ofReal h4]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (((2 * π * y) ^ 2 + E)⁻¹) ^ 3 = 1 / (64 * π ^ 4 * E) := by
    have := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => hasDerivAt_radP hE x)
      (fun x hx => by have := mem_Ioi.mp hx; positivity) tendsto_radP
    rw [radP_zero hE, sub_zero] at this
    exact this
  rw [h1, h2, nsmul_eq_mul, smul_eq_mul]
  have := pi_ne_zero
  have := hE.ne'
  push_cast
  field_simp
  norm_num

end

/-- `w(E, k) = ∫ g₀(p)² g₀(p+k) dp` -/
def wE (E : ℝ) (k : E4) : ℝ := ∫ p, gR E p ^ 2 * gR E (p + k)

theorem amgm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * b ≤ 2 / 3 * a ^ 3 + 1 / 3 * b ^ 3 := by
  have h1 : 0 ≤ (a - b) ^ 2 * (2 * a + b) := by positivity
  nlinarith

section
variable {E : ℝ} (hE : 0 < E)
include hE

theorem gR_young (p k : E4) :
    gR E p ^ 2 * gR E (p + k) ≤ 2 / 3 * gR E p ^ 3 + 1 / 3 * gR E (p + k) ^ 3 :=
  amgm (gR_pos hE p).le (gR_pos hE _).le

theorem integrable_gRk (k : E4) : Integrable (fun p => gR E (p + k) ^ 3) (volume : Measure E4) :=
  (integrable_gR hE).comp_add_right k

theorem integrable_w (k : E4) :
    Integrable (fun p => gR E p ^ 2 * gR E (p + k)) (volume : Measure E4) := by
  refine Integrable.mono' (((integrable_gR hE).const_mul (2 / 3)).add
    ((integrable_gRk hE k).const_mul (1 / 3))) ?_ (Eventually.of_forall fun p => ?_)
  · have := continuous_gR hE
    exact (by fun_prop : Continuous fun p => gR E p ^ 2 * gR E (p + k)).aestronglyMeasurable
  · have h1 := (gR_pos hE p).le
    have h2 := (gR_pos hE (p + k)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact gR_young hE p k

theorem wE_nonneg (k : E4) : 0 ≤ wE E k := integral_nonneg fun p => by
  have h1 := (gR_pos hE p).le
  have h2 := (gR_pos hE (p + k)).le
  simp only [Pi.zero_apply]
  positivity

/-- `w(E, k) ≤ 1/(32π²E)` -/
theorem wE_le (k : E4) : wE E k ≤ 1 / (32 * π ^ 2 * E) := by
  have h1 := integral_mono (integrable_w hE k) (((integrable_gR hE).const_mul (2 / 3)).add
    ((integrable_gRk hE k).const_mul (1 / 3))) fun p => gR_young hE p k
  refine h1.trans (le_of_eq ?_)
  have h2 : ∫ p, gR E (p + k) ^ 3 = ∫ p, gR E p ^ 3 :=
    integral_add_right_eq_self (fun p => gR E p ^ 3) k
  simp only [Pi.add_apply]
  rw [integral_add ((integrable_gR hE).const_mul _) ((integrable_gRk hE k).const_mul _),
    integral_const_mul, integral_const_mul, h2, integral_gR hE]
  ring

/-- `(√E + |p|)^(-5)` -/
theorem scaled : Integrable (fun p : E4 => ((√E + ‖p‖) ^ 5)⁻¹) (volume : Measure E4) ∧
    ∫ p : E4, ((√E + ‖p‖) ^ 5)⁻¹ = (√E)⁻¹ * I5 := by
  have h0 := sqrt_pos.mpr hE
  have h1 : ∀ p : E4, ((√E + ‖p‖) ^ 5)⁻¹ = (√E ^ 5)⁻¹ * br ((√E)⁻¹ • p) := fun p => by
    rw [br, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, ← mul_inv, ← mul_pow]
    congr 2
    field_simp
  simp only [h1]
  constructor
  · exact ((integrable_comp_smul_iff volume br (inv_pos.mpr h0).ne').mpr integrable_br).const_mul _
  · rw [integral_const_mul, Measure.integral_comp_inv_smul]
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [abs_of_pos (by positivity), show ∫ x : E4, br x = I5 from rfl]
    field_simp

theorem gR_le (p : E4) : gR E p ≤ 2 * ((√E + ‖p‖) ^ 2)⁻¹ := by
  have h0 := sqrt_pos.mpr hE
  have h1 := norm_nonneg p
  have h2 : √E ^ 2 = E := sq_sqrt hE.le
  rw [gR, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h3 : ‖p‖ ^ 2 ≤ (2 * π * ‖p‖) ^ 2 := by
    refine pow_le_pow_left₀ h1 ?_ 2
    have : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    exact le_mul_of_one_le_left h1 this
  nlinarith [sq_nonneg (√E - ‖p‖)]

omit hE in
theorem pow5 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 4 * y ^ 2 * (x⁻¹ + y⁻¹) ≤ 2 * (x ^ 5 + y ^ 5) := by
  have h1 : x ^ 4 * y ^ 2 * (x⁻¹ + y⁻¹) = x ^ 3 * y ^ 2 + x ^ 4 * y := by field_simp
  rw [h1]
  rcases le_total x y with h | h
  · have h2 : x ^ 3 * y ^ 2 ≤ y ^ 3 * y ^ 2 := by gcongr
    have h3 : x ^ 4 * y ≤ y ^ 4 * y := by gcongr
    have : 0 ≤ x ^ 5 := by positivity
    nlinarith
  · have h2 : x ^ 3 * y ^ 2 ≤ x ^ 3 * x ^ 2 := by gcongr
    have h3 : x ^ 4 * y ≤ x ^ 4 * x := by gcongr
    have : 0 ≤ y ^ 5 := by positivity
    nlinarith

/-- `E w(E, k) ≤ 32 I₅ √E/|k|` -/
theorem wE_small {k : E4} (hk : k ≠ 0) : E * wE E k ≤ 32 * I5 / ‖k‖ * √E := by
  have h0 := sqrt_pos.mpr hE
  have hk' := norm_pos_iff.mpr hk
  obtain ⟨i1, i2⟩ := scaled hE
  have i3 : Integrable (fun p : E4 => ((√E + ‖p + k‖) ^ 5)⁻¹) (volume : Measure E4) :=
    i1.comp_add_right k
  have i4 : ∫ p : E4, ((√E + ‖p + k‖) ^ 5)⁻¹ = (√E)⁻¹ * I5 := by
    rw [← i2]; exact integral_add_right_eq_self (fun p : E4 => ((√E + ‖p‖) ^ 5)⁻¹) k
  have h1 : ∀ p : E4, gR E p ^ 2 * gR E (p + k)
      ≤ 16 / ‖k‖ * (((√E + ‖p‖) ^ 5)⁻¹ + ((√E + ‖p + k‖) ^ 5)⁻¹) := fun p => by
    set u := √E + ‖p‖ with hu
    set v := √E + ‖p + k‖ with hv
    have u0 : 0 < u := by positivity
    have v0 : 0 < v := by positivity
    have h2 : ‖k‖ ≤ u + v := by
      have : ‖k‖ ≤ ‖p + k‖ + ‖p‖ := by simpa using norm_sub_le (p + k) p
      linarith
    have h3 : gR E p ^ 2 * gR E (p + k) ≤ (2 * (u ^ 2)⁻¹) ^ 2 * (2 * (v ^ 2)⁻¹) := by
      have := gR_le hE p
      have := gR_le hE (p + k)
      have := (gR_pos hE p).le
      have := (gR_pos hE (p + k)).le
      gcongr
    have h4 := pow5 (inv_pos.mpr u0) (inv_pos.mpr v0)
    rw [inv_inv, inv_inv] at h4
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    calc (2 * (u ^ 2)⁻¹) ^ 2 * (2 * (v ^ 2)⁻¹) * ‖k‖ ≤ (2 * (u ^ 2)⁻¹) ^ 2 * (2 * (v ^ 2)⁻¹) * (u + v) := by
          gcongr
      _ = 8 * (u⁻¹ ^ 4 * v⁻¹ ^ 2 * (u + v)) := by ring
      _ ≤ 8 * (2 * (u⁻¹ ^ 5 + v⁻¹ ^ 5)) := by gcongr
      _ = _ := by rw [inv_pow, inv_pow]; ring
  have h2 := integral_mono (integrable_w hE k) ((i1.add i3).const_mul (16 / ‖k‖)) h1
  simp only [Pi.add_apply] at h2
  rw [integral_const_mul, integral_add i1 i3, i2, i4] at h2
  calc E * wE E k ≤ E * (16 / ‖k‖ * ((√E)⁻¹ * I5 + (√E)⁻¹ * I5)) :=
        mul_le_mul_of_nonneg_left h2 hE.le
    _ = 32 * I5 / ‖k‖ * (E * (√E)⁻¹) := by ring
    _ = _ := by
        congr 1
        rw [← div_eq_mul_inv, div_sqrt]

end

theorem wE_lim {k : E4} (hk : k ≠ 0) : Tendsto (fun E => E * wE E k) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun E : ℝ => 32 * I5 / ‖k‖ * √E) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun E : ℝ => 32 * I5 / ‖k‖ * √E) (𝓝 0) (𝓝 (32 * I5 / ‖k‖ * √0)) :=
      (continuous_const.mul continuous_sqrt).tendsto 0
    rw [sqrt_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with E hE
    exact mul_nonneg (mem_Ioi.mp hE).le (wE_nonneg hE k)
  · filter_upwards [self_mem_nhdsWithin] with E hE using wE_small hE hk

end

end BeatLieb.D4
