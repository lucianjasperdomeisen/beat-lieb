module

public import BeatLieb.V2.Link

/-!
# `R(a) = a S₀(a) - (3/2) L(a) = ½ ∫₀^∞ f(a,x) dx`
-/

@[expose] public section

namespace BeatLieb

open Set Filter Topology MeasureTheory Real

noncomputable section

namespace EnergyData
variable (A : EnergyData) {a : ℝ}

/-- tangent line inequality for `μ ↦ sig E μ` -/
theorem sig_tangent {E m ν : ℝ} (hE : 0 < E) (hm : 0 < m) (hν : 0 < ν) :
    A.sig E m + -(1 / 3) * (lam m * A.f (lam m) (lam m * E)) * (ν - m) ≤ A.sig E ν := by
  have hc := A.convex_sig hE
  have hd := A.hasDerivAt_sig hE hm
  rcases lt_trichotomy m ν with h | rfl | h
  · have h1 := hc.le_slope_of_hasDerivAt (mem_Ioi.mpr hm) (mem_Ioi.mpr hν) h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith
  · simp
  · have h1 := hc.slope_le_of_hasDerivAt (mem_Ioi.mpr hν) (mem_Ioi.mpr hm) h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    linarith

theorem aesm_ray {m : ℝ} (hm : 0 < m) :
    AEStronglyMeasurable (fun E => lam m * A.f (lam m) (lam m * E)) (volume.restrict (Ioi 0)) := by
  have hs : ∀ n : ℕ, AEStronglyMeasurable
      (fun E => -3 * (((n : ℝ) + 1) * (A.sig E (m + 1 / ((n : ℝ) + 1)) - A.sig E m)))
      (volume.restrict (Ioi 0)) := fun n =>
    ((((A.sig_integrable (μ := m + 1 / ((n : ℝ) + 1)) (by positivity)).sub
      (A.sig_integrable hm)).const_mul _).const_mul _).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hs ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E hE => ?_)
  have hd := (A.hasDerivAt_sig (mem_Ioi.mp hE) hm).tendsto_slope_zero_right
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by rw [mem_Ioi]; positivity⟩
  have h2 := (hd.comp h1).const_mul (-3)
  refine h2.congr' ?_ |>.trans (le_of_eq ?_)
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv]
  · congr 1; ring

theorem ray_integrable {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun E => lam m * A.f (lam m) (lam m * E)) (Ioi 0) := by
  have h1 := ((A.sig_integrable hm).sub (A.sig_integrable (μ := 2 * m) (by positivity))).const_mul
    (3 / m)
  have h2 := ((A.sig_integrable (μ := m / 2) (by positivity)).sub (A.sig_integrable hm)).const_mul
    (6 / m)
  refine Integrable.mono' (h1.norm.add h2.norm) (A.aesm_ray hm) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun E hE => ?_)
  have t1 := A.sig_tangent (mem_Ioi.mp hE) hm (ν := 2 * m) (by positivity)
  have t2 := A.sig_tangent (mem_Ioi.mp hE) hm (ν := m / 2) (by positivity)
  set G := lam m * A.f (lam m) (lam m * E)
  have u1 : 3 / m * (A.sig E m - A.sig E (2 * m)) ≤ G := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]; linarith
  have u2 : G ≤ 6 / m * (A.sig E (m / 2) - A.sig E m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
  simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · have := neg_abs_le (3 / m * (A.sig E m - A.sig E (2 * m)))
    have := abs_nonneg (6 / m * (A.sig E (m / 2) - A.sig E m))
    linarith
  · have := le_abs_self (6 / m * (A.sig E (m / 2) - A.sig E m))
    have := abs_nonneg (3 / m * (A.sig E m - A.sig E (2 * m)))
    linarith

theorem f_integrable (ha : 0 < a) : IntegrableOn (A.f a) (Ioi 0) := by
  have hm : (0 : ℝ) < a ^ (-(3 / 2) : ℝ) := rpow_pos_of_pos ha _
  have h1 := A.ray_integrable hm
  rw [lam_inv ha] at h1
  have h2 := (h1.const_mul a⁻¹).congr (g := fun E => A.f a (a * E))
    (Eventually.of_forall fun E => by field_simp)
  have h3 := (integrableOn_Ioi_comp_mul_left_iff (A.f a) 0 ha).mp h2
  rwa [mul_zero] at h3

/-- **`a S₀(a) - (3/2) L(a) = ½ ∫₀^∞ f(a,x) dx`** -/
theorem R_eq (ha : 0 < a) :
    a * A.S0 a - 3 / 2 * A.L a = 1 / 2 * ∫ x in Ioi 0, A.f a x := by
  set m : ℝ := a ^ (-(3 / 2) : ℝ) with hmd
  have hm : 0 < m := rpow_pos_of_pos ha _
  have hl : lam m = a := lam_inv ha
  set I := ∫ x in Ioi 0, A.f a x with hI
  have h1 : ∫ E in Ioi 0, lam m * A.f (lam m) (lam m * E) = I := by
    rw [hl, integral_const_mul, integral_comp_mul_left_Ioi (A.f a) 0 ha, mul_zero, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have h2 : ∀ ν, 0 < ν → m * A.L (lam m) + -(1 / 3) * I * (ν - m) ≤ ν * A.L (lam ν) := by
    intro ν hν
    rw [← A.integral_sig hm, ← A.integral_sig hν, ← h1]
    have e1 : -(1 / 3) * (∫ E in Ioi 0, lam m * A.f (lam m) (lam m * E)) * (ν - m)
        = ∫ E in Ioi 0, -(1 / 3) * (lam m * A.f (lam m) (lam m * E)) * (ν - m) := by
      rw [integral_mul_const]
      exact congrArg (· * (ν - m)) (integral_const_mul _ _).symm
    rw [e1, ← integral_add (A.sig_integrable hm) (((A.ray_integrable hm).const_mul _).mul_const _)]
    exact setIntegral_mono_on ((A.sig_integrable hm).add
      (((A.ray_integrable hm).const_mul _).mul_const _)) (A.sig_integrable hν) measurableSet_Ioi
      fun E hE => A.sig_tangent (mem_Ioi.mp hE) hm hν
  have h3 : HasDerivAt (fun ν => ν * A.L (lam ν) + 1 / 3 * I * ν)
      (A.L (lam m) - 2 / 3 * (lam m * A.S0 (lam m)) + 1 / 3 * I * 1) m :=
    (A.hasDerivAt_Psi hm).add ((hasDerivAt_id m).const_mul _)
  have h4 : IsLocalMin (fun ν => ν * A.L (lam ν) + 1 / 3 * I * ν) m := by
    filter_upwards [lt_mem_nhds hm] with ν hν
    have := h2 ν hν
    linarith
  have h5 := h4.hasDerivAt_eq_zero h3
  rw [hl] at h5
  linarith

end EnergyData

end

end BeatLieb
