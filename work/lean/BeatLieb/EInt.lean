module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Elementary integrals over the energy
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology Set

noncomputable section

/-- `1/(8π√e) - 1/(8π√(e+a))` -/
def q (a e : ℝ) : ℝ := 1 / (8 * π * √e) - 1 / (8 * π * √(e + a))

theorem measurable_q {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => q (f x) (g x) := by
  have h1 : Measurable fun x => 8 * π * √(g x) := hg.sqrt.const_mul _
  have h2 : Measurable fun x => 8 * π * √(g x + f x) := (hg.add hf).sqrt.const_mul _
  exact (measurable_const.div h1).sub (measurable_const.div h2)

variable {a : ℝ} (ha : 0 ≤ a)
include ha

theorem q_nonneg {e : ℝ} (he : 0 < e) : 0 ≤ q a e := by
  have hs : 0 < √e := sqrt_pos.mpr he
  have h1 : √e ≤ √(e + a) := sqrt_le_sqrt (by linarith)
  refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
  gcongr

/-- antiderivative of `q a` -/
theorem hasDerivAt_Q {e : ℝ} (he : 0 < e) :
    HasDerivAt (fun e => (√e - √(e + a)) / (4 * π)) (q a e) e := by
  have h1 := Real.hasDerivAt_sqrt he.ne'
  have hea : 0 < e + a := by linarith
  have h2 : HasDerivAt (fun e => √(e + a)) (1 / (2 * √(e + a)) * 1) e :=
    (Real.hasDerivAt_sqrt hea.ne').comp e ((hasDerivAt_id e).add_const a)
  refine ((h1.sub h2).div_const (4 * π)).congr_deriv ?_
  have := (sqrt_pos.mpr he).ne'
  have := (sqrt_pos.mpr hea).ne'
  have := pi_ne_zero
  rw [q]; field_simp; ring

theorem tendsto_Q : Tendsto (fun e => (√e - √(e + a)) / (4 * π)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun e => √e - √(e + a)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun e : ℝ => -(a * (√e)⁻¹)) atTop (𝓝 (-(a * 0))) :=
      ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul a).neg
    rw [mul_zero, neg_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with e he
      have hs : 0 < √e := sqrt_pos.mpr he
      have h3 : √(e + a) ≤ √e + a * (√e)⁻¹ := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (√e + a * (√e)⁻¹) ^ 2 = √e ^ 2 + 2 * a + (a * (√e)⁻¹) ^ 2 := by
          field_simp; ring
        rw [this, sq_sqrt he.le]
        nlinarith [sq_nonneg (a * (√e)⁻¹)]
      linarith
    · filter_upwards with e
      have : √e ≤ √(e + a) := sqrt_le_sqrt (by linarith)
      linarith
  simpa using h1.div_const (4 * π)

omit ha in
theorem Q_cont : ContinuousWithinAt (fun e => (√e - √(e + a)) / (4 * π)) (Ici 0) 0 :=
  Continuous.continuousWithinAt (by fun_prop)

theorem q_integrable : IntegrableOn (q a) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg Q_cont (fun _ he => hasDerivAt_Q ha he)
    (fun _ he => q_nonneg ha he) (tendsto_Q ha)

theorem integral_q : ∫ e in Ioi 0, q a e = √a / (4 * π) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg Q_cont (fun _ he => hasDerivAt_Q ha he)
    (fun _ he => q_nonneg ha he) (tendsto_Q ha)]
  simp; ring

end

end BeatLieb
