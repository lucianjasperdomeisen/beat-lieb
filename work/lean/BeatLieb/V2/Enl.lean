module

public import BeatLieb.V2.One
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder

/-!
# The energy tends to zero

`RE S α = α S(α) - (3/2) ∫₀^α S`. For `S = S(·, e)` it converges to `R(α)` as `e → 0`, with a bound.
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology Set intervalIntegral

noncomputable section

namespace EnergyData
variable (A : EnergyData) {a b e : ℝ}

theorem S_nonneg (ha : 0 < a) (he : 0 < e) : 0 ≤ A.S a e := by
  rw [A.S_eq ha he]
  exact setIntegral_nonneg measurableSet_Ioi fun x hx => A.Dp_nonneg ha (he.trans hx)

theorem S_le_S0 (ha : 0 < a) (he : 0 < e) : A.S a e ≤ A.S0 a := by
  rw [A.S_eq ha he, S0]
  exact setIntegral_mono_set (A.Dp_integrable ha)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => A.Dp_nonneg ha hx)
    (Eventually.of_forall fun x hx => he.trans hx)

theorem S_mono (ha : 0 < a) (hab : a ≤ b) (he : 0 < e) : A.S a e ≤ A.S b e := by
  rw [A.S_eq ha he, A.S_eq (ha.trans_le hab) he]
  have h1 : Ioi e ⊆ Ioi 0 := fun x hx => he.trans hx
  exact setIntegral_mono_on ((A.Dp_integrable ha).mono_set h1)
    ((A.Dp_integrable (ha.trans_le hab)).mono_set h1) measurableSet_Ioi
    fun x hx => A.Dp_mono ha hab (h1 hx)

theorem L_nonneg (ha : 0 < a) : 0 ≤ A.L a :=
  setIntegral_nonneg measurableSet_Ioi fun _ hx => A.D_nonneg ha hx

theorem L_le (ha : 0 < a) : A.L a ≤ a * A.S0 a := by
  rw [L, S0, ← MeasureTheory.integral_const_mul]
  exact setIntegral_mono_on (A.D_integrable ha) ((A.Dp_integrable ha).const_mul _) measurableSet_Ioi
    fun x hx => A.D_le ha hx

theorem L_int (ha : 0 < a) : ∫ x in (0 : ℝ)..a, A.S0 x = A.L a := by
  have h1 : Tendsto A.L (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => x * A.S0 a) (𝓝[>] 0) (𝓝 (0 * A.S0 a)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at h2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [self_mem_nhdsWithin] with x hx using A.L_nonneg hx
    · filter_upwards [Ioc_mem_nhdsGT ha] with x hx
      exact (A.L_le hx.1).trans (mul_le_mul_of_nonneg_left (A.S0_mono hx.1 hx.2) hx.1.le)
  have h3 : IntervalIntegrable A.S0 volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    refine Integrable.mono' (g := fun _ => A.S0 a) (integrableOn_const (by simp)) ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable
        (fun x (hx : x ∈ Ioc 0 a) => (A.S0_cont hx.1).continuousWithinAt) measurableSet_Ioc
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (A.S0_nonneg hx.1)]
      exact A.S0_mono hx.1 hx.2
  have h4 := integral_eq_sub_of_hasDerivAt_of_tendsto ha (f := A.L) (f' := A.S0)
    (fun x hx => A.hasDerivAt_L hx.1) h3 h1
    ((A.hasDerivAt_L ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [h4, sub_zero]

end EnergyData

namespace V2

/-- `α S(α) - (3/2) ∫₀^α S` -/
def RE (S : ℝ → ℝ) (α : ℝ) : ℝ := α * S α - 3 / 2 * ∫ x in (0 : ℝ)..α, S x

theorem RE_bdd (A : EnergyData) {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    |RE (fun x => A.S x e) a| ≤ 5 / 2 * (a * A.S0 a) := by
  have h1 : ‖∫ x in (0 : ℝ)..a, A.S x e‖ ≤ A.S0 a * |a - 0| := by
    refine norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le ha.le] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (A.S_nonneg hx.1 he)]
    exact (A.S_le_S0 hx.1 he).trans (A.S0_mono hx.1 hx.2)
  rw [sub_zero, abs_of_pos ha, Real.norm_eq_abs] at h1
  have h2 : |a * A.S a e| ≤ a * A.S0 a := by
    rw [abs_of_nonneg (mul_nonneg ha.le (A.S_nonneg ha he))]
    exact mul_le_mul_of_nonneg_left (A.S_le_S0 ha he) ha.le
  have h3 : |3 / 2 * ∫ x in (0 : ℝ)..a, A.S x e| ≤ 3 / 2 * (A.S0 a * a) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  refine (abs_sub _ _).trans ?_
  change |a * A.S a e| + _ ≤ _
  linarith

theorem RE_lim (A : EnergyData) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun e => RE (fun x => A.S x e) a) (𝓝[>] 0) (𝓝 (a * A.S0 a - 3 / 2 * A.L a)) := by
  rw [← A.L_int ha]
  refine ((A.tendsto_S ha).const_mul a).sub (Tendsto.const_mul _ ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A.S0 a)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [uIoc_of_le ha.le]
    exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc fun x hx y _ hxy =>
      A.S_mono hx.1 hxy he).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le ha.le] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (A.S_nonneg hx.1 he)]
    exact (A.S_le_S0 hx.1 he).trans (A.S0_mono hx.1 hx.2)
  · refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le ha.le] at hx
    exact A.tendsto_S hx.1

end V2

end

end BeatLieb
