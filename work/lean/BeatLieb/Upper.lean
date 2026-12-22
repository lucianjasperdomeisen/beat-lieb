module

public import BeatLieb.Gamma
public import BeatLieb.EInt
public import BeatLieb.EnergyInst
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lieb's upper bound `S₀(a) ≤ √a/(4π) ∫ V^(3/2)` (Steps 11 and 23)

The paper uses the Feynman–Kac formula and Jensen's inequality. Here the resolvent kernel is compared
with the free one at the frozen energy `e + aV(x)` instead.

Since `V = φ²`, the integrand `V^(3/2)` is `|φ|³`.
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate ENNReal

noncomputable section

/-- `∫ V^(3/2)` for `V = φ²` -/
def intV32 (φ : E3 → ℂ) : ℝ := ∫ x, ‖φ x‖ ^ 3

namespace RT
variable {φ : E3 → ℂ} (h : RT φ) {α e a b : ℝ}
include h

/-- `|φ|²` times a continuous function is integrable -/
theorem int_mul {g : E3 → ℝ} (hg : Continuous g) :
    Integrable (fun x => ‖φ x‖ ^ 2 * g x) (volume : Measure E3) := by
  have h1 : HasCompactSupport fun x => ‖φ x‖ ^ 2 :=
    h.sc.supp.norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact (((h.sc.bc.cont.norm).pow 2).mul hg).integrable_of_hasCompactSupport h1.mul_right

theorem int_sq : Integrable (fun x => ‖φ x‖ ^ 2) (volume : Measure E3) := by
  simpa using h.int_mul (g := fun _ => 1) continuous_const

theorem T_zero' (he : 0 < e) : h.op.T 0 e = intV φ * (1 / (8 * π * √e)) := by
  rw [h.T_zero he, rpow_neg he.le, ← sqrt_eq_rpow]; field_simp

/-- `V(x) q(αV(x), e)` as a function of `(x, e)` -/
def FF (φ : E3 → ℂ) (α : ℝ) (p : E3 × ℝ) : ℝ := ‖φ p.1‖ ^ 2 * q (α * ‖φ p.1‖ ^ 2) p.2

theorem Dp_upper {K : ℝ} (hK : 0 ≤ K) (hL : ∀ x y, ‖VV φ y - VV φ x‖ ≤ K * ‖y - x‖)
    (hα : 0 ≤ α) (he : 0 < e) :
    h.op.Dp α e ≤ (∫ x, FF φ α (x, e))
      + α * (K * √3) * intV φ / (4 * π) * e ^ (-2 : ℝ) := by
  have hse : 0 < √e := sqrt_pos.mpr he
  set s := α * (K * √3) / (e * √e) with hs
  have hs0 : 0 ≤ s := by positivity
  set P : E3 → ℝ := fun x => 1 / (8 * π * √(e + α * ‖φ x‖ ^ 2)) with hP
  have hm : ∀ x, 0 < 8 * π * √(e + α * ‖φ x‖ ^ 2) := fun x => by
    have : 0 < e + α * ‖φ x‖ ^ 2 := by positivity
    have := sqrt_pos.mpr this
    positivity
  have hcn : Continuous fun x => ‖φ x‖ := h.sc.bc.cont.norm
  have hd : Continuous fun x => 8 * π * √(e + α * ‖φ x‖ ^ 2) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul (hcn.pow 2))).sqrt
  have hPc : Continuous P := continuous_const.div hd fun x => (hm x).ne'
  have hP0 : ∀ x, 0 ≤ P x := fun x => (one_div_pos.mpr (hm x)).le
  have hP1 : ∀ x, P x ≤ 1 / (8 * π * √e) := fun x => by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : √e ≤ √(e + α * ‖φ x‖ ^ 2) := sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    gcongr
  have hPi := h.int_mul hPc
  have hI0 : 0 ≤ ∫ x, ‖φ x‖ ^ 2 * P x :=
    integral_nonneg fun x => mul_nonneg (by positivity) (hP0 x)
  have hI1 : ∫ x, ‖φ x‖ ^ 2 * P x ≤ intV φ * (1 / (8 * π * √e)) := by
    rw [intV, ← integral_mul_const]
    exact integral_mono hPi (h.int_sq.mul_const _) fun x =>
      mul_le_mul_of_nonneg_left (hP1 x) (by positivity)
  have hT : (1 - 2 * s) * ∫ x, ‖φ x‖ ^ 2 * P x ≤ h.op.T α e := by
    rcases le_or_gt (1 - 2 * s) 0 with h1 | h1
    · exact (mul_nonpos_of_nonpos_of_nonneg h1 hI0).trans (h.op.T_nonneg hα he)
    · rw [h.op.T_eq hα he, h.hs_φG_eq hα he, ← integral_const_mul,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun x => mul_nonneg h1.le (mul_nonneg (by positivity) (hP0 x)))
          (hPi.const_mul _).aestronglyMeasurable]
      refine ENNReal.toReal_mono ?_ (lintegral_mono fun x => ?_)
      · rw [← h.hs_φG_eq hα he]; exact h.op.hs_φG hα he
      · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := h.norm_gam_ge hK hL hα he x
        calc (1 - 2 * s) * (‖φ x‖ ^ 2 * P x) = ‖φ x‖ ^ 2 * (P x * (1 - 2 * s)) := by ring
          _ ≤ ‖φ x‖ ^ 2 * ‖h.gam α e x‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hq : ∫ x, FF φ α (x, e)
      = intV φ * (1 / (8 * π * √e)) - ∫ x, ‖φ x‖ ^ 2 * P x := by
    rw [intV, ← integral_mul_const, ← integral_sub (h.int_sq.mul_const _) hPi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [FF, q, hP]; ring
  have h3 : 2 * s * (intV φ * (1 / (8 * π * √e)))
      = α * (K * √3) * intV φ / (4 * π) * e ^ (-2 : ℝ) := by
    have e1 : e ^ (-2 : ℝ) = (e ^ 2)⁻¹ := by rw [rpow_neg he.le, rpow_two]
    have e2 : e * √e * √e = e ^ 2 := by rw [mul_assoc, mul_self_sqrt he.le, sq]
    have hpi := pi_ne_zero
    rw [e1, ← e2, hs]; field_simp; ring
  rw [OpData.Dp, h.T_zero' he, hq, ← h3]
  have h4 : 2 * s * ∫ x, ‖φ x‖ ^ 2 * P x ≤ 2 * s * (intV φ * (1 / (8 * π * √e))) :=
    mul_le_mul_of_nonneg_left hI1 (by positivity)
  linarith

theorem measurable_FF : Measurable (FF φ α) := by
  have h0 : Measurable fun x : E3 => ‖φ x‖ := h.sc.bc.cont.norm.measurable
  have h1 : Measurable fun p : E3 × ℝ => ‖φ p.1‖ := h0.comp measurable_fst
  have h2 : Measurable fun p : E3 × ℝ => ‖φ p.1‖ ^ 2 := h1.pow_const 2
  have h4 : Measurable fun p : E3 × ℝ => q (α * ‖φ p.1‖ ^ 2) p.2 :=
    measurable_q (h2.const_mul α) measurable_snd
  exact h2.mul h4

omit h in
theorem FF_nonneg (hα : 0 ≤ α) (x : E3) (he : 0 < e) : 0 ≤ FF φ α (x, e) :=
  mul_nonneg (by positivity) (q_nonneg (by positivity) he)

omit h in
theorem FF_inner (hα : 0 ≤ α) (x : E3) :
    ∫ e in Ioi (0 : ℝ), FF φ α (x, e) = √α / (4 * π) * ‖φ x‖ ^ 3 := by
  have hpos : 0 ≤ α * ‖φ x‖ ^ 2 := by positivity
  simp only [FF]
  rw [integral_const_mul, integral_q hpos, sqrt_mul hα, sqrt_sq (norm_nonneg _)]
  ring

theorem FF_integrable (hα : 0 ≤ α) :
    Integrable (FF φ α) ((volume : Measure E3).prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff h.measurable_FF.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x =>
    (q_integrable (by positivity : 0 ≤ α * ‖φ x‖ ^ 2)).const_mul (‖φ x‖ ^ 2), ?_⟩
  have h1 : (fun x => ∫ e in Ioi (0 : ℝ), ‖FF φ α (x, e)‖)
      = fun x => ‖φ x‖ ^ 2 * (√α / (4 * π) * ‖φ x‖) := by
    funext x
    have h2 : ∫ e in Ioi (0 : ℝ), ‖FF φ α (x, e)‖ = ∫ e in Ioi (0 : ℝ), FF φ α (x, e) :=
      setIntegral_congr_fun measurableSet_Ioi fun e he => by
        rw [Real.norm_eq_abs]
        exact abs_of_nonneg (FF_nonneg hα x he)
    rw [h2, FF_inner hα x]; ring
  rw [h1]
  exact h.int_mul (continuous_const.mul h.sc.bc.cont.norm)

theorem main_integrable (hα : 0 ≤ α) :
    IntegrableOn (fun e => ∫ x, FF φ α (x, e)) (Ioi 0) := (h.FF_integrable hα).integral_prod_right

/-- the energy integral of the main term (Tonelli) -/
theorem main_integral (hα : 0 ≤ α) :
    ∫ e in Ioi 0, ∫ x, FF φ α (x, e) = √α / (4 * π) * intV32 φ := by
  rw [← integral_integral_swap (f := fun x e => FF φ α (x, e)) (h.FF_integrable hα)]
  simp only [FF_inner hα]
  rw [integral_const_mul, intV32]

theorem S0_le {K : ℝ} (hK : 0 ≤ K) (hL : ∀ x y, ‖VV φ y - VV φ x‖ ≤ K * ‖y - x‖)
    (hα : 0 < α) (hb : 0 < b) :
    h.en.S0 α ≤ √α / (4 * π) * intV32 φ + intV φ / (4 * π) * b ^ (1 / 2 : ℝ)
      + α * (K * √3) * intV φ / (4 * π) * b⁻¹ := by
  have hi := h.en.Dp_integrable hα
  have hF1 := h.main_integrable hα.le
  have hF2 := h.main_integral hα.le
  have hA := intV_nonneg φ
  rw [EnergyData.S0, ← Ioc_union_Ioi_eq_Ioi hb.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hb.le))]
  have h1 : ∫ e in Ioc 0 b, h.en.Dp α e ≤ intV φ / (4 * π) * b ^ (1 / 2 : ℝ) := by
    have h2 : IntervalIntegrable (fun e : ℝ => e ^ (-(1 / 2) : ℝ)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h3 : IntegrableOn (fun e : ℝ => intV φ / (8 * π) * e ^ (-(1 / 2) : ℝ)) (Ioc 0 b) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp h2).const_mul _
    calc ∫ e in Ioc 0 b, h.en.Dp α e ≤ ∫ e in Ioc 0 b, intV φ / (8 * π) * e ^ (-(1 / 2) : ℝ) :=
          setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) h3 measurableSet_Ioc
            fun e he => h.en.Dp_le hα he.1
      _ = intV φ / (8 * π) * ((b ^ (-(1 / 2) + 1 : ℝ) - 0 ^ (-(1 / 2) + 1 : ℝ)) / (-(1 / 2) + 1)) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hb.le,
            integral_rpow (Or.inl (by norm_num))]
      _ = _ := by
          rw [zero_rpow (by norm_num)]
          norm_num
          ring
  have h2 : ∫ e in Ioi b, h.en.Dp α e ≤ √α / (4 * π) * intV32 φ
      + α * (K * √3) * intV φ / (4 * π) * b⁻¹ := by
    have h3 : IntegrableOn (fun e : ℝ => e ^ (-2 : ℝ)) (Ioi b) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hb
    have h4 : ∫ e in Ioi b, e ^ (-2 : ℝ) = b⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hb]
      norm_num [rpow_neg_one]
    calc ∫ e in Ioi b, h.en.Dp α e
        ≤ ∫ e in Ioi b, ((∫ x, FF φ α (x, e))
          + α * (K * √3) * intV φ / (4 * π) * e ^ (-2 : ℝ)) :=
          setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hb.le))
            ((hF1.mono_set (Ioi_subset_Ioi hb.le)).add (h3.const_mul _)) measurableSet_Ioi
            fun e he => h.Dp_upper hK hL hα.le (hb.trans he)
      _ = (∫ e in Ioi b, ∫ x, FF φ α (x, e))
          + α * (K * √3) * intV φ / (4 * π) * b⁻¹ := by
          rw [integral_add (hF1.mono_set (Ioi_subset_Ioi hb.le)) (h3.const_mul _),
            integral_const_mul, h4]
      _ ≤ _ := by
          refine add_le_add_left ?_ _
          rw [← hF2]
          refine setIntegral_mono_set hF1 ?_ (Eventually.of_forall (Ioi_subset_Ioi hb.le))
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun e he => ?_)
          exact integral_nonneg fun x => FF_nonneg hα.le x he
  linarith

/-- **Lieb's upper bound**: `S₀(a) ≤ √a/(4π) ∫ V^(3/2)` for every `a > 0`. -/
theorem S0_upper (ha : 0 < a) : h.en.S0 a / √a ≤ intV32 φ / (4 * π) := by
  obtain ⟨K, hK, hL⟩ := h.exists_lip
  have hlim : Tendsto (fun β : ℝ => intV32 φ / (4 * π) + intV φ / (4 * π) * β ^ (-(1 / 8) : ℝ)
      + (K * √3) * intV φ / (4 * π) * β ^ (-(1 / 4) : ℝ)) atTop (𝓝 (intV32 φ / (4 * π))) := by
    have h1 := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
      (intV φ / (4 * π))).const_add (intV32 φ / (4 * π))).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
        ((K * √3) * intV φ / (4 * π)))
    simpa using h1
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop a] with β hβ
  have hβ0 := ha.trans_le hβ
  refine (h.S0_mono ha hβ0 hβ).trans ?_
  simp only
  have hs : 0 < √β := sqrt_pos.mpr hβ0
  have h1 := h.S0_le hK hL hβ0 (b := β ^ (3 / 4 : ℝ)) (rpow_pos_of_pos hβ0 _)
  rw [div_le_iff₀ hs]
  refine h1.trans (le_of_eq ?_)
  have e1 : (β ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) = β ^ (-(1 / 8) : ℝ) * √β := by
    rw [sqrt_eq_rpow, ← rpow_mul hβ0.le, ← rpow_add hβ0]; norm_num
  have e2 : β * (β ^ (3 / 4 : ℝ))⁻¹ = β ^ (-(1 / 4) : ℝ) * √β := by
    rw [sqrt_eq_rpow, ← rpow_neg hβ0.le, ← rpow_add hβ0]
    nth_rewrite 1 [← rpow_one β]
    rw [← rpow_add hβ0]; norm_num
  rw [e1]
  linear_combination ((K * √3) * intV φ / (4 * π)) * e2

end RT

end

end BeatLieb
