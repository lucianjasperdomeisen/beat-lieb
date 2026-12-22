module

public import BeatLieb.Concrete
public import BeatLieb.OpEnergy
public import BeatLieb.OpLemma2
public import BeatLieb.OpLemma3
public import BeatLieb.Spectral
public import BeatLieb.Monotone

/-!
# `S₀(a)/√a` is nondecreasing for actual Schrödinger operators (Step 21)
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate ENNReal

noncomputable section

namespace OpData
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H) {a b α E : ℝ}

theorem Sf_nonneg (hα : 0 ≤ α) (hE : 0 < E) : 0 ≤ O.Sf α E := by
  obtain ⟨ι, b, μ, hμ, _, _, hS⟩ := O.exists_eigen hE
  refine (hS α hα).nonneg fun i => ?_
  have := hμ i
  positivity

theorem Sf_le (hα : 0 ≤ α) (hE : 0 < E) : O.Sf α E ≤ α * (hs (O.Q E)).toReal := by
  obtain ⟨ι, b, μ, hμ, _, h2, hS⟩ := O.exists_eigen hE
  refine hasSum_le (fun i => ?_) (hS α hα) (h2.mul_left α)
  have := hμ i
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

theorem Sf_lip (ha : 0 < a) (hab : a ≤ b) (hE : 0 < E) : O.Sf b E ≤ b / a * O.Sf a E := by
  obtain ⟨ι, B, μ, hμ, _, _, hS⟩ := O.exists_eigen hE
  have hb := ha.trans_le hab
  refine hasSum_le (fun i => ?_) (hS b hb.le) ((hS a ha.le).mul_left (b / a))
  have h0 := hμ i
  have e : b / a * (a * μ i ^ 2 / (1 + a * μ i)) = b * μ i ^ 2 / (1 + a * μ i) := by
    field_simp
  rw [e]
  have h1 : 0 ≤ a * μ i := by positivity
  exact div_le_div_of_nonneg_left (by positivity) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_right hab h0])

/-- `Re Tr GVG` is a squared Hilbert–Schmidt norm. -/
theorem T_eq (hα : 0 ≤ α) (hE : 0 < E) : O.T α E = (hs (O.φ * O.G α E)).toReal := by
  have h1 := Tr_star_mul_self (O.hs_φG hα hE)
  have h2 : star (O.φ * O.G α E) * (O.φ * O.G α E) = O.G α E * O.V * O.G α E := by
    rw [star_mul, O.star_φ, O.star_G hα hE, V]; simp only [mul_assoc]
  rw [T, ← h2, h1, Complex.ofReal_re]

end OpData

theorem toReal_lintegral_sq {f : E3 → ℂ} (hf : Continuous f) :
    (∫⁻ x, ‖f x‖ₑ ^ 2).toReal = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (by fun_prop)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

namespace RT
variable {φ : E3 → ℂ} (h : RT φ) {α E : ℝ}

/-- `∫ V`, with `V = φ²` -/
def intV (φ : E3 → ℂ) : ℝ := ∫ x, ‖φ x‖ ^ 2

theorem intV_nonneg (φ : E3 → ℂ) : 0 ≤ intV φ := integral_nonneg fun x => by positivity

theorem T_zero (hE : 0 < E) : h.op.T 0 E = intV φ / (8 * π) * E ^ (-(1 / 2) : ℝ) := by
  have h1 : hs (h.op.φ * h.op.G 0 E) = ‖gk E‖ₑ ^ 2 * ∫⁻ x, ‖φ x‖ₑ ^ 2 := by
    rw [OpData.G_zero]; exact hs_phi_G0' hE h.sc.bc
  have h2 : (‖gk E‖ₑ ^ 2).toReal = 1 / (8 * π * √E) := by
    rw [← norm_gk_sq hE, ENNReal.toReal_pow, toReal_eNorm]
  rw [h.op.T_eq le_rfl hE, h1, ENNReal.toReal_mul, h2, toReal_lintegral_sq h.sc.bc.cont,
    rpow_neg hE.le, ← sqrt_eq_rpow, ← intV]
  field_simp

theorem Sf_lim (hα : 0 ≤ α) : Tendsto (h.op.Sf α) atTop (𝓝 0) := by
  have h1 : ∀ E, 0 < E → h.op.Sf α E
      ≤ α * (‖h.op.φ‖ ^ 2 * (intV φ / (8 * π) * E ^ (-(1 / 2) : ℝ))) := fun E hE => by
    refine (h.op.Sf_le hα hE).trans (mul_le_mul_of_nonneg_left ?_ hα)
    have h2 : hs (h.op.Q E) ≤ ‖h.op.φ‖ₑ ^ 2 * hs (h.op.φ * h.op.G 0 E) := by
      rw [OpData.G_zero]; exact hs_mul_right _ _
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      (h.op.hs_φG le_rfl hE)) h2
    rwa [ENNReal.toReal_mul, ← h.op.T_eq le_rfl hE, h.T_zero hE, ENNReal.toReal_pow,
      toReal_eNorm] at h3
  have h4 : Tendsto (fun E : ℝ => α * (‖h.op.φ‖ ^ 2 * (intV φ / (8 * π) * E ^ (-(1 / 2) : ℝ))))
      atTop (𝓝 (α * (‖h.op.φ‖ ^ 2 * (intV φ / (8 * π) * 0)))) :=
    (((tendsto_rpow_neg_atTop (by norm_num)).const_mul _).const_mul _).const_mul _
  simp only [mul_zero] at h4
  refine squeeze_zero' ?_ ?_ h4
  · filter_upwards [eventually_gt_atTop 0] with E hE using h.op.Sf_nonneg hα hE
  · filter_upwards [eventually_gt_atTop 0] with E hE using h1 E hE

/-- all hypotheses of the calculus part hold -/
def en : EnergyData where
  D := h.op.D
  Dp := h.op.Dp
  S := h.op.Sf
  f := h.op.f
  K := intV φ / (8 * π)
  D_nonneg ha he := h.op.D_nonneg ha.le he
  D_cont ha he := h.op.differentiableAt_D_E ha.le he
  Dp_cont ha he := (h.op.continuousAt_T_E le_rfl he).sub (h.op.continuousAt_T_E ha.le he)
  Dp_nonneg ha he := h.op.Dp_nonneg ha.le he
  Dp_mono ha hab he := h.op.Dp_mono ha.le (ha.le.trans hab) he hab
  D_conv ha hb he := h.op.D_sub_ge ha hb he
  D_le ha he := h.op.D_le ha he
  Dp_le ha he := (h.op.Dp_le ha.le he).trans (h.T_zero he).le
  S_der ha he := h.op.hasDerivAt_Sf ha.le he
  S_lim ha := h.Sf_lim ha.le
  S_lip ha hab he := h.op.Sf_lip ha hab he
  ray_der {E t} hE ht := by simpa only [mul_one] using h.op.lemma2 zero_le_one hE ht
  ray_mono {E} hE := by simpa only [mul_one] using h.op.monotone_ray zero_le_one hE

/-- **Step 21 for `-Δ + aV`.** `S₀(a)/√a` is nondecreasing, `S₀(a) = ∫₀^∞ D'(a,e) de`. -/
theorem S0_mono : MonotoneOn (fun a => h.en.S0 a / √a) (Ioi 0) := h.en.S0_div_sqrt_mono

end RT

end

end BeatLieb
