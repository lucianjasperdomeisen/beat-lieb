module

public import BeatLieb.OpLemma2

/-!
# The energy functions

`D' = ∂D/∂α = Tr(G₀VG₀) - Tr(GVG)` and `S(α,E) = α Tr(G₀VGV)`, with `∂S/∂E = -D'`.
-/

@[expose] public section

namespace BeatLieb

open Filter Topology Set

noncomputable section

universe u

namespace OpData

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H)

theorem alphaCurve {α E : ℝ} (hα : 0 < α) (hE : 0 < E) :
    Curve (fun t => t) (fun _ => E) 1 0 α :=
  ⟨hasDerivAt_id α, hasDerivAt_const _ _, (lt_mem_nhds hα).mono fun _ h => le_of_lt h, hE⟩

theorem energyCurve {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    Curve (fun _ => α) (fun t => t) 0 1 E :=
  ⟨hasDerivAt_const _ _, hasDerivAt_id E, Eventually.of_forall fun _ => hα, hE⟩

omit [CompleteSpace H] in
theorem re_inner_self (y : H) : (inner ℂ y y).re = ‖y‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- `Re Tr (G V G)` -/
def T (α E : ℝ) : ℝ := (Tr (O.G α E * O.V * O.G α E)).re

/-- `∂D/∂α` -/
def Dp (α E : ℝ) : ℝ := O.T 0 E - O.T α E

/-- `S(α,E) = α Re Tr (G₀VGV)` -/
def Sf (α E : ℝ) : ℝ := α * (Tr (O.G0 E * O.V * O.G α E * O.V)).re

section
variable {α β E : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hE : 0 < E)

include hα hE in
theorem hs_φG : IsHS (O.φ * O.G α E) := by
  rw [← O.G0_Gam hα hE, ← mul_assoc]; exact (O.hs_φ hE).mul_right _

include hα hβ hE in
theorem tc_GVG : O.G α E * O.V * O.G β E ∈ TC H := by
  have h := mul_mem_TC (O.hs_φG hα hE).star (O.hs_φG hβ hE)
  rw [star_mul, O.star_φ, O.star_G hα hE] at h
  simpa only [V, mul_assoc] using h

include hα hβ hE in
theorem G_sub : O.G α E - O.G β E = ((β - α : ℝ) : ℂ) • (O.G α E * O.V * O.G β E) := by
  have h := O.resolvent hβ hα hE hE
  rw [h, sub_self, Complex.ofReal_zero, zero_smul, add_zero, ← neg_smul]
  push_cast; congr 1; ring

include hα hβ hE in
/-- `Tr (GV G' VG) ≥ 0` -/
theorem re_Tr_nonneg : 0 ≤ (Tr (O.G α E * O.V * O.G β E * O.V * O.G α E)).re := by
  refine Tr_re_nonneg ?_ fun x => ?_
  · rw [mul_assoc]; exact TC_mul_right _ (O.tc_GVG hα hβ hE)
  · have h : (O.G α E * O.V * O.G β E * O.V * O.G α E) x
        = (star (O.V * O.G α E)) (O.G β E ((O.V * O.G α E) x)) := by
      rw [star_mul, O.star_V, O.star_G hα hE]
      simp only [mul_assoc]; rfl
    rw [h, inner_star_right]
    exact O.re_inner_G_nonneg hβ hE _

include hα hβ hE in
theorem T_anti (h : α ≤ β) : O.T β E ≤ O.T α E := by
  have h1 : O.G α E * O.V * O.G α E - O.G β E * O.V * O.G β E
      = ((β - α : ℝ) : ℂ) • (O.G α E * O.V * O.G β E * O.V * O.G α E
        + O.G β E * O.V * O.G α E * O.V * O.G β E) := by
    have e : O.G α E * O.V * O.G α E - O.G β E * O.V * O.G β E
        = (O.G α E - O.G β E) * O.V * O.G α E + O.G β E * O.V * (O.G α E - O.G β E) := by
      simp only [sub_mul, mul_sub]; abel
    rw [e, O.G_sub hα hβ hE]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add]
  have h2 : O.T α E - O.T β E = (β - α) * ((Tr (O.G α E * O.V * O.G β E * O.V * O.G α E)).re
      + (Tr (O.G β E * O.V * O.G α E * O.V * O.G β E)).re) := by
    rw [T, T, ← Complex.sub_re, ← map_sub, h1, map_smul, map_add, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.add_re]
  have h3 := O.re_Tr_nonneg hα hβ hE
  have h4 := O.re_Tr_nonneg hβ hα hE
  have h5 : 0 ≤ β - α := by linarith
  nlinarith [mul_nonneg h5 (add_nonneg h3 h4)]

include hα hE in
theorem T_nonneg : 0 ≤ O.T α E := by
  refine Tr_re_nonneg (O.tc_GVG hα hα hE) fun x => ?_
  have h : (O.G α E * O.V * O.G α E) x = (star (O.φ * O.G α E)) ((O.φ * O.G α E) x) := by
    rw [star_mul, O.star_φ, O.star_G hα hE]; rfl
  rw [h, inner_star_right, re_inner_self]; positivity

include hα hE in
theorem Dp_nonneg : 0 ≤ O.Dp α E := sub_nonneg.mpr (O.T_anti le_rfl hα hE hα)

include hα hβ hE in
theorem Dp_mono (h : α ≤ β) : O.Dp α E ≤ O.Dp β E := sub_le_sub_left (O.T_anti hα hβ hE h) _

include hα hE in
theorem Dp_le : O.Dp α E ≤ O.T 0 E := sub_le_self _ (O.T_nonneg hα hE)

include hα hE in
theorem D_nonneg : 0 ≤ O.D α E := by
  refine Tr_re_nonneg (O.N_mem hα hE) fun x => ?_
  have h : O.N α E = ((α ^ 2 : ℝ) : ℂ) • (star (O.V * O.G0 E) * O.G α E * (O.V * O.G0 E)) := by
    rw [O.N_eq hα hE, star_mul, O.star_V, O.star_G0 hE]
    conv_rhs => rw [← O.Gam'_G0 hα hE]
    simp only [smul_mul_assoc, mul_assoc]; push_cast; rfl
  rw [h, smul_ap, inner_smul_right, Complex.re_ofReal_mul, mul_assoc, mul_ap, inner_star_right,
    mul_ap]
  exact mul_nonneg (by positivity) (O.re_inner_G_nonneg hα hE _)

end

/-- like `trDiff_GWG`, with `G₀` on the left -/
theorem trDiff_G0WG {a e : ℝ → ℝ} {a' e' t₀ : ℝ} (c : Curve a e a' e' t₀) {W : H →L[ℂ] H}
    (hW : ∀ {E}, 0 < E → O.G0 E * W * O.G0 E ∈ TC H) :
    TrDiff (fun t => O.G0 (e t) * W * O.G (a t) (e t))
      (-((e' : ℂ) • (O.G0 (e t₀) * O.G0 (e t₀))) * W * O.G (a t₀) (e t₀)
        + O.G0 (e t₀) * W * -((a' : ℂ) • (O.G (a t₀) (e t₀) * O.V * O.G (a t₀) (e t₀))
          + (e' : ℂ) • (O.G (a t₀) (e t₀) * O.G (a t₀) (e t₀)))) t₀ := by
  have hG := O.hasDerivAt_G c
  have hG0 := O.hasDerivAt_G c.zero
  simp only [G_zero, Complex.ofReal_zero, zero_smul, zero_add] at hG0
  have h1 := (O.trDiff_GWG c.zero hW).mul_right
    ((c.da.ofReal_comp.smul (hG.const_mul O.V)).const_sub (1 : H →L[ℂ] H))
  refine (h1.congr_ev ?_).congr_deriv ((hG0.mul_const W).mul hG)
  filter_upwards [c.a0, c.e_ev] with t h2 h3
  have e0 := c.e0
  have h4 : 0 < e t := by linarith
  conv_lhs => rw [← O.G0_Gam h2 h4]
  simp only [G_zero, Gam, mul_assoc]
  rfl

/-- `∂S/∂E = -D'` -/
theorem hasDerivAt_Sf {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    HasDerivAt (fun e => O.Sf α e) (-O.Dp α E) E := by
  have h1 := (O.trDiff_G0WG (energyCurve hα hE) O.tc_V).mul_right (hasDerivAt_const E O.V)
  have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt E h1.hasDerivAt_Tr).const_mul α
  refine h2.congr_deriv ?_
  have hW : O.G0 E * O.V * O.G α E ∈ TC H := by
    have := O.tc_GVG le_rfl hα hE
    rwa [G_zero] at this
  have hW' : O.G α E * O.V * O.G0 E ∈ TC H := by
    have := O.tc_GVG hα le_rfl hE
    rwa [G_zero] at this
  have e1 : Tr (O.G0 E * O.V * O.G α E * O.V * O.G0 E)
      = Tr (O.G0 E * (O.G0 E * O.V * O.G α E * O.V)) := Tr_comm (TC_mul_right _ hW) _
  have e2 : Tr (O.G α E * O.V * O.G0 E * (O.V * O.G α E))
      = Tr (O.G0 E * O.V * O.G α E * (O.G α E * O.V)) := by
    rw [mul_assoc (O.G α E * O.V), ← mul_assoc (O.G0 E), ← Tr_comm hW]
  have e3 : O.G0 E * O.V * O.G0 E - O.G α E * O.V * O.G α E
      = (α : ℂ) • (O.G0 E * O.V * O.G α E * O.V * O.G0 E
        + O.G α E * O.V * O.G0 E * (O.V * O.G α E)) := by
    have : O.G0 E * O.V * O.G0 E - O.G α E * O.V * O.G α E
        = O.G0 E * O.V * (O.G0 E - O.G α E) + (O.G0 E - O.G α E) * O.V * O.G α E := by
      simp only [mul_sub, sub_mul]; abel
    rw [this, O.G0_sub_G hα hE]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add]
  have e4 : O.Dp α E = α * ((Tr (O.G0 E * (O.G0 E * O.V * O.G α E * O.V))).re
      + (Tr (O.G0 E * O.V * O.G α E * (O.G α E * O.V))).re) := by
    rw [Dp, T, T, G_zero, ← Complex.sub_re, ← map_sub, e3, map_smul, map_add, e1, e2, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.add_re]
  rw [e4]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add, mul_zero,
    add_zero, neg_mul, mul_neg, add_mul, map_add, map_neg, Complex.reCLM_apply, mul_assoc]
  ring

theorem hasDerivAt_D_alpha {α E : ℝ} (hα : 0 < α) (hE : 0 < E) :
    HasDerivAt (fun a => O.D a E) (O.Dp α E) α := by
  have h1 := (O.trDiff_N (alphaCurve hα hE)).hasDerivAt_Tr
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt α h1).congr_deriv ?_
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, mul_zero, add_zero,
    sub_zero]
  rw [Dp, T, T, G_zero, map_add, map_neg]
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.neg_re]; ring

theorem differentiableAt_D_E {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    ContinuousAt (fun e => O.D α e) E :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt E
    (O.trDiff_N (energyCurve hα hE)).hasDerivAt_Tr).continuousAt

theorem continuousAt_T_E {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    ContinuousAt (fun e => O.T α e) E :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt E
    (O.trDiff_GWG (energyCurve hα hE) O.tc_V).hasDerivAt_Tr).continuousAt

/-- convexity of `D` in the coupling -/
theorem D_sub_ge {α β E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hE : 0 < E) :
    (β - α) * O.Dp α E ≤ O.D β E - O.D α E := by
  have key : ∀ {a b : ℝ}, 0 < a → a < b → ∃ c ∈ Ioo a b, O.D b E - O.D a E = (b - a) * O.Dp c E := by
    intro a b ha hab
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun a => O.D a E) (fun a => O.Dp a E) hab
      (fun x hx => (O.hasDerivAt_D_alpha (lt_of_lt_of_le ha hx.1) hE).continuousAt.continuousWithinAt)
      (fun x hx => O.hasDerivAt_D_alpha (ha.trans hx.1) hE)
    refine ⟨c, hc, ?_⟩
    rw [h, mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]
  rcases lt_trichotomy α β with h | h | h
  · obtain ⟨c, hc, h1⟩ := key hα h
    rw [h1]
    exact mul_le_mul_of_nonneg_left (O.Dp_mono hα.le (hα.trans hc.1).le hE hc.1.le) (by linarith)
  · simp [h]
  · obtain ⟨c, hc, h1⟩ := key hβ h
    have h2 := O.Dp_mono (hβ.trans hc.1).le hα.le hE hc.2.le
    nlinarith

theorem tendsto_D_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (fun a => O.D a E) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc⟩ := exists_Tr_bound (O.tc_V hE)
  set K := ‖O.G0 E * O.V‖ * (‖(1 : H →L[ℂ] H)‖ + 1 / E * ‖O.V‖) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : Tendsto (fun a : ℝ => |c| * (a ^ 2 * K)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => |c| * (a ^ 2 * K)) (𝓝 0) (𝓝 (|c| * ((0 : ℝ) ^ 2 * K))) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h1
  have h01 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  filter_upwards [h01] with a ha
  have ha0 := ha.1.le
  rw [D, O.N_eq ha0 hE, ← Tr_comm (O.tc_V hE)]
  refine (Complex.abs_re_le_norm _).trans ((hc _).trans ?_)
  have h2 : ‖((a : ℂ) ^ 2) • (O.G0 E * O.V * O.Gam' a E)‖ ≤ a ^ 2 * K := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Gam']
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
    calc a * ‖O.G a E * O.V‖ ≤ 1 * (1 / E * ‖O.V‖) := by
          refine mul_le_mul ha.2.le ((norm_mul_le _ _).trans ?_) (norm_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_right (O.norm_G_le ha0 hE) (norm_nonneg _)
      _ = _ := one_mul _
  calc c * _ ≤ |c| * _ := mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)

theorem D_le {α E : ℝ} (hα : 0 < α) (hE : 0 < E) : O.D α E ≤ α * O.Dp α E := by
  have h1 : Tendsto (fun a => O.D a E + (α - a) * O.Dp α E) (𝓝[>] 0)
      (𝓝 (0 + (α - 0) * O.Dp α E)) := by
    refine (O.tendsto_D_zero hE).add (Tendsto.mul_const _ ?_)
    exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  rw [zero_add, sub_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have := O.D_sub_ge hα ha hE
  linarith

end OpData

end

end BeatLieb
