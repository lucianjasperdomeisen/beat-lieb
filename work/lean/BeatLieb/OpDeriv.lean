module

public import BeatLieb.OpMod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Differentiating the resolvent in the coupling and the energy

`Curve a e a' e' t₀` is a differentiable curve `t ↦ (a t, e t)` of couplings and energies.
-/

@[expose] public section

namespace BeatLieb

open Filter Topology

noncomputable section

universe u

theorem TrDiff.congr_ev {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W V : ℝ → H →L[ℂ] H} {W' : H →L[ℂ] H} {t₀ : ℝ} (hW : TrDiff W W' t₀)
    (h : ∀ᶠ t in 𝓝 t₀, V t = W t) : TrDiff V W' t₀ where
  mem := (hW.mem.and h).mono fun t ht => by rw [ht.2]; exact ht.1
  mem' := hW.mem'
  der := hW.der.congr_of_eventuallyEq h
  tr Q Q' hQ := by
    rw [h.self_of_nhds]
    exact (hW.tr Q Q' hQ).congr_of_eventuallyEq (h.mono fun t ht => by simp only [ht])

/-- a differentiable curve of couplings and energies -/
structure Curve (a e : ℝ → ℝ) (a' e' t₀ : ℝ) : Prop where
  da : HasDerivAt a a' t₀
  de : HasDerivAt e e' t₀
  a0 : ∀ᶠ t in 𝓝 t₀, 0 ≤ a t
  e0 : 0 < e t₀

namespace OpData

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H) {a e : ℝ → ℝ} {a' e' t₀ : ℝ}

theorem _root_.BeatLieb.Curve.e_ev (c : Curve a e a' e' t₀) : ∀ᶠ t in 𝓝 t₀, e t₀ / 2 < e t :=
  c.de.continuousAt.eventually (lt_mem_nhds (by have := c.e0; linarith))

theorem _root_.BeatLieb.Curve.zero (c : Curve a e a' e' t₀) : Curve (fun _ => 0) e 0 e' t₀ :=
  ⟨hasDerivAt_const _ _, c.de, Eventually.of_forall fun _ => le_rfl, c.e0⟩

theorem tendsto_G (c : Curve a e a' e' t₀) :
    Tendsto (fun t => O.G (a t) (e t)) (𝓝 t₀) (𝓝 (O.G (a t₀) (e t₀))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e0 := c.e0
  have a00 := c.a0.self_of_nhds
  have ha : Tendsto (fun t => |a t - a t₀|) (𝓝 t₀) (𝓝 0) := by
    simpa using (c.da.continuousAt.tendsto.sub_const (a t₀)).abs
  have he : Tendsto (fun t => |e t - e t₀|) (𝓝 t₀) (𝓝 0) := by
    simpa using (c.de.continuousAt.tendsto.sub_const (e t₀)).abs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun t =>
    |a t - a t₀| * (2 / e t₀ * ‖O.V‖ * ‖O.G (a t₀) (e t₀)‖)
      + |e t - e t₀| * (2 / e t₀ * ‖O.G (a t₀) (e t₀)‖)) ?_ ?_
  · filter_upwards [c.a0, c.e_ev] with t h1 h2
    have h3 : 0 < e t := by linarith
    have h4 : ‖O.G (a t) (e t)‖ ≤ 2 / e t₀ := by
      refine (O.norm_G_le h1 h3).trans ?_
      rw [div_le_div_iff₀ h3 e0]; linarith
    rw [O.resolvent a00 h1 e0 h3, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    gcongr
    · refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
    · refine (norm_mul_le _ _).trans ?_
      gcongr
  · simpa using (ha.mul_const (2 / e t₀ * ‖O.V‖ * ‖O.G (a t₀) (e t₀)‖)).add
      (he.mul_const (2 / e t₀ * ‖O.G (a t₀) (e t₀)‖))

/-- `dG = -G (a' V + e') G` -/
theorem hasDerivAt_G (c : Curve a e a' e' t₀) : HasDerivAt (fun t => O.G (a t) (e t))
    (-((a' : ℂ) • (O.G (a t₀) (e t₀) * O.V * O.G (a t₀) (e t₀))
      + (e' : ℂ) • (O.G (a t₀) (e t₀) * O.G (a t₀) (e t₀)))) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hG := (O.tendsto_G c).mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))
  have ha := (Complex.continuous_ofReal.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp c.da)
  have he := (Complex.continuous_ofReal.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp c.de)
  have h1 := ((ha.smul ((hG.mul_const O.V).mul_const (O.G (a t₀) (e t₀)))).add
    (he.smul (hG.mul_const (O.G (a t₀) (e t₀))))).neg
  refine h1.congr' ?_
  filter_upwards [c.a0.filter_mono nhdsWithin_le_nhds, c.e_ev.filter_mono nhdsWithin_le_nhds]
    with t h2 h3
  have e0 := c.e0
  have h4 : 0 < e t := by linarith
  simp only [slope, vsub_eq_sub, Function.comp_apply, smul_eq_mul]
  rw [O.resolvent c.a0.self_of_nhds h2 e0 h4]
  rw [← Complex.coe_smul (t - t₀)⁻¹, smul_neg, smul_add, smul_smul, smul_smul]
  push_cast
  rfl

/-- `G(t) W G(t)` is a differentiable curve of trace class operators as soon as `G₀ W G₀` is trace
class. -/
theorem trDiff_GWG (c : Curve a e a' e' t₀) {W : H →L[ℂ] H}
    (hW : ∀ {E}, 0 < E → O.G0 E * W * O.G0 E ∈ TC H) :
    TrDiff (fun t => O.G (a t) (e t) * W * O.G (a t) (e t))
      (-((a' : ℂ) • (O.G (a t₀) (e t₀) * O.V * O.G (a t₀) (e t₀))
          + (e' : ℂ) • (O.G (a t₀) (e t₀) * O.G (a t₀) (e t₀))) * W * O.G (a t₀) (e t₀)
        + O.G (a t₀) (e t₀) * W * -((a' : ℂ) • (O.G (a t₀) (e t₀) * O.V * O.G (a t₀) (e t₀))
          + (e' : ℂ) • (O.G (a t₀) (e t₀) * O.G (a t₀) (e t₀)))) t₀ := by
  have hG := O.hasDerivAt_G c
  have hG0 := O.hasDerivAt_G c.zero
  simp only [G_zero] at hG0
  have hac := c.da.ofReal_comp
  have hec := ((c.de.const_sub (e t₀)).ofReal_comp)
  have hl := (hac.smul (hG.mul_const O.V)).const_sub (1 : H →L[ℂ] H)
  have hr := (hac.smul (hG.const_mul O.V)).const_sub (1 : H →L[ℂ] H)
  have hm := (hec.smul hG0).const_add (1 : H →L[ℂ] H)
  have h1 := ((TrDiff.const (hW c.e0) t₀).mul_left (hl.mul hm)).mul_right (hm.mul hr)
  refine (h1.congr_ev ?_).congr_deriv ((hG.mul_const W).mul hG)
  filter_upwards [c.a0, c.e_ev] with t h2 h3
  have e0 := c.e0
  have h4 : 0 < e t := by linarith
  have e1 : O.G0 (e t) = (1 + ((e t₀ - e t : ℝ) : ℂ) • O.G0 (e t)) * O.G0 (e t₀) := by
    have := O.res_G0 h4 e0
    rw [add_mul, one_mul, smul_mul_assoc, ← this]; abel
  have e2 : O.G0 (e t) = O.G0 (e t₀) * (1 + ((e t₀ - e t : ℝ) : ℂ) • O.G0 (e t)) := by
    have := O.res_G0 e0 h4
    rw [mul_add, mul_one, mul_smul_comm]
    have h5 : ((e t₀ - e t : ℝ) : ℂ) • (O.G0 (e t₀) * O.G0 (e t))
        = -(((e t - e t₀ : ℝ) : ℂ) • (O.G0 (e t₀) * O.G0 (e t))) := by push_cast; module
    rw [h5, ← this]; abel
  have e3 : O.G (a t) (e t) = O.Gam' (a t) (e t) * ((1 + ((e t₀ - e t : ℝ) : ℂ) • O.G0 (e t))
      * O.G0 (e t₀)) := by rw [← e1, O.Gam'_G0 h2 h4]
  have e4 : O.G (a t) (e t) = O.G0 (e t₀) * (1 + ((e t₀ - e t : ℝ) : ℂ) • O.G0 (e t))
      * O.Gam (a t) (e t) := by rw [← e2, O.G0_Gam h2 h4]
  conv_lhs => enter [2]; rw [e4]
  conv_lhs => enter [1, 1]; rw [e3]
  simp only [Gam, Gam', Pi.mul_apply, mul_assoc]
  rfl

theorem tc_V {E : ℝ} (hE : 0 < E) : O.G0 E * O.V * O.G0 E ∈ TC H := by
  have h := mul_mem_TC (O.hs_φ hE).star (O.hs_φ hE)
  rw [star_mul, O.star_φ, O.star_G0 hE] at h
  simpa only [V, mul_assoc] using h

/-! ## Step 20: the derivative of `f` along `λ ↦ (λα, λE)` -/

/-- the curve `λ ↦ (λα, λE)` -/
theorem ray {α E l : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (hl : 0 < l) :
    Curve (fun t => t * α) (fun t => t * E) α E l :=
  ⟨by simpa using (hasDerivAt_id l).mul_const α, by simpa using (hasDerivAt_id l).mul_const E,
    (lt_mem_nhds hl).mono fun t ht => mul_nonneg (le_of_lt ht) hα, mul_pos hl hE⟩

/-- `f = ∑ⱼ ‖Cⱼ‖²` at the point `(α, E)` -/
def f (α E : ℝ) : ℝ :=
  ∑ i, (Tr ((α : ℂ) • (O.G α E * O.V1 i * O.G α E) * (α : ℂ) • (O.G α E * O.V1 i * O.G α E))).re

theorem f_eq {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    O.f α E = ∑ i, (O.resAlg hα hE).f i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (Tr (-(O.G α E * ((α : ℂ) • O.V1 i) * O.G α E)
    * -(O.G α E * ((α : ℂ) • O.V1 i) * O.G α E))).re
  simp only [mul_smul_comm, smul_mul_assoc, neg_mul, mul_neg, smul_neg, neg_neg]

end OpData

end

end BeatLieb
