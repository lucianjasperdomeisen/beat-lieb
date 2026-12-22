module

public import BeatLieb.EnergyInst

/-!
# The Birman–Schwinger inequality for functions (Step 3, at energy `E > 0`)

If `∫|∇u|² + E∫|u|² < ∫V|u|²` and `w = φu` (`V = φ²`), then `⟪w, Q_E w⟫ > ‖w‖²`, where
`Q_E = φ(-Δ+E)⁻¹φ`.
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory FourierTransform SchwartzMap Real
open scoped ComplexConjugate ENNReal LineDeriv

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the square root of the symbol of `(-Δ+E)⁻¹` -/
def gh (E : ℝ) (ξ : E3) : ℂ := (√(((2 * π * ‖ξ‖) ^ 2 + E)⁻¹) : ℝ)

/-- `(2π|ξ|)² + E`, the symbol of `-Δ+E` -/
def ps (E : ℝ) (ξ : E3) : ℂ := (((2 * π * ‖ξ‖) ^ 2 + E : ℝ) : ℂ)

section
variable {E : ℝ} (hE : 0 < E)

include hE in
theorem BC_gh : BC (gh E) := by
  have h : ∀ ξ : E3, 0 < (2 * π * ‖ξ‖) ^ 2 + E := fun ξ => by positivity
  have hd : Continuous fun ξ : E3 => (2 * π * ‖ξ‖) ^ 2 + E := by fun_prop
  have hc : Continuous fun ξ : E3 => ((2 * π * ‖ξ‖) ^ 2 + E)⁻¹ := hd.inv₀ fun ξ => (h ξ).ne'
  refine ⟨Complex.continuous_ofReal.comp hc.sqrt, √(E⁻¹), fun ξ => ?_⟩
  rw [gh, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  refine sqrt_le_sqrt (inv_anti₀ hE ?_)
  nlinarith [sq_nonneg (2 * π * ‖ξ‖)]

include hE in
theorem G0op_eq_sq : G0op E = fm (gh E) * fm (gh E) := by
  rw [fm_mul (BC_gh hE) (BC_gh hE), G0op]
  congr 1; funext ξ
  have h : 0 < (2 * π * ‖ξ‖) ^ 2 + E := by positivity
  rw [gh, ← Complex.ofReal_mul, mul_self_sqrt (inv_pos.mpr h).le]
  rfl

include hE in
theorem star_fm_gh : star (fm (gh E)) = fm (gh E) := by
  have h : (fun ξ => conj (gh E ξ)) = gh E := by funext ξ; rw [gh, Complex.conj_ofReal]
  rw [star_fm (BC_gh hE), h]

include hE in
/-- Cauchy–Schwarz for the form `⟪f, (-Δ+E)⁻¹ k⟫` -/
theorem cs_G0 (f k : L2) :
    ‖⟪f, G0op E k⟫‖ ^ 2 ≤ (⟪f, G0op E f⟫).re * (⟪k, G0op E k⟫).re := by
  have h1 : ∀ x y : L2, ⟪x, G0op E y⟫ = ⟪fm (gh E) x, fm (gh E) y⟫ := fun x y => by
    rw [G0op_eq_sq hE]
    have h2 := inner_star_left (fm (gh E)) x (fm (gh E) y)
    rw [star_fm_gh hE] at h2
    exact h2.symm
  rw [h1 f k, h1 f f, h1 k k, OpData.re_inner_self, OpData.re_inner_self, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem temperate_ps : (ps E).HasTemperateGrowth := by
  have h1 : (fun ξ : E3 => ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + E : ℝ)).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq E3)).add
      (Function.HasTemperateGrowth.const _)
  have h2 : ps E = fun ξ => Complex.ofRealCLM (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + E : ℝ)) := by
    funext ξ; simp only [ps, mul_pow, Complex.ofRealCLM_apply]
  rw [h2]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp h1

include hE in
/-- every Schwartz function is `(-Δ+E)⁻¹k` for a Schwartz function `k` -/
theorem exists_pre (u : 𝓢(E3, ℂ)) : ∃ k : 𝓢(E3, ℂ), Gsch E k = u := by
  refine ⟨𝓕⁻ (smulLeftCLM ℂ (ps E) (𝓕 u)), ?_⟩
  rw [Gsch, fourier_fourierInv_eq]
  have h : smulLeftCLM ℂ (gs E) (smulLeftCLM ℂ (ps E) (𝓕 u)) = 𝓕 u := by
    ext ξ
    rw [smulLeftCLM_apply_apply (temperate_gs hE), smulLeftCLM_apply_apply temperate_ps,
      smul_smul, ps, gs_mul hE, one_smul]
  rw [h, fourierInv_fourier_eq]

end

namespace OpData
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `⟪x, G₀x⟫ = ∑ⱼ ‖∂ⱼG₀x‖² + E‖G₀x‖²` -/
theorem energy (O : OpData H) {E : ℝ} (hE : 0 < E) (x : H) :
    (⟪x, O.G0 E x⟫).re = ∑ j, ‖O.D0 j E x‖ ^ 2 + E * ‖O.G0 E x‖ ^ 2 := by
  have h1 := congrArg (fun A : H →L[ℂ] H => (⟪x, A x⟫).re) (O.sum_D0 hE)
  have h2 : ∀ j, ⟪x, (O.D0 j E * O.D0 j E) x⟫ = -((‖O.D0 j E x‖ ^ 2 : ℝ) : ℂ) := fun j => by
    have h3 := inner_star_left (O.D0 j E) x (O.D0 j E x)
    rw [O.star_D0 j hE] at h3
    change ⟪x, O.D0 j E (O.D0 j E x)⟫ = _
    rw [← h3]
    change ⟪-(O.D0 j E x), O.D0 j E x⟫ = _
    rw [inner_neg_left, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h4 : ⟪x, (O.G0 E * O.G0 E) x⟫ = ((‖O.G0 E x‖ ^ 2 : ℝ) : ℂ) := by
    have h3 := inner_star_left (O.G0 E) x (O.G0 E x)
    rw [O.star_G0 hE] at h3
    change ⟪x, O.G0 E (O.G0 E x)⟫ = _
    rw [← h3, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [sum_apply, inner_sum, h2, sub_apply,
    smul_apply, inner_sub_right, inner_smul_right, h4] at h1
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.neg_re,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h1
  linarith

end OpData

namespace RT
variable {φ : E3 → ℂ} (h : RT φ) {E : ℝ}

/-- **Birman–Schwinger.** -/
theorem birman (hE : 0 < E) (u : 𝓢(E3, ℂ))
    (hlt : ∑ j, ‖em (∂_{ej j} u)‖ ^ 2 + E * ‖em u‖ ^ 2 < ‖mulOp φ (em u)‖ ^ 2) :
    ‖mulOp φ (em u)‖ ^ 2 < (⟪mulOp φ (em u), h.op.Q E (mulOp φ (em u))⟫).re := by
  obtain ⟨k, hk⟩ := exists_pre hE u
  have hG : G0op E (em k) = em u := by rw [G0op_em hE, hk]
  have hD : ∀ j, D0op j E (em k) = em (∂_{ej j} u) := fun j => by rw [D0op_em' hE, hk]
  set w := mulOp φ (em u) with hw
  set d := ∑ j, ‖em (∂_{ej j} u)‖ ^ 2 + E * ‖em u‖ ^ 2 with hd
  have hd0 : 0 ≤ d := by positivity
  have h1 : (⟪em k, G0op E (em k)⟫).re = d := by
    have h2 := h.op.energy hE (em k)
    change (⟪em k, G0op E (em k)⟫).re
      = ∑ j, ‖D0op j E (em k)‖ ^ 2 + E * ‖G0op E (em k)‖ ^ 2 at h2
    rw [h2, hG]
    simp only [hD]
    rfl
  have hs : ∀ x y : L2, ⟪mulOp φ x, y⟫ = ⟪x, mulOp φ y⟫ := fun x y => by
    have h2 := inner_star_left (mulOp φ) x y
    rwa [show star (mulOp φ) = mulOp φ from h.op.star_φ] at h2
  have h3 : ⟪mulOp φ w, G0op E (em k)⟫ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [hG, hs, ← hw, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h4 : ⟪mulOp φ w, G0op E (mulOp φ w)⟫ = ⟪w, h.op.Q E w⟫ := by
    rw [hs]; rfl
  have h5 := cs_G0 hE (mulOp φ w) (em k)
  rw [h3, h4, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h5
  set X := (⟪w, h.op.Q E w⟫).re with hX
  have hX0 : 0 ≤ X := h.op.re_inner_Q hE w
  have ht : 0 < ‖w‖ ^ 2 := hd0.trans_lt hlt
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_le_mul hcon le_rfl hd0 ht.le]

end RT

end

end BeatLieb
