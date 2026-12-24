module

public import BeatLieb.D4.FreeOps
public import BeatLieb.D4.Cube

/-!
# The square root of `(-Δ+E)⁻¹` and the energy, in four dimensions
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory FourierTransform SchwartzMap Real
open scoped ComplexConjugate ENNReal LineDeriv

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the square root of the symbol of `(-Δ+E)⁻¹` -/
def gh (E : ℝ) (ξ : E4) : ℂ := (√(((2 * π * ‖ξ‖) ^ 2 + E)⁻¹) : ℝ)

/-- `(2π|ξ|)² + E`, the symbol of `-Δ+E` -/
def ps (E : ℝ) (ξ : E4) : ℂ := (((2 * π * ‖ξ‖) ^ 2 + E : ℝ) : ℂ)

section
variable {E : ℝ} (hE : 0 < E)

include hE in
theorem BC_gh : BC (gh E) := by
  have h : ∀ ξ : E4, 0 < (2 * π * ‖ξ‖) ^ 2 + E := fun ξ => by positivity
  have hd : Continuous fun ξ : E4 => (2 * π * ‖ξ‖) ^ 2 + E := by fun_prop
  have hc : Continuous fun ξ : E4 => ((2 * π * ‖ξ‖) ^ 2 + E)⁻¹ := hd.inv₀ fun ξ => (h ξ).ne'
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

theorem temperate_ps : (ps E).HasTemperateGrowth := by
  have h1 : (fun ξ : E4 => ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + E : ℝ)).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq E4)).add
      (Function.HasTemperateGrowth.const _)
  have h2 : ps E = fun ξ => Complex.ofRealCLM (((2 * π) ^ 2 * ‖ξ‖ ^ 2 + E : ℝ)) := by
    funext ξ; simp only [ps, mul_pow, Complex.ofRealCLM_apply]
  rw [h2]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp h1

include hE in
/-- every Schwartz function is `(-Δ+E)⁻¹k` for a Schwartz function `k` -/
theorem exists_pre (u : 𝓢(E4, ℂ)) : ∃ k : 𝓢(E4, ℂ), Gsch E k = u := by
  refine ⟨𝓕⁻ (smulLeftCLM ℂ (ps E) (𝓕 u)), ?_⟩
  rw [Gsch, fourier_fourierInv_eq]
  have h : smulLeftCLM ℂ (gs E) (smulLeftCLM ℂ (ps E) (𝓕 u)) = 𝓕 u := by
    ext ξ
    rw [smulLeftCLM_apply_apply (temperate_gs hE), smulLeftCLM_apply_apply temperate_ps,
      smul_smul, ps, gs_mul hE, one_smul]
  rw [h, fourierInv_fourier_eq]

end

namespace OpD
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `⟪x, G₀x⟫ = ∑ⱼ ‖∂ⱼG₀x‖² + E‖G₀x‖²` -/
theorem energy (O : OpD H) {E : ℝ} (hE : 0 < E) (x : H) :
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

end OpD

end

end BeatLieb.D4
