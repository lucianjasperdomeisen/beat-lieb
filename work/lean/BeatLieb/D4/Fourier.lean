module

public import BeatLieb.D4.MulOp

/-!
# Fourier multipliers, product rule and modulations on `L²(ℝ⁴; ℂ)`
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory FourierTransform SchwartzMap Real
open scoped ComplexConjugate ENNReal LineDeriv

noncomputable section

/-- the Fourier transform on `L²` -/
def Fo : L2 →L[ℂ] L2 := (Lp.fourierTransformₗᵢ E4 ℂ).toContinuousLinearEquiv
/-- its inverse -/
def Fi : L2 →L[ℂ] L2 := (Lp.fourierTransformₗᵢ E4 ℂ).symm.toContinuousLinearEquiv

theorem Fi_Fo : Fi * Fo = 1 := by
  ext1 f; exact (Lp.fourierTransformₗᵢ E4 ℂ).symm_apply_apply f
theorem Fo_Fi : Fo * Fi = 1 := by
  ext1 f; exact (Lp.fourierTransformₗᵢ E4 ℂ).apply_symm_apply f
theorem Fi_Fo_apply (f : L2) : Fi (Fo f) = f := (Lp.fourierTransformₗᵢ E4 ℂ).symm_apply_apply f
theorem Fo_Fi_apply (f : L2) : Fo (Fi f) = f := (Lp.fourierTransformₗᵢ E4 ℂ).apply_symm_apply f

theorem inner_Fo (f g : L2) : inner ℂ (Fo f) (Fo g) = inner ℂ f g :=
  (Lp.fourierTransformₗᵢ E4 ℂ).inner_map_map f g

theorem star_Fo : star Fo = Fi := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [← inner_Fo, Fo_Fi_apply]

theorem star_Fi : star Fi = Fo := by rw [← star_Fo, star_star]

/-- the Fourier multiplier `m(ξ)` -/
def fm (m : E4 → ℂ) : L2 →L[ℂ] L2 := Fi * mulOp m * Fo

section
variable {m n : E4 → ℂ}

theorem fm_mul (hm : BC m) (hn : BC n) : fm m * fm n = fm fun x => m x * n x := by
  rw [fm, fm, fm, ← mulOp_mul hm hn]
  simp only [mul_assoc]
  rw [← mul_assoc Fo Fi, Fo_Fi, one_mul]

theorem fm_add (hm : BC m) (hn : BC n) : fm m + fm n = fm fun x => m x + n x := by
  rw [fm, fm, fm, ← mulOp_add hm hn, mul_add, add_mul]

theorem fm_sub (hm : BC m) (hn : BC n) : fm m - fm n = fm fun x => m x - n x := by
  rw [fm, fm, fm, ← mulOp_sub hm hn, mul_sub, sub_mul]

theorem fm_smul (c : ℂ) (hm : BC m) : c • fm m = fm fun x => c * m x := by
  rw [fm, fm, ← mulOp_smul c hm]
  ext1 f
  exact (Fi.map_smul c (mulOp m (Fo f))).symm

theorem fm_one : fm (fun _ => 1) = 1 := by rw [fm, mulOp_one, mul_one, Fi_Fo]

theorem star_fm (hm : BC m) : star (fm m) = fm fun x => conj (m x) := by
  rw [fm, star_mul, star_mul, star_Fo, star_Fi, star_mulOp hm, fm, mul_assoc]

end

/-! ### Schwartz functions -/

/-- a Schwartz function as an element of `L²` -/
def em (f : 𝓢(E4, ℂ)) : L2 := f.toLp 2 volume

theorem coeFn_em (f : 𝓢(E4, ℂ)) : em f =ᵐ[volume] f :=
  f.coeFn_toLp (p := 2) two_ne_zero volume

theorem ext_em {A B : L2 →L[ℂ] L2} (h : ∀ f, A (em f) = B (em f)) : A = B := by
  have h1 : DenseRange (toLpCLM ℂ (E := E4) ℂ 2 volume) := denseRange_toLpCLM ENNReal.ofNat_ne_top
  have h2 : (A : L2 → L2) = B := h1.equalizer A.continuous B.continuous (funext h)
  exact ContinuousLinearMap.ext (congrFun h2)

theorem em_add (f g : 𝓢(E4, ℂ)) : em (f + g) = em f + em g := (toLpCLM ℂ ℂ 2 volume).map_add f g

theorem Fo_em (f : 𝓢(E4, ℂ)) : Fo (em f) = em (𝓕 f) := toLp_fourier_eq f
theorem Fi_em (f : 𝓢(E4, ℂ)) : Fi (em f) = em (𝓕⁻ f) := toLp_fourierInv_eq f

theorem mulOp_em {m : E4 → ℂ} (hm : BC m) (ht : m.HasTemperateGrowth) (f : 𝓢(E4, ℂ)) :
    mulOp m (em f) = em (smulLeftCLM ℂ m f) := by
  apply Lp.ext
  filter_upwards [coeFn_mulOp hm (em f), coeFn_em f, coeFn_em (smulLeftCLM ℂ m f)] with x h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply ht, smul_eq_mul]

/-- the `j`-th unit vector -/
def ej (j : Fin 4) : E4 := EuclideanSpace.single j 1

theorem inner_ej (x : E4) (j : Fin 4) : inner ℝ x (ej j) = x j := by
  simp [ej, EuclideanSpace.inner_single_right]

/-! ### The symbols -/

/-- `1/(|2πξ|² + E)` -/
def gs (E : ℝ) (ξ : E4) : ℂ := (((2 * π * ‖ξ‖) ^ 2 + E)⁻¹ : ℝ)
/-- `2πiξⱼ/(|2πξ|² + E)` -/
def ds (j : Fin 4) (E : ℝ) (ξ : E4) : ℂ := (2 * π * Complex.I) * (ξ j * gs E ξ)

section
variable {E : ℝ} (hE : 0 < E)
include hE

theorem BC_gs : BC (gs E) := by
  have h : ∀ ξ : E4, 0 < (2 * π * ‖ξ‖) ^ 2 + E := fun ξ => by positivity
  have hd : Continuous fun ξ : E4 => (2 * π * ‖ξ‖) ^ 2 + E := by fun_prop
  have hc : Continuous fun ξ : E4 => ((2 * π * ‖ξ‖) ^ 2 + E)⁻¹ := hd.inv₀ fun ξ => (h ξ).ne'
  refine ⟨Complex.continuous_ofReal.comp hc, E⁻¹, fun ξ => ?_⟩
  rw [gs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (h ξ))]
  exact inv_anti₀ hE (le_add_of_nonneg_left (by positivity))

theorem BC_ds (j : Fin 4) : BC (ds j E) := by
  have h : ∀ ξ : E4, 0 < (2 * π * ‖ξ‖) ^ 2 + E := fun ξ => by positivity
  refine ⟨continuous_const.mul ((Complex.continuous_ofReal.comp (by fun_prop)).mul (BC_gs hE).cont),
    1 + 1 / E, fun ξ => ?_⟩
  have h1 : |ξ j| ≤ ‖ξ‖ := by simpa using EuclideanSpace.norm_eq ξ ▸ PiLp.norm_apply_le ξ j
  have h2 : ‖ds j E ξ‖ = 2 * π * |ξ j| * ((2 * π * ‖ξ‖) ^ 2 + E)⁻¹ := by
    rw [ds, gs]
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one,
      Complex.norm_ofNat, abs_of_pos pi_pos, abs_of_pos (inv_pos.mpr (h ξ))]
    ring
  rw [h2, ← div_eq_mul_inv, div_le_iff₀ (h ξ)]
  set t := 2 * π * ‖ξ‖ with ht
  have h3 : 2 * π * |ξ j| ≤ t := by rw [ht]; gcongr
  have h4 : (1 + 1 / E) * (t ^ 2 + E) = t ^ 2 + E + t ^ 2 / E + 1 := by field_simp; ring
  rw [h4]
  have h5 : 0 ≤ t ^ 2 / E := by positivity
  nlinarith [sq_nonneg (t - 1)]

theorem temperate_gs : (gs E).HasTemperateGrowth := by
  have h1 := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E4 (-1)).comp
    ((((2 * π / √E) : ℝ) • ContinuousLinearMap.id ℝ E4).hasTemperateGrowth)
  have h2 : gs E = fun ξ => Complex.ofReal (E⁻¹ * ((fun x : E4 => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ∘
      (((2 * π / √E) : ℝ) • ContinuousLinearMap.id ℝ E4)) ξ) := by
    funext ξ
    rw [gs]
    congr 1
    simp only [Function.comp_apply]
    change _ = E⁻¹ * (1 + ‖(2 * π / √E) • ξ‖ ^ 2) ^ (-1 : ℝ)
    have h3 : (‖2 * π / √E‖ * ‖ξ‖) ^ 2 = (2 * π * ‖ξ‖) ^ 2 / E := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hE.le]; ring
    rw [norm_smul, Real.rpow_neg_one, ← mul_inv, h3]
    congr 1
    field_simp
    ring
  rw [h2]
  exact Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const _).mul h1)

end

end

end BeatLieb.D4
