module

public import BeatLieb.Green

/-!
# `‖(yⱼ-xⱼ) g_{E,x}‖ ≤ ‖g_{E,x}‖/√E`, and the commutator error for a Lipschitz potential
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

section
variable {E : ℝ} (hE : 0 < E) (j : Fin 3)
include hE

theorem norm_gs_le (ξ : E3) : ‖gs E ξ‖ ≤ 1 / E := by
  have h : 0 < (2 * π * ‖ξ‖) ^ 2 + E := by positivity
  rw [gs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_eq_one_div]
  exact one_div_le_one_div_of_le hE (by nlinarith [sq_nonneg (2 * π * ‖ξ‖)])

theorem norm_ds_le (ξ : E3) : ‖ds j E ξ‖ ≤ 1 / (2 * √E) := by
  have h : 0 < (2 * π * ‖ξ‖) ^ 2 + E := by positivity
  have hs : 0 < √E := sqrt_pos.mpr hE
  have hsq : √E ^ 2 = E := sq_sqrt hE.le
  have h1 : |ξ j| ≤ ‖ξ‖ := by simpa using EuclideanSpace.norm_eq ξ ▸ PiLp.norm_apply_le ξ j
  have h2 : ‖ds j E ξ‖ = 2 * π * |ξ j| * ((2 * π * ‖ξ‖) ^ 2 + E)⁻¹ := by
    rw [ds, gs]
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one,
      Complex.norm_ofNat, abs_of_pos pi_pos, abs_of_pos (inv_pos.mpr h)]
    ring
  rw [h2, ← div_eq_mul_inv, div_le_div_iff₀ h (by positivity)]
  set t := 2 * π * ‖ξ‖ with ht
  have h3 : 2 * π * |ξ j| ≤ t := by rw [ht]; gcongr
  nlinarith [sq_nonneg (t - √E), mul_le_mul_of_nonneg_right h3 hs.le]

theorem norm_gs_shift_sub (h : ℝ) (ξ : E3) :
    ‖gs E (ξ - aj j h) - gs E ξ‖ ≤ (|h| / √E + h ^ 2 / E) * ‖gs E ξ‖ := by
  have hs : 0 < √E := sqrt_pos.mpr hE
  have h1 : gs E (ξ - aj j h) - gs E ξ
      = ((-(2 * h * I)) * ds j E (ξ - aj j h) + (h : ℂ) ^ 2 * gs E (ξ - aj j h)) * gs E ξ := by
    have h2 := gs_shift hE j h ξ
    rw [ms] at h2
    linear_combination h2
  rw [h1, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · have h2 : ‖(-(2 * (h : ℂ) * I))‖ = 2 * |h| := by simp
    rw [norm_mul, h2]
    calc 2 * |h| * ‖ds j E (ξ - aj j h)‖ ≤ 2 * |h| * (1 / (2 * √E)) := by
          gcongr; exact norm_ds_le hE j _
      _ = |h| / √E := by field_simp
  · have h2 : ‖(h : ℂ) ^ 2‖ = h ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_mul, h2]
    calc h ^ 2 * ‖gs E (ξ - aj j h)‖ ≤ h ^ 2 * (1 / E) := by
          gcongr; exact norm_gs_le hE _
      _ = h ^ 2 / E := by ring

theorem norm_Ta_sub (h : ℝ) :
    ‖Ta (aj j h) (gk E) - gk E‖ ≤ (|h| / √E + h ^ 2 / E) * ‖gk E‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (Ta (aj j h) (gk E)) (gk E), coeFn_Ta (aj j h) (gk E),
    ae_sub (aj j h) (coeFn_gk hE), coeFn_gk hE] with ξ h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]
  exact norm_gs_shift_sub hE j h ξ

theorem norm_chi_sub (h : ℝ) (x : E3) :
    ‖mulOp (chi (aj j h)) (gr E x) - chi (aj j h) x • gr E x‖
      ≤ (|h| / √E + h ^ 2 / E) * ‖gk E‖ := by
  rw [gr, chi_Ke, ← smul_sub, ← Ke_sub, norm_smul, norm_chi, one_mul, norm_Ke]
  exact norm_Ta_sub hE j h

omit hE in
theorem chi_aj (h : ℝ) (y : E3) : chi (aj j h) y = Complex.exp ((h * y j : ℝ) * I) := by
  rw [chi, aj, real_inner_smul_left, real_inner_comm, inner_ej]
  congr 3
  have := pi_ne_zero
  field_simp

omit hE in
theorem tendsto_chi_slope (x y : E3) : Tendsto
    (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
      (chi (aj j (1 / ((n : ℝ) + 1))) y - chi (aj j (1 / ((n : ℝ) + 1))) x))
    atTop (𝓝 (I * ((y j - x j : ℝ) : ℂ))) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun h : ℝ => Complex.exp ((h * s : ℝ) * I)) (I * s) 0 := by
    intro s
    have h2 : HasDerivAt (fun h : ℝ => ((h * s : ℝ) : ℂ) * I) (((1 * s : ℝ) : ℂ) * I) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const s).ofReal_comp).mul_const I
    have h3 := h2.cexp
    refine h3.congr_deriv ?_
    simp; ring
  have h4 := ((h1 (y j)).sub (h1 (x j))).tendsto_slope_zero
  have h5 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne'⟩
  have h6 := h4.comp h5
  have e : I * (y j : ℂ) - I * (x j : ℂ) = I * ((y j - x j : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h6
  refine h6.congr fun n => ?_
  simp only [Function.comp_apply, Pi.sub_apply, chi_aj, zero_add, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, sub_self, sub_zero]
  rw [← Complex.coe_smul, smul_eq_mul, Complex.ofReal_inv]

/-- `∫ |yⱼ-xⱼ|² |g_{E,x}(y)|² dy ≤ ‖g_{E,x}‖²/E` (Fatou) -/
theorem lintegral_pos_le (x : E3) :
    ∫⁻ y, ‖((y j - x j : ℝ) : ℂ) * gr E x y‖ₑ ^ 2 ≤ ENNReal.ofReal (‖gk E‖ ^ 2 / E) := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : ∀ n, 0 < t n := fun n => by positivity
  let F : ℕ → E3 → ℝ≥0∞ := fun n y =>
    ‖((t n : ℝ) : ℂ)⁻¹ * (chi (aj j (t n)) y - chi (aj j (t n)) x) * gr E x y‖ₑ ^ 2
  have hm : ∀ n, AEMeasurable (F n) volume := fun n => by
    have h1 : AEStronglyMeasurable (fun y => ((t n : ℝ) : ℂ)⁻¹ *
        (chi (aj j (t n)) y - chi (aj j (t n)) x) * gr E x y) (volume : Measure E3) :=
      ((continuous_const.mul ((BC_chi _).cont.sub continuous_const)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable _)
    exact h1.eNorm.pow_const 2
  have hlim : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (‖((y j - x j : ℝ) : ℂ) * gr E x y‖ₑ ^ 2)) := by
    intro y
    have h1 := ((tendsto_chi_slope j x y).mul_const (gr E x y)).eNorm
    have h2 : ‖I * ((y j - x j : ℝ) : ℂ) * gr E x y‖ₑ = ‖((y j - x j : ℝ) : ℂ) * gr E x y‖ₑ := by
      rw [mul_assoc, ← ofReal_norm, norm_mul, Complex.norm_I, one_mul, ofReal_norm]
    rw [h2] at h1
    exact ((ENNReal.continuous_pow 2).tendsto _).comp h1
  have hF : ∀ n, ∫⁻ y, F n y ≤ ENNReal.ofReal ((1 / √E + t n / E) ^ 2 * ‖gk E‖ ^ 2) := by
    intro n
    have h1 := norm_chi_sub hE j (t n) x
    set u : L2 := mulOp (chi (aj j (t n))) (gr E x) - chi (aj j (t n)) x • gr E x with hu
    have h2 : ∫⁻ y, F n y = ‖((t n : ℝ) : ℂ)⁻¹ • u‖ₑ ^ 2 := by
      rw [eNorm_sq_L2]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((t n : ℝ) : ℂ)⁻¹ u,
        Lp.coeFn_sub (mulOp (chi (aj j (t n))) (gr E x)) (chi (aj j (t n)) x • gr E x),
        coeFn_mulOp (BC_chi (aj j (t n))) (gr E x),
        Lp.coeFn_smul (chi (aj j (t n)) x) (gr E x)] with y e1 e2 e3 e4
      simp only [F]
      rw [e1, Pi.smul_apply, hu, e2, Pi.sub_apply, e3, e4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      congr 2; ring
    rw [h2, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht n)]
    rw [abs_of_pos (ht n)] at h1
    rw [inv_mul_le_iff₀ (ht n)]
    refine h1.trans (le_of_eq ?_)
    ring
  have hlim2 : Tendsto (fun n => ENNReal.ofReal ((1 / √E + t n / E) ^ 2 * ‖gk E‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖gk E‖ ^ 2 / E))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (((h1.div_const E).const_add (1 / √E)).pow 2).mul_const (‖gk E‖ ^ 2)
    have e : (1 / √E + 0 / E) ^ 2 * ‖gk E‖ ^ 2 = ‖gk E‖ ^ 2 / E := by
      rw [zero_div, add_zero, div_pow, sq_sqrt hE.le]; ring
    rwa [e] at h2
  calc ∫⁻ y, ‖((y j - x j : ℝ) : ℂ) * gr E x y‖ₑ ^ 2 = ∫⁻ y, liminf (fun n => F n y) atTop :=
        lintegral_congr fun y => (hlim y).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y, F n y) atTop := lintegral_liminf_le' hm
    _ ≤ liminf (fun n => ENNReal.ofReal ((1 / √E + t n / E) ^ 2 * ‖gk E‖ ^ 2)) atTop :=
        liminf_le_liminf (Eventually.of_forall hF)
    _ = _ := hlim2.liminf_eq

/-- the error made when a Lipschitz function is replaced by its value at `x` -/
theorem norm_lip_sub {W : E3 → ℂ} (hW : BC W) {K : ℝ} (hK : 0 ≤ K) (x : E3)
    (hL : ∀ y, ‖W y - W x‖ ≤ K * ‖y - x‖) :
    ‖mulOp W (gr E x) - W x • gr E x‖ ≤ K * √3 / √E * ‖gk E‖ := by
  set u : L2 := mulOp W (gr E x) - W x • gr E x with hu
  have h1 : ‖u‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2 * (3 * (‖gk E‖ ^ 2 / E))) := by
    calc ‖u‖ₑ ^ 2 = ∫⁻ y, ‖(W y - W x) * gr E x y‖ₑ ^ 2 := by
          rw [eNorm_sq_L2]
          refine lintegral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (mulOp W (gr E x)) (W x • gr E x),
            coeFn_mulOp hW (gr E x), Lp.coeFn_smul (W x) (gr E x)] with y e2 e3 e4
          rw [hu, e2, Pi.sub_apply, e3, e4, Pi.smul_apply, smul_eq_mul, sub_mul]
      _ ≤ ∫⁻ y, ENNReal.ofReal (K ^ 2) * ∑ j, ‖((y j - x j : ℝ) : ℂ) * gr E x y‖ₑ ^ 2 := by
          refine lintegral_mono fun y => ?_
          have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          simp only [e]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : ‖y - x‖ ^ 2 = ∑ j, (y j - x j) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; rfl
          have h3 : ∑ j, ‖((y j - x j : ℝ) : ℂ) * gr E x y‖ ^ 2 = ‖y - x‖ ^ 2 * ‖gr E x y‖ ^ 2 := by
            rw [h2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [h3, norm_mul]
          calc (‖W y - W x‖ * ‖gr E x y‖) ^ 2 ≤ (K * ‖y - x‖ * ‖gr E x y‖) ^ 2 := by
                gcongr; exact hL y
            _ = _ := by ring
      _ = ENNReal.ofReal (K ^ 2) * ∑ j, ∫⁻ y, ‖((y j - x j : ℝ) : ℂ) * gr E x y‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum']
          intro j _
          have h1 : AEStronglyMeasurable (fun y : E3 => ((y j - x j : ℝ) : ℂ) * gr E x y)
              (volume : Measure E3) :=
            (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable _)
          exact h1.eNorm.pow_const 2
      _ ≤ ENNReal.ofReal (K ^ 2) * ∑ _j : Fin 3, ENNReal.ofReal (‖gk E‖ ^ 2 / E) := by
          gcongr with j _
          exact lintegral_pos_le hE j x
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by norm_num), nsmul_eq_mul]
          norm_num
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [mul_pow, div_pow, mul_pow, sq_sqrt hE.le, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

end

end

end BeatLieb
