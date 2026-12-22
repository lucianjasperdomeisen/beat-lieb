module

public import BeatLieb.FreeOps

/-!
# Modulations `e^{2πi⟨a,x⟩}` and their action on Fourier multipliers
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

/-! ### Scalar rules, stated for a general Hilbert space -/
section generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem op_zero_smul (X : H →L[ℂ] H) : (0 : ℂ) • X = 0 := zero_smul ℂ X
theorem op_smul_add (a : ℂ) (X Y : H →L[ℂ] H) : a • (X + Y) = a • X + a • Y := smul_add _ _ _
theorem op_smul_smul (a b : ℂ) (X : H →L[ℂ] H) : a • b • X = (a * b) • X := smul_smul _ _ _
theorem op_smul_mul (a : ℂ) (X Y : H →L[ℂ] H) : (a • X) * Y = a • (X * Y) :=
  smul_mul_assoc _ _ _
theorem op_mul_smul (a : ℂ) (X Y : H →L[ℂ] H) : X * (a • Y) = a • (X * Y) :=
  mul_smul_comm _ _ _
theorem op_real_smul (r : ℝ) (X : H →L[ℂ] H) : r • X = (r : ℂ) • X :=
  (Complex.coe_smul r X).symm
theorem op_neg_smul (a : ℂ) (X : H →L[ℂ] H) : (-a) • X = -(a • X) := neg_smul _ _
theorem op_deriv_smul {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (X : H →L[ℂ] H) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun h => c h • X) (c' • X) t := hc.smul_const X

end generic

/-- `e^{2πi⟨a,x⟩}` -/
def chi (a x : E3) : ℂ := Complex.exp ((2 * π * inner ℝ a x : ℝ) * I)

theorem norm_chi (a x : E3) : ‖chi a x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem BC_chi (a : E3) : BC (chi a) := by
  refine ⟨?_, 1, fun x => (norm_chi a x).le⟩
  have : Continuous fun x : E3 => 2 * π * inner ℝ a x := by fun_prop
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp this).mul continuous_const)

theorem temperate_chi (a : E3) : (chi a).HasTemperateGrowth := by
  have h : (fun x : E3 => 2 * π * inner ℝ a x).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

theorem chi_conj_mul (a x : E3) : conj (chi a x) * chi a x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chi]; norm_num

theorem star_mul_chi (a : E3) : star (mulOp (chi a)) * mulOp (chi a) = 1 := by
  rw [star_mulOp (BC_chi a), mulOp_mul (BC_chi a).star' (BC_chi a), ← mulOp_one]
  congr 1; funext x; exact chi_conj_mul a x

theorem mul_star_chi (a : E3) : mulOp (chi a) * star (mulOp (chi a)) = 1 := by
  rw [star_mulOp (BC_chi a), mulOp_mul (BC_chi a) (BC_chi a).star', ← mulOp_one]
  congr 1; funext x; rw [mul_comm]; exact chi_conj_mul a x

theorem fourier_chi (a : E3) (f : 𝓢(E3, ℂ)) :
    𝓕 (smulLeftCLM ℂ (chi a) f) = compSubConstCLM ℂ a (𝓕 f) := by
  ext ξ
  rw [compSubConstCLM_apply, fourier_coe, fourier_coe, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [smulLeftCLM_apply_apply (temperate_chi a), smul_smul, chi, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, real_inner_comm a v]
  push_cast; ring

/-- translation `f ↦ f(· - a)` on `L²` -/
def Ta (a : E3) : L2 →L[ℂ] L2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E3 => x - a)
    (measurePreserving_sub_right volume a)).toContinuousLinearMap

theorem coeFn_Ta (a : E3) (f : L2) : Ta a f =ᵐ[volume] fun x => f (x - a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)

theorem ae_sub {p : E3 → Prop} (a : E3) (h : ∀ᵐ x ∂(volume : Measure E3), p x) :
    ∀ᵐ x ∂(volume : Measure E3), p (x - a) :=
  (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae h

theorem Ta_em (a : E3) (f : 𝓢(E3, ℂ)) : Ta a (em f) = em (compSubConstCLM ℂ a f) := by
  apply Lp.ext
  filter_upwards [coeFn_Ta a (em f), ae_sub a (coeFn_em f), coeFn_em (compSubConstCLM ℂ a f)]
    with x h1 h2 h3
  rw [h1, h2, h3, compSubConstCLM_apply]

theorem Fo_chi (a : E3) : Fo * mulOp (chi a) = Ta a * Fo := by
  refine ext_em fun f => ?_
  change Fo (mulOp (chi a) (em f)) = Ta a (Fo (em f))
  rw [mulOp_em (BC_chi a) (temperate_chi a), Fo_em, Fo_em, Ta_em, fourier_chi]

theorem BC.shift {m : E3 → ℂ} (hm : BC m) (a : E3) : BC fun ξ => m (ξ - a) :=
  hm.comp (continuous_id.sub continuous_const)

theorem Ta_mulOp (a : E3) {m : E3 → ℂ} (hm : BC m) :
    Ta a * mulOp m = mulOp (fun ξ => m (ξ - a)) * Ta a := by
  ext1 f
  apply Lp.ext
  change Ta a (mulOp m f) =ᵐ[volume] mulOp (fun ξ => m (ξ - a)) (Ta a f)
  filter_upwards [coeFn_Ta a (mulOp m f), ae_sub a (coeFn_mulOp hm f),
    coeFn_mulOp (hm.shift a) (Ta a f), coeFn_Ta a f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem chi_fm (a : E3) {m : E3 → ℂ} (hm : BC m) :
    mulOp (chi a) * fm m = fm (fun ξ => m (ξ - a)) * mulOp (chi a) := by
  have h : Fo * (mulOp (chi a) * fm m) = Fo * (fm (fun ξ => m (ξ - a)) * mulOp (chi a)) := by
    rw [← mul_assoc, Fo_chi, fm, fm]
    simp only [mul_assoc]
    rw [← mul_assoc Fo Fi, Fo_Fi, one_mul, ← mul_assoc Fo Fi, Fo_Fi, one_mul, Fo_chi,
      ← mul_assoc, Ta_mulOp a hm, mul_assoc]
  have h2 := congrArg (fun X => Fi * X) h
  simp only [← mul_assoc, Fi_Fo, one_mul] at h2
  exact h2

/-- conjugation with a modulation shifts the symbol -/
theorem conj_fm (a : E3) {m : E3 → ℂ} (hm : BC m) :
    mulOp (chi a) * fm m * star (mulOp (chi a)) = fm fun ξ => m (ξ - a) := by
  rw [chi_fm a hm, mul_assoc, mul_star_chi, mul_one]

theorem opNorm_mul_le' (A B : L2 →L[ℂ] L2) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := A.opNorm_comp_le B

/-! ### The modulations `e^{ihxⱼ}` -/

/-- `(h/2π) eⱼ` -/
def aj (j : Fin 3) (h : ℝ) : E3 := (h / (2 * π)) • ej j

/-- multiplication by `e^{ihxⱼ}` -/
def Uop (j : Fin 3) (h : ℝ) : L2 →L[ℂ] L2 := mulOp (chi (aj j h))

theorem Uop_zero (j : Fin 3) : Uop j 0 = 1 := by
  rw [Uop, ← mulOp_one]
  congr 1; funext x; simp [chi, aj]

theorem aj_apply (j k : Fin 3) (h : ℝ) : aj j h k = if j = k then h / (2 * π) else 0 := by
  by_cases h1 : j = k
  · subst h1; simp [aj, ej]
  · simp [aj, ej, h1, Ne.symm h1]

theorem norm_shift (j : Fin 3) (h E : ℝ) (ξ : E3) : (2 * π * ‖ξ‖) ^ 2 + E
    = ((2 * π * ‖ξ - aj j h‖) ^ 2 + E) + 2 * h * (2 * π * (ξ - aj j h) j) + h ^ 2 := by
  have h1 : ‖ξ‖ ^ 2 = ‖ξ - aj j h‖ ^ 2 + 2 * (h / (2 * π) * (ξ - aj j h) j) + (h / (2 * π)) ^ 2 := by
    have e1 : ξ = (ξ - aj j h) + aj j h := by abel
    have e2 : ‖ξ‖ ^ 2 = ‖(ξ - aj j h) + aj j h‖ ^ 2 := by rw [← e1]
    have e3 : ‖aj j h‖ ^ 2 = (h / (2 * π)) ^ 2 := by
      rw [aj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; simp [ej]
    rw [e2, norm_add_sq_real, e3]
    congr 3
    rw [aj, inner_smul_right, inner_ej]
  rw [mul_pow, h1]
  have : π ≠ 0 := pi_ne_zero
  field_simp
  ring

section
variable {E : ℝ} (hE : 0 < E) (j k : Fin 3) (h : ℝ)

/-- symbol of `U G₀ U* / G₀` -/
def ms (j : Fin 3) (E h : ℝ) (ξ : E3) : ℂ :=
  1 + (-(2 * h * I)) * ds j E (ξ - aj j h) + (h : ℂ) ^ 2 * gs E (ξ - aj j h)

include hE

theorem gs_shift (ξ : E3) : gs E (ξ - aj j h) = ms j E h ξ * gs E ξ := by
  have h1 := gs_mul hE ξ
  have h2 := gs_mul hE (ξ - aj j h)
  rw [norm_shift j h E ξ] at h1
  simp only [ms, ds]
  push_cast at h1 h2 ⊢
  linear_combination (-gs E (ξ - aj j h)) * h1 + gs E ξ * h2
    + (4 * π * h * ((ξ - aj j h) j : ℂ) * gs E (ξ - aj j h) * gs E ξ) * Complex.I_sq

theorem ds_shift (ξ : E3) : ds k E (ξ - aj j h)
    = ms j E h ξ * (ds k E ξ - (if j = k then (h : ℂ) * I else 0) * gs E ξ) := by
  have h1 : (((ξ - aj j h) k : ℝ) : ℂ) = ξ k - (if j = k then (h : ℂ) / (2 * π) else 0) := by
    rw [PiLp.sub_apply, aj_apply]; split_ifs <;> push_cast <;> ring
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [ds, gs_shift hE, h1, ds]
  split_ifs
  · field_simp
  · ring

theorem BC_ms : BC (ms j E h) :=
  ((BC.const 1).add (((BC_ds hE j).shift _).smul _)).add (((BC_gs hE).shift _).smul _)

/-- `U G₀ U* / G₀` -/
def Mop (j : Fin 3) (E h : ℝ) : L2 →L[ℂ] L2 := fm (ms j E h)

theorem Uop_G0op : Uop j h * G0op E * star (Uop j h) = Mop j E h * G0op E := by
  rw [Uop, G0op, conj_fm _ (BC_gs hE), Mop, fm_mul (BC_ms hE j h) (BC_gs hE)]
  congr 1; funext ξ; exact gs_shift hE j h ξ

theorem Uop_G0op' : Uop j h * G0op E * star (Uop j h) = G0op E * Mop j E h := by
  rw [Uop, G0op, conj_fm _ (BC_gs hE), Mop, fm_mul (BC_gs hE) (BC_ms hE j h)]
  congr 1; funext ξ; rw [gs_shift hE j h ξ, mul_comm]

theorem Uop_D0op : Uop j h * D0op k E * star (Uop j h)
    = Mop j E h * (D0op k E - (if j = k then (h : ℂ) * I else 0) • G0op E) := by
  rw [Uop, D0op, conj_fm _ (BC_ds hE k), Mop, G0op, fm_smul _ (BC_gs hE),
    fm_sub (BC_ds hE k) ((BC_gs hE).smul _),
    fm_mul (BC_ms hE j h) ((BC_ds hE k).sub ((BC_gs hE).smul _))]
  congr 1; funext ξ; exact ds_shift hE j k h ξ

theorem Mop_eq : Mop j E h = 1 + (-(2 * h * I) : ℂ) • (Uop j h * D0op j E * star (Uop j h))
    + ((h : ℂ) ^ 2) • (Uop j h * G0op E * star (Uop j h)) := by
  rw [Uop, D0op, G0op, conj_fm _ (BC_ds hE j), conj_fm _ (BC_gs hE), ← fm_one,
    fm_smul _ ((BC_ds hE j).shift _), fm_smul _ ((BC_gs hE).shift _),
    fm_add (BC.const 1) (((BC_ds hE j).shift _).smul _),
    fm_add ((BC.const 1).add (((BC_ds hE j).shift _).smul _)) (((BC_gs hE).shift _).smul _)]
  rfl

/-! ### Derivatives at `h = 0` -/

omit hE in
theorem norm_conj_le (X : L2 →L[ℂ] L2) : ‖Uop j h * X * star (Uop j h)‖ ≤ ‖X‖ := by
  have h1 : ‖Uop j h‖ ≤ 1 := norm_mulOp_le (BC_chi _) fun x => (norm_chi _ x).le
  have h2 : ‖star (Uop j h)‖ ≤ 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]; exact h1
  calc ‖Uop j h * X * star (Uop j h)‖ ≤ ‖Uop j h * X‖ * ‖star (Uop j h)‖ := opNorm_mul_le' _ _
    _ ≤ (‖Uop j h‖ * ‖X‖) * 1 := by gcongr; exact opNorm_mul_le' _ _
    _ ≤ (1 * ‖X‖) * 1 := by gcongr
    _ = ‖X‖ := by ring

theorem Mop_zero : Mop j E 0 = 1 := by
  rw [Mop_eq hE]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, op_zero_smul, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

theorem tendsto_Mop : Tendsto (Mop j E) (𝓝 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun h : ℝ => 2 * |h| * ‖D0op j E‖ + h ^ 2 * ‖G0op E‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => 2 * |h| * ‖D0op j E‖ + h ^ 2 * ‖G0op E‖ := by fun_prop
    simpa using this.tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) hlim
  rw [Mop_eq hE, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    have : ‖(-(2 * (h : ℂ) * I))‖ = 2 * |h| := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_conj_le j h _) (by positivity)
  · rw [norm_smul]
    have : ‖(h : ℂ) ^ 2‖ = h ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_conj_le j h _) (by positivity)

theorem tendsto_conj_D0 :
    Tendsto (fun h => Uop j h * D0op j E * star (Uop j h)) (𝓝 0) (𝓝 (D0op j E)) := by
  have h1 : Tendsto (fun h : ℝ => D0op j E - ((h : ℂ) * I) • G0op E) (𝓝 0)
      (𝓝 (D0op j E - (((0 : ℝ) : ℂ) * I) • G0op E)) := by
    refine Tendsto.sub tendsto_const_nhds (Tendsto.smul_const ?_ _)
    exact ((Complex.continuous_ofReal.tendsto 0).mul_const I)
  have h2 := (tendsto_Mop hE j).mul h1
  simp only [Complex.ofReal_zero, zero_mul, op_zero_smul, sub_zero, one_mul] at h2
  refine h2.congr fun h => ?_
  rw [Uop_D0op hE]; simp

theorem deriv_Mop : HasDerivAt (Mop j E) (-(2 * I) • D0op j E) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun h : ℝ => (h : ℂ) • (Uop j h * G0op E * star (Uop j h))) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun h : ℝ => |h| * ‖G0op E‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => |h| * ‖G0op E‖ := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) hlim
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_conj_le j h _) (abs_nonneg h)
  have h2 := (((tendsto_conj_D0 hE j).const_smul (-(2 * I))).add h1).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  simp only [slope, vsub_eq_sub, sub_zero]
  rw [Mop_zero hE, Mop_eq hE, add_assoc, add_sub_cancel_left]
  refine Eq.trans ?_ (op_real_smul _ _).symm
  rw [op_smul_add, op_smul_smul, op_smul_smul]
  congr 2 <;> push_cast <;> field_simp

theorem deriv_conj_D0 : HasDerivAt (fun h => Uop j h * D0op k E * star (Uop j h))
    (-(2 * I) • (D0op j E * D0op k E) - if j = k then I • G0op E else 0) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => (if j = k then (h : ℂ) * I else 0) • G0op E)
      ((if j = k then I else 0) • G0op E) 0 := by
    have : HasDerivAt (fun h : ℝ => if j = k then (h : ℂ) * I else 0) (if j = k then I else 0) 0 := by
      split_ifs
      · simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const I
      · exact hasDerivAt_const _ _
    exact op_deriv_smul _ this
  have h2 := (deriv_Mop hE j).mul (h1.const_sub (D0op k E))
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)).congr_deriv ?_
  · exact Uop_D0op hE j k h
  · rw [Mop_zero hE]
    split_ifs
    · simp only [Complex.ofReal_zero, zero_mul, op_zero_smul, sub_zero, one_mul, op_smul_mul]
      rw [sub_eq_add_neg]
    · simp only [op_zero_smul, sub_zero, one_mul, op_smul_mul, neg_zero, add_zero]

end

end

end BeatLieb
