module

public import BeatLieb.D4.Rad
public import BeatLieb.D4.Nd.VFor

/-!
# The constant

`E tr G₀VG₀VG₀ = ∑ ∫ |V̂_ab(k)|² E w(E, k) dk` is at most `(1/(32π²)) ∫ tr V²` and tends to zero for
`E → 0`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- the trace of a product of two pure kernels as a double integral -/
theorem tr_kk {J : Type} {w : Wt J} {A B : D4.KOp w} {i : J} (hA : ∀ p, (A.a i).D p = 0)
    (hB : ∀ p, (B.a i).D p = 0) :
    D4.KOp.tr (A * B) i = ∫ p, ∫ r, (A.a i).k p r * (B.a i).k r p := by
  change ∫ p, (A * B).k2 i p p = _
  simp only [D4.KOp.k2_mul, hA, hB, zero_mul, mul_zero, zero_add]

section
variable {E : ℝ} (hE : 0 < E)

/-- the kernel of `G₀V` -/
theorem G0V_k (a b : Fin ν) (p q : E4) :
    ((((pt (α := 0) le_rfl hE).Gr h * Vr h w1) a b).a ()).k p q = gs E p * fF (rtV h) a b (p - q) := by
  rw [Matrix.mul_apply, sum_k, Finset.sum_eq_single a]
  · rw [D4.KOp.mul_k, Par.Gr_D, ite_eq_left rfl, Vr_co, D4.Vr_D, mul_zero, add_zero]
    simp only [Par.Gr_k]
    simp [fF]
  · intro c _ hc
    rw [D4.KOp.mul_k, Par.Gr_D, ite_eq_right (Ne.symm hc), Vr_co, D4.Vr_D, mul_zero, zero_mul]
    simp only [Par.Gr_k]
    simp
  · intro h; exact absurd (Finset.mem_univ a) h

/-- the kernel of `VG₀` -/
theorem VG0_k (a b : Fin ν) (p q : E4) :
    (((Vr h w1 * (pt (α := 0) le_rfl hE).Gr h) a b).a ()).k p q = fF (rtV h) a b (p - q) * gs E q := by
  rw [Matrix.mul_apply, sum_k, Finset.sum_eq_single b]
  · rw [D4.KOp.mul_k, Par.Gr_D, ite_eq_left rfl, Vr_co, D4.Vr_D, zero_mul, zero_add]
    simp only [Par.Gr_k]
    simp [fF]
  · intro c _ hc
    rw [D4.KOp.mul_k, Par.Gr_D, ite_eq_right hc, Vr_co, D4.Vr_D, mul_zero, zero_mul]
    simp only [Par.Gr_k]
    simp
  · intro h; exact absurd (Finset.mem_univ b) h

/-- the kernel of `G₀VG₀` -/
theorem G0VG0_k (a b : Fin ν) (p q : E4) :
    ((((pt (α := 0) le_rfl hE).Gr h * Vr h w1 * (pt (α := 0) le_rfl hE).Gr h) a b).a ()).k p q
      = gs E p * fF (rtV h) a b (p - q) * gs E q := by
  have hD : ∀ a c p, ((((pt (α := 0) le_rfl hE).Gr h * Vr h w1) a c).a ()).D p = 0 := fun a c p => by
    rw [Matrix.mul_apply, sum_D]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [D4.KOp.mul_D, Vr_co, D4.Vr_D, mul_zero]
  rw [Matrix.mul_apply, sum_k, Finset.sum_eq_single b]
  · rw [D4.KOp.mul_k, hD, zero_mul, zero_add, Par.Gr_D, ite_eq_left rfl, G0V_k h hE]
    simp only [Par.Gr_k]
    simp
  · intro c _ hc
    rw [D4.KOp.mul_k, hD, zero_mul, zero_add, Par.Gr_D, ite_eq_right hc, mul_zero, zero_add]
    simp only [Par.Gr_k]
    simp
  · intro h; exact absurd (Finset.mem_univ b) h

/-- the integrand of `tr G₀VG₀VG₀` -/
def uF (E : ℝ) (a b : Fin ν) (z : E4 × E4) : ℝ :=
  gR E z.1 ^ 2 * gR E z.2 * ‖fF (rtV h) a b (z.1 - z.2)‖ ^ 2

include hE

theorem kk_uF (a b : Fin ν) (p q : E4) :
    ((((pt (α := 0) le_rfl hE).Gr h * Vr h w1 * (pt (α := 0) le_rfl hE).Gr h) a b).a ()).k p q
      * (((Vr h w1 * (pt (α := 0) le_rfl hE).Gr h) b a).a ()).k q p = (uF h E a b (p, q) : ℂ) := by
  rw [G0VG0_k h hE, VG0_k h hE, fF_symm (rtV h) b a, ← conj_fF (rtV h) a b q p, gs_gR, gs_gR, uF]
  have h1 : fF (rtV h) a b (p - q) * conj (fF (rtV h) a b (p - q))
      = ((‖fF (rtV h) a b (p - q)‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
  push_cast at h1 ⊢
  linear_combination ((gR E p : ℂ) ^ 2 * gR E q) * h1

theorem uF_int (a b : Fin ν) : Integrable (uF h E a b) (volume.prod volume) := by
  have Z := pt (α := 0) le_rfl hE
  have k1 : KOp.Kn (-4) (Z.Gr h * Vr h w1 * Z.Gr h) :=
    (((Z.W_Gr h).mul_Kn (kn_Vr h)).mul_W (Z.W_Gr h)).mono (by norm_num)
  have k2 : KOp.Kn (-2) (Vr h w1 * Z.Gr h) := ((kn_Vr h).mul_W (Z.W_Gr h)).mono (by norm_num)
  have h1 := (D4.KOp.integrable_swap (k1 a b).2 (k2 b a).2 (by norm_num) ()).re
  refine h1.congr (Eventually.of_forall fun z => ?_)
  have h2 := kk_uF h hE a b z.1 z.2
  exact (congrArg Complex.re h2).trans (Complex.ofReal_re _)

/-- `tr G₀VG₀VG₀` as a double integral -/
theorem tU0_dbl : tU h 0 E = ∑ a, ∑ b, ∫ z, uF h E a b z ∂(volume.prod volume) := by
  have Z := pt (α := 0) le_rfl hE
  have k1 : KOp.Kn (-4) (Z.Gr h * Vr h w1 * Z.Gr h) :=
    (((Z.W_Gr h).mul_Kn (kn_Vr h)).mul_W (Z.W_Gr h)).mono (by norm_num)
  have k2 : KOp.Kn (-2) (Vr h w1 * Z.Gr h) := ((kn_Vr h).mul_W (Z.W_Gr h)).mono (by norm_num)
  have h1 := Z.tr_vw h [false, true, false, true, false] ()
  have h2 : Z.vw h [false, true, false, true, false]
      = Z.Gr h * Vr h w1 * Z.Gr h * (Vr h w1 * Z.Gr h) := by simp [Par.vl, mul_assoc]
  have h3 : ∀ a b, D4.KOp.tr ((Z.Gr h * Vr h w1 * Z.Gr h) a b * (Vr h w1 * Z.Gr h) b a) ()
      = ((∫ z, uF h E a b z ∂(volume.prod volume) : ℝ) : ℂ) := fun a b => by
    rw [tr_kk ((k1 a b).1 ()) ((k2 b a).1 ()), integral_prod _ (uF_int h hE a b),
      ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun q => kk_uF h hE a b p q)
  rw [h2, KOp.tr_mul (fun a b => ((k1 a b).mul (k2 b a)).tc (by norm_num))] at h1
  simp only [h3] at h1
  rw [tU, ← h1]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]

/-- the integrand after the change of variables -/
def vF (E : ℝ) (a b : Fin ν) (k : E4) : ℝ := ‖fF (rtV h) a b (-k)‖ ^ 2 * wE E k

theorem uF_shear (a b : Fin ν) : Integrable (vF h E a b) (volume : Measure E4) ∧
    ∫ z, uF h E a b z ∂(volume.prod volume) = ∫ k, vF h E a b k := by
  have h0 := measurePreserving_prod_add (volume : Measure E4) (volume : Measure E4)
  have h1 := h0.integrable_comp_of_integrable (uF_int h hE a b)
  have h2 : ∀ p k : E4, (uF h E a b ∘ fun z : E4 × E4 => (z.1, z.1 + z.2)) (p, k)
      = ‖fF (rtV h) a b (-k)‖ ^ 2 * (gR E p ^ 2 * gR E (p + k)) := fun p k => by
    simp only [Function.comp_apply, uF, sub_add_cancel_left]; ring
  have h3 : ∀ k, vF h E a b k = ∫ p, (uF h E a b ∘ fun z : E4 × E4 => (z.1, z.1 + z.2)) (p, k) :=
    fun k => by simp only [h2]; rw [integral_const_mul]; rfl
  constructor
  · refine h1.integral_prod_right.congr (Eventually.of_forall fun k => (h3 k).symm)
  · have h4 : ∫ z, uF h E a b z ∂(volume.prod volume)
        = ∫ z, (uF h E a b ∘ fun z : E4 × E4 => (z.1, z.1 + z.2)) z ∂(volume.prod volume) := by
      have h5 := integral_map h0.aemeasurable (f := uF h E a b)
        (by rw [h0.map_eq]; exact (uF_int h hE a b).aestronglyMeasurable)
      rw [h0.map_eq] at h5
      exact h5
    rw [h4, integral_prod_symm _ h1]
    exact integral_congr_ae (Eventually.of_forall fun k => (h3 k).symm)

theorem tU0_eq : tU h 0 E = ∑ a, ∑ b, ∫ k, vF h E a b k := by
  rw [tU0_dbl h hE]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (uF_shear h hE a b).2

end

/-- `∑ ∫ |V_ab|²` -/
def nV (φ : Fin ν → Fin ν → E4 → ℂ) : ℝ := ∑ a, ∑ b, ∫ x, ‖VV φ a b x‖ ^ 2

/-- Plancherel -/
theorem planch (a b : Fin ν) : Integrable (fun k => ‖fF (rtV h) a b (-k)‖ ^ 2) (volume : Measure E4) ∧
    ∫ k, ‖fF (rtV h) a b (-k)‖ ^ 2 = ∫ x, ‖VV φ a b x‖ ^ 2 := by
  have h1 : Integrable (fun k => ‖fF (rtV h) a b k‖ ^ 2) (volume : Measure E4) := by
    have := (FourierTransform.fourier (sch ((rtV h).rt a b))).memLp (p := 2) two_ne_zero (volume : Measure E4)
    exact this.integrable_norm_pow two_ne_zero
  have h2 : ∫ k, ‖fF (rtV h) a b k‖ ^ 2 = ∫ x, ‖VV φ a b x‖ ^ 2 :=
    SchwartzMap.integral_norm_sq_fourier (sch ((rtV h).rt a b))
  exact ⟨h1.comp_neg, (integral_neg_eq_self (fun k => ‖fF (rtV h) a b k‖ ^ 2) volume).trans h2⟩

/-- `E tr G₀VG₀VG₀ ≤ (1/(32π²)) ∫ tr V²` -/
theorem tU0_le {E : ℝ} (hE : 0 < E) : E * tU h 0 E ≤ 1 / (32 * π ^ 2) * nV φ := by
  rw [tU0_eq h hE, nV, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  obtain ⟨h1, h2⟩ := planch h a b
  have h3 : ∫ k, vF h E a b k ≤ ∫ k, ‖fF (rtV h) a b (-k)‖ ^ 2 * (1 / (32 * π ^ 2 * E)) :=
    integral_mono (uF_shear h hE a b).1 (h1.mul_const _) fun k =>
      mul_le_mul_of_nonneg_left (wE_le hE k) (by positivity)
  rw [integral_mul_const, h2] at h3
  calc E * ∫ k, vF h E a b k ≤ E * ((∫ x, ‖VV φ a b x‖ ^ 2) * (1 / (32 * π ^ 2 * E))) :=
        mul_le_mul_of_nonneg_left h3 hE.le
    _ = _ := by
        have := hE.ne'
        have := pi_ne_zero
        field_simp

/-- `E tr G₀VG₀VG₀ → 0` for `E → 0` -/
theorem tU0_lim : Tendsto (fun E => E * tU h 0 E) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ a b, Tendsto (fun E => ∫ k, E * vF h E a b k) (𝓝[>] 0) (𝓝 0) := fun a b => by
    obtain ⟨p1, -⟩ := planch h a b
    have h0 : ∫ _ : E4, (0 : ℝ) = 0 := integral_zero _ _
    have key : Tendsto (fun E => ∫ k, E * vF h E a b k) (𝓝[>] 0) (𝓝 (∫ _ : E4, (0 : ℝ))) := ?_
    · rwa [h0] at key
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => ‖fF (rtV h) a b (-k)‖ ^ 2 * (1 / (32 * π ^ 2))) ?_ ?_ (p1.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with E hE
      exact ((uF_shear h hE a b).1.const_mul E).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with E hE
      refine Eventually.of_forall fun k => ?_
      have hE' : 0 < E := hE
      have h2 := wE_le hE' k
      have h3 := wE_nonneg hE' k
      rw [vF, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc E * (‖fF (rtV h) a b (-k)‖ ^ 2 * wE E k)
          ≤ E * (‖fF (rtV h) a b (-k)‖ ^ 2 * (1 / (32 * π ^ 2 * E))) := by gcongr
        _ = _ := by
            have := hE'.ne'
            have := pi_ne_zero
            field_simp
    · have h2 : ∀ᵐ k : E4, k ≠ 0 := by
        simp [ae_iff, measure_singleton]
      filter_upwards [h2] with k hk
      have h3 := (wE_lim hk).const_mul (‖fF (rtV h) a b (-k)‖ ^ 2)
      rw [mul_zero] at h3
      refine h3.congr fun E => ?_
      rw [vF]; ring
  have h2 : Tendsto (fun E => ∑ a, ∑ b, ∫ k, E * vF h E a b k) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => h1 a b
    simpa using this
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with E hE
  rw [tU0_eq h hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

end

end BeatLieb.D4.Nd
