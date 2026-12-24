module

public import BeatLieb.Nd.Ops
public import BeatLieb.Nd.Spec

/-!
# Energy calculus and the semiclassical upper bound for matrix potentials

`S₀(a) ≤ √a/(4π) ∫ tr V^(3/2)`. For every `x` the resolvent kernel is compared with the free one along
the eigenvectors `v_c` of `φ(x)`, at the frozen energy `e + aλ_c(x)²`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate ENNReal

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ}

/-- the real matrix `φ(x)` -/
def Rm (φ : Fin ν → Fin ν → E3 → ℂ) (x : E3) : Mt ν := Matrix.of fun a b => (φ a b x).re

/-- the absolute values of the eigenvalues of `φ(x)`; their squares are the eigenvalues of `V(x)` -/
def ll (φ : Fin ν → Fin ν → E3 → ℂ) (c : Fin ν) (x : E3) : ℝ := |ev (Rm φ x) c|

/-- `∫ tr V^(3/2)` for `V = φ²` -/
def intV32 (φ : Fin ν → Fin ν → E3 → ℂ) : ℝ := ∫ x, ∑ c, ll φ c x ^ 3

theorem ll_nonneg (φ : Fin ν → Fin ν → E3 → ℂ) (c : Fin ν) (x : E3) : 0 ≤ ll φ c x := abs_nonneg _

namespace RT
variable {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ) {α e E a b : ℝ}

/-- `∫ tr V` -/
def intV (φ : Fin ν → Fin ν → E3 → ℂ) : ℝ := ∑ a, ∑ b, ∫ x, ‖φ a b x‖ ^ 2

theorem intV_nonneg (φ : Fin ν → Fin ν → E3 → ℂ) : 0 ≤ intV φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

include h

theorem T_zero (hE : 0 < E) : h.op.T 0 E = intV φ / (8 * π) * E ^ (-(1 / 2) : ℝ) := by
  have h1 : hs (h.op.φ * h.op.G 0 E) = ‖gk E‖ₑ ^ 2 * ∑ a, ∑ b, ∫⁻ x, ‖φ a b x‖ₑ ^ 2 := by
    rw [OpData.G_zero]; exact hs_F_G0' hE h.bc
  have h2 : (‖gk E‖ₑ ^ 2).toReal = 1 / (8 * π * √E) := by
    rw [← norm_gk_sq hE, ENNReal.toReal_pow, toReal_eNorm]
  have hf : ∀ a b, ∫⁻ x, ‖φ a b x‖ₑ ^ 2 ≠ ∞ := fun a b =>
    lintegral_sq_lt_top ((h.sc a b).memLp 2)
  have h3 : (∑ a, ∑ b, ∫⁻ x, ‖φ a b x‖ₑ ^ 2).toReal = intV φ := by
    rw [ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.mpr fun b _ => hf a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_sum fun b _ => hf a b]
    exact Finset.sum_congr rfl fun b _ => toReal_lintegral_sq (h.bc a b).cont
  rw [h.op.T_eq le_rfl hE, h1, ENNReal.toReal_mul, h2, h3, rpow_neg hE.le, ← sqrt_eq_rpow]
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

/-! ### Eigenvalues of `φ(x)` -/

theorem coe_Rm (a b : Fin ν) (x : E3) : ((Rm φ x a b : ℝ) : ℂ) = φ a b x :=
  Complex.conj_eq_iff_re.mp (h.real a b x)

theorem herm (x : E3) : (Rm φ x).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, star_trivial]
  simp only [Rm, Matrix.of_apply, h.symm a b]

theorem measurable_ll (c : Fin ν) : Measurable (ll φ c) :=
  continuous_abs.measurable.comp
    (measurable_ev h.herm (fun a b => Complex.measurable_re.comp (h.bc a b).cont.measurable) c)

theorem coe_dgm (a b : Fin ν) (x : E3) :
    φ a b x = ((dgm (ev (Rm φ x)) (vc (Rm φ x)) a b : ℝ) : ℂ) := by
  rw [← spec (h.herm x), h.coe_Rm]

theorem VV_dgm (a b : Fin ν) (x : E3) :
    VV φ a b x = ((dgm (fun c => ll φ c x ^ 2) (vc (Rm φ x)) a b : ℝ) : ℂ) := by
  have h1 : (fun c => ll φ c x ^ 2) = fun c => ev (Rm φ x) c * ev (Rm φ x) c := by
    funext c; rw [ll, sq_abs, sq]
  rw [h1, ← dgm_mul (on_vc _), Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h.coe_dgm a c x, h.coe_dgm c b x]
  push_cast; rfl

/-- `tr φ² = ∑ λ_c²` -/
theorem sum_ll_sq (x : E3) : ∑ c, ll φ c x ^ 2 = ∑ a, ∑ b, ‖φ a b x‖ ^ 2 := by
  have h1 : ((∑ c, ll φ c x ^ 2 : ℝ) : ℂ) = ∑ a, VV φ a a x := by
    rw [← trace_dgm (on_vc (Rm φ x)), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => (h.VV_dgm a a x).symm
  have h2 : ∀ a, VV φ a a x = ((∑ b, ‖φ a b x‖ ^ 2 : ℝ) : ℂ) := fun a => by
    rw [VV, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h.symm b a]
    have h3 := (h.rt a b).VV_eq x
    rw [BeatLieb.VV] at h3
    rw [h3]
  rw [Finset.sum_congr rfl fun a _ => h2 a, ← Complex.ofReal_sum] at h1
  exact_mod_cast h1

/-- the sum of the squares of all entries -/
def NN (φ : Fin ν → Fin ν → E3 → ℂ) (x : E3) : ℝ := ∑ a, ∑ b, ‖φ a b x‖ ^ 2

omit h in
theorem NN_nonneg (x : E3) : 0 ≤ NN φ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem ll_sq_le (c : Fin ν) (x : E3) : ll φ c x ^ 2 ≤ NN φ x := by
  rw [NN, ← h.sum_ll_sq]
  exact Finset.single_le_sum (f := fun c => ll φ c x ^ 2) (fun d _ => by positivity)
    (Finset.mem_univ c)

theorem int_sq (a b : Fin ν) : Integrable (fun x => ‖φ a b x‖ ^ 2) (volume : Measure E3) :=
  (h.rt a b).int_sq

theorem int_NN : Integrable (NN φ) (volume : Measure E3) :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h.int_sq a b

theorem integral_NN : ∫ x, NN φ x = intV φ := by
  simp only [NN]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h.int_sq a b]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => h.int_sq a b

theorem ll_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ c x, ll φ c x ≤ C := by
  have hc : ∀ a b, ∃ C : ℝ, ∀ x, ‖φ a b x‖ ≤ C := fun a b => (h.bc a b).bdd
  choose C hC using hc
  refine ⟨∑ a, ∑ b, |C a b|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun c x => ?_⟩
  refine (abs_ev_le (h.herm x) c).trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
  refine le_trans ?_ ((hC a b x).trans (le_abs_self _))
  exact Complex.abs_re_le_norm _

/-- `λ_c²` times a bounded measurable function is integrable -/
theorem int_mul (c : Fin ν) {g : E3 → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => ll φ c x ^ 2 * g x) (volume : Measure E3) := by
  refine Integrable.mono' (h.int_NN.mul_const |C|)
    (((h.measurable_ll c).pow_const 2).mul hg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (h.ll_sq_le c x) ((hC x).trans (le_abs_self C)) (abs_nonneg _) (NN_nonneg x)

/-! ### The kernel -/

theorem op_V : h.op.V = mF (VV φ) := h.mF_VV

/-- `V` is Lipschitz -/
theorem exists_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b x y, ‖VV φ a b y - VV φ a b x‖ ≤ K * ‖y - x‖ := by
  have h1 : ∀ a b, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖VV φ a b y - VV φ a b x‖ ≤ K * ‖y - x‖ := fun a b => by
    obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (h.scV a b).supp
      (h.scV a b).smooth (by simp)
    refine ⟨C, C.2, fun x y => ?_⟩
    have := hC.dist_le_mul y x
    rwa [dist_eq_norm, dist_eq_norm] at this
  choose K hK hL using h1
  refine ⟨∑ a, ∑ b, K a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hK a b,
    fun a b x y => (hL a b x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  refine (Finset.single_le_sum (f := K a) (fun b _ => hK a b) (Finset.mem_univ b)).trans ?_
  exact Finset.single_le_sum (f := fun a => ∑ b, K a b)
    (fun a _ => Finset.sum_nonneg fun b _ => hK a b) (Finset.mem_univ a)

/-- the column `b` of the kernel of `(-Δ+αV+e)⁻¹` at `x` -/
def gam (α e : ℝ) (x : E3) (b : Fin ν) : H ν :=
  so b (gr e x) - (α : ℂ) • h.op.G α e (h.op.V (so b (gr e x)))

theorem hs_φG_eq (hα : 0 ≤ α) (he : 0 < e) : hs (h.op.φ * h.op.G α e)
    = ∫⁻ x, ENNReal.ofReal (∑ c, ll φ c x ^ 2 * ‖∑ b, (vc (Rm φ x) c b : ℂ) • h.gam α e x b‖ ^ 2) := by
  rw [h.op.G_eq_mul hα he]
  refine (hs_F_G0_sum he h.bc _).trans (lintegral_congr fun x => ?_)
  have h1 : ∀ a, ‖∑ b, conj (φ a b x) • star (1 - (α : ℂ) • (h.op.V * h.op.G α e)) (so b (gr e x))‖ₑ ^ 2
      = ENNReal.ofReal (‖∑ b, φ a b x • h.gam α e x b‖ ^ 2) := fun a => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    congr 3
    funext b
    rw [h.real, h.op.star_one_sub hα he, gam]
  simp only [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
  congr 1
  have h2 := sum_sq_dgm (on_vc (Rm φ x)) (ev (Rm φ x)) (h.gam α e x)
  simp only [← h.coe_dgm] at h2
  rw [h2]
  simp only [ll, sq_abs]

/-- **Lower bound for the kernel** in the direction of an eigenvector of `V(x)`. -/
theorem norm_gam_ge {K : ℝ} (hK : 0 ≤ K) (hL : ∀ a b x y, ‖VV φ a b y - VV φ a b x‖ ≤ K * ‖y - x‖)
    (hα : 0 ≤ α) (he : 0 < e) (x : E3) (c : Fin ν) :
    1 / (8 * π * √(e + α * ll φ c x ^ 2)) * (1 - 2 * (α * (ν * (ν * (K * √3))) / (e * √e)))
      ≤ ‖∑ b, (vc (Rm φ x) c b : ℂ) • h.gam α e x b‖ ^ 2 := by
  set m := e + α * ll φ c x ^ 2 with hm'
  have hm : 0 < m := by positivity
  have hem : e ≤ m := le_add_of_nonneg_right (by positivity)
  set n := ‖gk m‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hse : 0 < √e := sqrt_pos.mpr he
  have hsm : √e ≤ √m := sqrt_le_sqrt hem
  have hv := on_vc (Rm φ x)
  set v : Fin ν → ℂ := fun b => (vc (Rm φ x) c b : ℂ) with hvdef
  -- the free kernel in the direction `v`
  set U : H ν := ∑ b, v b • so b (gr m x) with hU
  have hUa : ∀ a, U a = v a • gr m x := fun a => by
    rw [hU, sum_co, Finset.sum_eq_single a]
    · rw [smul_co, so_apply, ite_eq_left rfl]
    · intro b _ hb; rw [smul_co, so_apply, ite_eq_right (Ne.symm hb), smul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hUn : ‖U‖ = n := by
    have h1 : ‖U‖ ^ 2 = n ^ 2 := by
      rw [norm_sq_co]
      simp only [hUa, norm_smul, mul_pow, norm_gr, hvdef, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_mul]
      have h2 := hv.row c c
      rw [ite_eq_left rfl] at h2
      simp only [sq] at h2 ⊢
      rw [h2, one_mul]
    exact (pow_left_inj₀ (norm_nonneg _) hn0 two_ne_zero).mp h1
  have hvn : ∀ b, ‖v b‖ ≤ 1 := fun b => by
    simp only [hvdef, Complex.norm_real, Real.norm_eq_abs]; exact hv.abs_le c b
  -- frozen potential
  have hfr : ∀ a, ∑ b, VV φ a b x * v b = ((ll φ c x ^ 2 : ℝ) : ℂ) * v a := fun a => by
    have h1 : ∀ b, VV φ a b x * v b
        = ((∑ d, ll φ d x ^ 2 * vc (Rm φ x) d a * (vc (Rm φ x) c b * vc (Rm φ x) d b) : ℝ) : ℂ) :=
      fun b => by
      rw [h.VV_dgm a b x, hvdef, dgm_apply, ← Complex.ofReal_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun d _ => by ring
    simp only [h1]
    rw [← Complex.ofReal_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, hv.row, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    push_cast; rfl
  have h1 : ‖h.op.V U - ((ll φ c x ^ 2 : ℝ) : ℂ) • U‖ ≤ ν * (ν * (K * √3)) / √m * n := by
    have h2 : ∀ a, ‖(h.op.V U - ((ll φ c x ^ 2 : ℝ) : ℂ) • U) a‖ ≤ ν * (K * √3 / √m * n) := fun a => by
      have h3 : (h.op.V U - ((ll φ c x ^ 2 : ℝ) : ℂ) • U) a
          = ∑ b, v b • (mulOp (VV φ a b) (gr m x) - VV φ a b x • gr m x) := by
        rw [sub_co, smul_co, h.op_V, mF, mat_apply]
        simp only [hUa, map_smul, smul_sub, Finset.sum_sub_distrib, smul_smul]
        congr 1
        rw [← Finset.sum_smul, ← hfr a]
        congr 1
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [h3]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (K * √3 / √m * n) fun b _ => ?_).trans (by simp)
      rw [norm_smul]
      have h4 := norm_lip_sub hm (h.scV a b).bc hK x (hL a b x)
      calc _ ≤ 1 * (K * √3 / √m * n) :=
            mul_le_mul (hvn b) h4 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine (norm_le_sum _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => h2 a).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the resolvent equation
  have h0 : ∑ b, v b • h.gam α e x b
      = U - (α : ℂ) • h.op.G α e (h.op.V U - ((ll φ c x ^ 2 : ℝ) : ℂ) • U) := by
    have e1 : ∑ b, v b • h.gam α e x b = (∑ b, v b • so b (gr e x))
        - (α : ℂ) • h.op.G α e (h.op.V (∑ b, v b • so b (gr e x))) := by
      simp only [gam, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _
    have e2 : ∑ b, v b • so b (gr e x)
        = U + ((α : ℂ) * ((ll φ c x ^ 2 : ℝ) : ℂ)) • h.op.G0 e U := by
      have h2 : ((m - e : ℝ) : ℂ) = (α : ℂ) * ((ll φ c x ^ 2 : ℝ) : ℂ) := by
        rw [hm']; push_cast; ring
      have h3 := gr_resolvent he hm x
      rw [h2] at h3
      have h4 : h.op.G0 e U = ∑ b, v b • so b (G0op e (gr m x)) := by
        change dia (G0op e) U = _
        rw [hU, map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, dia_so]
      rw [h4, h3, hU, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_add, map_smul, smul_add, smul_comm (v b)]
    rw [e1, e2]
    exact h.op.gamma_alg hα he _ _
  rw [← norm_gk_sq hm, ← hn]
  set K' := ν * (ν * (K * √3)) with hK'
  have hK0 : 0 ≤ K' := by positivity
  set s := α * K' / (e * √e) with hs
  have hs0 : 0 ≤ s := by positivity
  have h2 : ‖(α : ℂ) • h.op.G α e (h.op.V U - ((ll φ c x ^ 2 : ℝ) : ℂ) • U)‖ ≤ s * n := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
    calc α * ‖h.op.G α e (h.op.V U - ((ll φ c x ^ 2 : ℝ) : ℂ) • U)‖
        ≤ α * (1 / e * (K' / √e * n)) := by
          refine mul_le_mul_of_nonneg_left ?_ hα
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          refine mul_le_mul (h.op.norm_G_le hα he) (h1.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = s * n := by rw [hs]; field_simp
  have h3 : n - s * n ≤ ‖∑ b, v b • h.gam α e x b‖ := by
    rw [h0]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [hUn]
    linarith
  rcases le_or_gt s 1 with h4 | h4
  · have h5 : 0 ≤ n - s * n := by nlinarith
    have h6 := pow_le_pow_left₀ h5 h3 2
    refine le_trans ?_ h6
    nlinarith [mul_nonneg (sq_nonneg n) (sq_nonneg s)]
  · refine le_trans ?_ (sq_nonneg _)
    nlinarith [sq_nonneg n]

/-! ### The energy integral -/

theorem T_zero' (he : 0 < e) : h.op.T 0 e = intV φ * (1 / (8 * π * √e)) := by
  rw [h.T_zero he, rpow_neg he.le, ← sqrt_eq_rpow]; field_simp

/-- `λ_c(x)² q(αλ_c(x)², e)` as a function of `(x, e)` -/
def Fc (φ : Fin ν → Fin ν → E3 → ℂ) (α : ℝ) (c : Fin ν) (p : E3 × ℝ) : ℝ :=
  ll φ c p.1 ^ 2 * q (α * ll φ c p.1 ^ 2) p.2

/-- the main term -/
def FF (φ : Fin ν → Fin ν → E3 → ℂ) (α : ℝ) (p : E3 × ℝ) : ℝ := ∑ c, Fc φ α c p

theorem Dp_upper {K : ℝ} (hK : 0 ≤ K) (hL : ∀ a b x y, ‖VV φ a b y - VV φ a b x‖ ≤ K * ‖y - x‖)
    (hα : 0 ≤ α) (he : 0 < e) :
    h.op.Dp α e ≤ (∫ x, FF φ α (x, e))
      + α * (ν * (ν * (K * √3))) * intV φ / (4 * π) * e ^ (-2 : ℝ) := by
  have hse : 0 < √e := sqrt_pos.mpr he
  set K' := ν * (ν * (K * √3)) with hK'
  have hK0 : 0 ≤ K' := by positivity
  set s := α * K' / (e * √e) with hs
  have hs0 : 0 ≤ s := by positivity
  set P : Fin ν → E3 → ℝ := fun c x => 1 / (8 * π * √(e + α * ll φ c x ^ 2)) with hP
  have hm : ∀ c x, 0 < 8 * π * √(e + α * ll φ c x ^ 2) := fun c x => by
    have : 0 < e + α * ll φ c x ^ 2 := by positivity
    have := sqrt_pos.mpr this
    positivity
  have hPm : ∀ c, Measurable (P c) := fun c => by
    have h1 := h.measurable_ll c
    exact measurable_const.div (measurable_const.mul
      (measurable_const.add (measurable_const.mul (h1.pow_const 2))).sqrt)
  have hP0 : ∀ c x, 0 ≤ P c x := fun c x => (one_div_pos.mpr (hm c x)).le
  have hP1 : ∀ c x, P c x ≤ 1 / (8 * π * √e) := fun c x => by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : √e ≤ √(e + α * ll φ c x ^ 2) := sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    gcongr
  have hPi : ∀ c, Integrable (fun x => ll φ c x ^ 2 * P c x) (volume : Measure E3) := fun c =>
    h.int_mul c (hPm c) fun x => by rw [abs_of_nonneg (hP0 c x)]; exact hP1 c x
  set S : E3 → ℝ := fun x => ∑ c, ll φ c x ^ 2 * P c x with hS
  have hSi : Integrable S (volume : Measure E3) := integrable_finsetSum _ fun c _ => hPi c
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (hP0 c x)
  have hI0 : 0 ≤ ∫ x, S x := integral_nonneg hS0
  have hSN : ∀ x, S x ≤ NN φ x * (1 / (8 * π * √e)) := fun x => by
    rw [NN, ← h.sum_ll_sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hP1 c x) (by positivity)
  have hI1 : ∫ x, S x ≤ intV φ * (1 / (8 * π * √e)) := by
    rw [← h.integral_NN, ← integral_mul_const]
    exact integral_mono hSi (h.int_NN.mul_const _) hSN
  have hT : (1 - 2 * s) * ∫ x, S x ≤ h.op.T α e := by
    rcases le_or_gt (1 - 2 * s) 0 with h1 | h1
    · exact (mul_nonpos_of_nonpos_of_nonneg h1 hI0).trans (h.op.T_nonneg hα he)
    · rw [h.op.T_eq hα he, h.hs_φG_eq hα he, ← integral_const_mul,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun x => mul_nonneg h1.le (hS0 x))
          (hSi.const_mul _).aestronglyMeasurable]
      refine ENNReal.toReal_mono ?_ (lintegral_mono fun x => ?_)
      · rw [← h.hs_φG_eq hα he]; exact h.op.hs_φG hα he
      · refine ENNReal.ofReal_le_ofReal ?_
        simp only [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        have h2 := h.norm_gam_ge hK hL hα he x c
        calc (1 - 2 * s) * (ll φ c x ^ 2 * P c x) = ll φ c x ^ 2 * (P c x * (1 - 2 * s)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hq : ∫ x, FF φ α (x, e) = intV φ * (1 / (8 * π * √e)) - ∫ x, S x := by
    rw [← h.integral_NN, ← integral_mul_const, ← integral_sub (h.int_NN.mul_const _) hSi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [FF, Fc, q, hS, hP]
    rw [NN, ← h.sum_ll_sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h3 : 2 * s * (intV φ * (1 / (8 * π * √e))) = α * K' * intV φ / (4 * π) * e ^ (-2 : ℝ) := by
    have e1 : e ^ (-2 : ℝ) = (e ^ 2)⁻¹ := by rw [rpow_neg he.le, rpow_two]
    have e2 : e * √e * √e = e ^ 2 := by rw [mul_assoc, mul_self_sqrt he.le, sq]
    have hpi := pi_ne_zero
    rw [e1, ← e2, hs]; field_simp; ring
  rw [OpData.Dp, h.T_zero' he, hq, ← h3]
  have h4 : 2 * s * ∫ x, S x ≤ 2 * s * (intV φ * (1 / (8 * π * √e))) :=
    mul_le_mul_of_nonneg_left hI1 (by positivity)
  linarith

theorem measurable_Fc (c : Fin ν) : Measurable (Fc φ α c) := by
  have h1 : Measurable fun p : E3 × ℝ => ll φ c p.1 := (h.measurable_ll c).comp measurable_fst
  have h2 : Measurable fun p : E3 × ℝ => ll φ c p.1 ^ 2 := h1.pow_const 2
  have h4 : Measurable fun p : E3 × ℝ => q (α * ll φ c p.1 ^ 2) p.2 :=
    measurable_q (h2.const_mul α) measurable_snd
  exact h2.mul h4

omit h in
theorem Fc_nonneg (hα : 0 ≤ α) (c : Fin ν) (x : E3) (he : 0 < e) : 0 ≤ Fc φ α c (x, e) :=
  mul_nonneg (by positivity) (q_nonneg (by positivity) he)

omit h in
theorem FF_nonneg (hα : 0 ≤ α) (x : E3) (he : 0 < e) : 0 ≤ FF φ α (x, e) :=
  Finset.sum_nonneg fun c _ => Fc_nonneg hα c x he

omit h in
theorem Fc_inner (hα : 0 ≤ α) (c : Fin ν) (x : E3) :
    ∫ e in Ioi (0 : ℝ), Fc φ α c (x, e) = √α / (4 * π) * ll φ c x ^ 3 := by
  have hpos : 0 ≤ α * ll φ c x ^ 2 := by positivity
  simp only [Fc]
  rw [integral_const_mul, integral_q hpos, sqrt_mul hα, sqrt_sq (ll_nonneg _ _ _)]
  ring

theorem Fc_integrable (hα : 0 ≤ α) (c : Fin ν) :
    Integrable (Fc φ α c) ((volume : Measure E3).prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff (h.measurable_Fc c).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x =>
    (q_integrable (by positivity : 0 ≤ α * ll φ c x ^ 2)).const_mul (ll φ c x ^ 2), ?_⟩
  have h1 : (fun x => ∫ e in Ioi (0 : ℝ), ‖Fc φ α c (x, e)‖)
      = fun x => ll φ c x ^ 2 * (√α / (4 * π) * ll φ c x) := by
    funext x
    have h2 : ∫ e in Ioi (0 : ℝ), ‖Fc φ α c (x, e)‖ = ∫ e in Ioi (0 : ℝ), Fc φ α c (x, e) :=
      setIntegral_congr_fun measurableSet_Ioi fun e he => by
        rw [Real.norm_eq_abs]
        exact abs_of_nonneg (Fc_nonneg hα c x he)
    rw [h2, Fc_inner hα c x]; ring
  rw [h1]
  obtain ⟨C, hC, hb⟩ := h.ll_bdd
  refine h.int_mul c (measurable_const.mul (h.measurable_ll c)) (C := √α / (4 * π) * C) fun x => ?_
  have h3 : 0 ≤ √α / (4 * π) := by positivity
  rw [abs_of_nonneg (mul_nonneg h3 (ll_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_left (hb c x) h3

theorem FF_integrable (hα : 0 ≤ α) :
    Integrable (FF φ α) ((volume : Measure E3).prod (volume.restrict (Ioi 0))) :=
  integrable_finsetSum _ fun c _ => h.Fc_integrable hα c

theorem main_integrable (hα : 0 ≤ α) :
    IntegrableOn (fun e => ∫ x, FF φ α (x, e)) (Ioi 0) := (h.FF_integrable hα).integral_prod_right

/-- the energy integral of the main term (Tonelli) -/
theorem main_integral (hα : 0 ≤ α) :
    ∫ e in Ioi 0, ∫ x, FF φ α (x, e) = √α / (4 * π) * intV32 φ := by
  rw [← integral_integral_swap (f := fun x e => FF φ α (x, e)) (h.FF_integrable hα), intV32,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [FF]
  have hi : ∀ c ∈ Finset.univ, Integrable (fun e => Fc φ α c (x, e)) (volume.restrict (Ioi 0)) :=
    fun c _ => (q_integrable (by positivity : 0 ≤ α * ll φ c x ^ 2)).const_mul (ll φ c x ^ 2)
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Fc_inner hα c x

theorem S0_le {K : ℝ} (hK : 0 ≤ K) (hL : ∀ a b x y, ‖VV φ a b y - VV φ a b x‖ ≤ K * ‖y - x‖)
    (hα : 0 < α) (hb : 0 < b) :
    h.en.S0 α ≤ √α / (4 * π) * intV32 φ + intV φ / (4 * π) * b ^ (1 / 2 : ℝ)
      + α * (ν * (ν * (K * √3))) * intV φ / (4 * π) * b⁻¹ := by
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
      + α * (ν * (ν * (K * √3))) * intV φ / (4 * π) * b⁻¹ := by
    have h3 : IntegrableOn (fun e : ℝ => e ^ (-2 : ℝ)) (Ioi b) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hb
    have h4 : ∫ e in Ioi b, e ^ (-2 : ℝ) = b⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hb]
      norm_num [rpow_neg_one]
    calc ∫ e in Ioi b, h.en.Dp α e
        ≤ ∫ e in Ioi b, ((∫ x, FF φ α (x, e))
          + α * (ν * (ν * (K * √3))) * intV φ / (4 * π) * e ^ (-2 : ℝ)) :=
          setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hb.le))
            ((hF1.mono_set (Ioi_subset_Ioi hb.le)).add (h3.const_mul _)) measurableSet_Ioi
            fun e he => h.Dp_upper hK hL hα.le (hb.trans he)
      _ = (∫ e in Ioi b, ∫ x, FF φ α (x, e))
          + α * (ν * (ν * (K * √3))) * intV φ / (4 * π) * b⁻¹ := by
          rw [integral_add (hF1.mono_set (Ioi_subset_Ioi hb.le)) (h3.const_mul _),
            integral_const_mul, h4]
      _ ≤ _ := by
          refine add_le_add_left ?_ _
          rw [← hF2]
          refine setIntegral_mono_set hF1 ?_ (Eventually.of_forall (Ioi_subset_Ioi hb.le))
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun e he => ?_)
          exact integral_nonneg fun x => FF_nonneg hα.le x he
  linarith

/-- **The upper bound**: `S₀(a) ≤ √a/(4π) ∫ tr V^(3/2)` for every `a > 0`. -/
theorem S0_upper (ha : 0 < a) : h.en.S0 a / √a ≤ intV32 φ / (4 * π) := by
  obtain ⟨K, hK, hL⟩ := h.exists_lip
  set K' := ν * (ν * (K * √3)) with hK'
  have hlim : Tendsto (fun β : ℝ => intV32 φ / (4 * π) + intV φ / (4 * π) * β ^ (-(1 / 8) : ℝ)
      + K' * intV φ / (4 * π) * β ^ (-(1 / 4) : ℝ)) atTop (𝓝 (intV32 φ / (4 * π))) := by
    have h1 := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
      (intV φ / (4 * π))).const_add (intV32 φ / (4 * π))).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
        (K' * intV φ / (4 * π)))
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
  linear_combination (K' * intV φ / (4 * π)) * e2

end RT

end

end BeatLieb.V2.Nd
