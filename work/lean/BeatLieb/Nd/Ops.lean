module

public import BeatLieb.Nd.Mat

/-!
# The operators on `L²(ℝ³; ℂ^ν)` for a matrix potential

`φ` is a symmetric matrix of real test functions and `V = φ²`. The abstract part of the proof only
needs the structure `OpData`, which is proved here for `-Δ + V` on `L²(ℝ³; ℂ^ν)`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate ENNReal

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ}

/-- `L²(ℝ³; ℂ^ν)` -/
abbrev H (ν : ℕ) := HK ν L2

/-- a symmetric matrix of real test functions -/
structure RT (φ : Fin ν → Fin ν → E3 → ℂ) : Prop where
  rt : ∀ a b, BeatLieb.RT (φ a b)
  symm : ∀ a b, φ a b = φ b a

/-- the matrix potential `V = φ²` -/
def VV (φ : Fin ν → Fin ν → E3 → ℂ) (a b : Fin ν) (x : E3) : ℂ := ∑ c, φ a c x * φ c b x

/-! ### Finite sums -/

theorem sc_zero : SC (fun _ : E3 => (0 : ℂ)) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem sc_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} (hf : ∀ i ∈ s, SC (f i)) :
    SC fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sc_zero
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      funext x; rw [Finset.sum_insert hi]
    rw [h3]
    exact ⟨h1.smooth.add h2.smooth, h1.supp.add h2.supp⟩

theorem bc_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} (hf : ∀ i ∈ s, BC (f i)) :
    BC fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BC.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem mulOp_zero : mulOp (fun _ => 0) = 0 := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_mulOp (BC.const 0) f, Lp.coeFn_zero ℂ 2 (volume : Measure E3)] with x h1 h2
  rw [h1, zero_mul]; exact h2.symm

theorem mulOp_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} (hf : ∀ i ∈ s, BC (f i)) :
    ∑ i ∈ s, mulOp (f i) = mulOp fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulOp_zero]
  | insert i s hi ih =>
    have h2 : ∀ j ∈ s, BC (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ih h2, mulOp_add (hf i (Finset.mem_insert_self _ _)) (bc_sum s h2)]
    simp only [Finset.sum_insert hi]

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℂ} (hf : ∀ i ∈ s, SC (f i)) (j : Fin 3)
    (x : E3) : pd j (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, pd j (f i) x := by
  simp only [pd]
  rw [fderiv_fun_sum fun i hi => (hf i hi).diff x, _root_.sum_apply]

/-! ### Multiplication by a matrix of functions -/

/-- multiplication by a matrix of functions -/
def mF (F : Fin ν → Fin ν → E3 → ℂ) : H ν →L[ℂ] H ν := mat fun a b => mulOp (F a b)

theorem mF_mul {F G : Fin ν → Fin ν → E3 → ℂ} (hF : ∀ a b, BC (F a b)) (hG : ∀ a b, BC (G a b)) :
    mF F * mF G = mF fun a b x => ∑ c, F a c x * G c b x := by
  rw [mF, mF, mat_mul, mF]
  congr 1; funext a b
  rw [← mulOp_sum _ fun c _ => (hF a c).mul (hG c b)]
  exact Finset.sum_congr rfl fun c _ => mulOp_mul (hF a c) (hG c b)

theorem mF_add {F G : Fin ν → Fin ν → E3 → ℂ} (hF : ∀ a b, BC (F a b)) (hG : ∀ a b, BC (G a b)) :
    mF F + mF G = mF fun a b x => F a b x + G a b x := by
  rw [mF, mF, mat_add, mF]
  congr 1; funext a b
  exact mulOp_add (hF a b) (hG a b)

theorem star_mF {F : Fin ν → Fin ν → E3 → ℂ} (hF : ∀ a b, BC (F a b))
    (hr : ∀ a b x, conj (F a b x) = F a b x) (hs : ∀ a b, F a b = F b a) : star (mF F) = mF F := by
  rw [mF, star_mat]
  congr 1; funext a b
  rw [hs a b, star_mulOp (hF b a)]
  congr 1; funext x; exact hr b a x

theorem dia_comm_mF {X : L2 →L[ℂ] L2} {F : Fin ν → Fin ν → E3 → ℂ}
    (h : ∀ a b, X * mulOp (F a b) = mulOp (F a b) * X) : dia X * mF F = mF F * dia X := by
  rw [mF, dia_mul_mat, mat_mul_dia]
  congr 1; funext a b; exact h a b

theorem prod_mF {j : Fin 3} {E : ℝ} (hE : 0 < E) {F F' : Fin ν → Fin ν → E3 → ℂ}
    (h : ∀ a b, DerivPair j (F a b) (F' a b)) :
    dia (D0op j E) * mF F * dia (G0op E) - dia (G0op E) * mF F * dia (D0op j E)
      = dia (G0op E) * mF F' * dia (G0op E) := by
  rw [mF, mF, dia_mul_mat, dia_mul_mat, dia_mul_mat, mat_mul_dia, mat_mul_dia, mat_mul_dia, mat_sub]
  congr 1; funext a b
  exact prod_rule0 hE (h a b)

/-! ### Kernels and Hilbert–Schmidt norms -/

instance countable_stdIdxH : Countable (stdIdx (H ν)) := by
  have hb := (stdB (H ν)).orthonormal
  have : SecondCountableTopology (H ν) := inferInstance
  have h : (Set.univ : Set (stdIdx (H ν))).PairwiseDisjoint
      fun i => Metric.ball (stdB (H ν) i) (1 / 2) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    have h2 : ‖stdB (H ν) i - stdB (H ν) j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hb.1 i, hb.1 j, hb.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (stdB (H ν) i - stdB (H ν) j)]
  exact Set.countable_univ_iff.mp (h.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    fun i _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)

theorem eNorm_sq_co (u : H ν) : ‖u‖ₑ ^ 2 = ∑ a, ‖u a‖ₑ ^ 2 := by
  have h : ‖u‖ₑ ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h, norm_sq_co, ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The Hilbert–Schmidt norm of an operator with a kernel.** -/
theorem hs_kernelV {A : H ν →L[ℂ] H ν} {k : Fin ν → E3 → H ν}
    (hk : ∀ (u : H ν) a, A u a =ᵐ[volume] fun x => ⟪k a x, u⟫) :
    hs A = ∑ a, ∫⁻ x, ‖k a x‖ₑ ^ 2 := by
  have h1 : ∀ i, ‖A (stdB (H ν) i)‖ₑ ^ 2 = ∑ a, ∫⁻ x, ‖⟪k a x, stdB (H ν) i⟫‖ₑ ^ 2 := fun i => by
    rw [eNorm_sq_co]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eNorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [hk (stdB (H ν) i) a] with x hx
    rw [hx]
  rw [hs, hsSq]
  simp_rw [h1]
  rw [Summable.tsum_finsetSum fun a _ => CompleteLattice.summable]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← lintegral_tsum]
  · refine lintegral_congr fun x => ?_
    rw [← (stdB (H ν)).tsum_eNorm_inner_sq (k a x)]
    refine tsum_congr fun i => ?_
    rw [← inner_conj_symm, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
  · intro i
    exact (((Lp.aestronglyMeasurable (A (stdB (H ν) i) a)).congr (hk _ a)).eNorm).pow_const 2

theorem aem_kernelV {A : H ν →L[ℂ] H ν} {k : Fin ν → E3 → H ν}
    (hk : ∀ (u : H ν) a, A u a =ᵐ[volume] fun x => ⟪k a x, u⟫) (a : Fin ν) :
    AEMeasurable (fun x => ‖k a x‖ₑ ^ 2) := by
  have h1 : ∀ i, AEMeasurable (fun x => ‖⟪k a x, stdB (H ν) i⟫‖ₑ ^ 2) := fun i =>
    (((Lp.aestronglyMeasurable (A (stdB (H ν) i) a)).congr (hk _ a)).eNorm).pow_const 2
  have h2 : (fun x => ‖k a x‖ₑ ^ 2) = fun x => ∑' i, ‖⟪k a x, stdB (H ν) i⟫‖ₑ ^ 2 := by
    funext x
    rw [← (stdB (H ν)).tsum_eNorm_inner_sq (k a x)]
    refine tsum_congr fun i => ?_
    rw [← inner_conj_symm, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
  rw [h2]
  exact AEMeasurable.tsum h1

section G0
variable {E : ℝ} (hE : 0 < E) {F : Fin ν → Fin ν → E3 → ℂ} (hF : ∀ a b, BC (F a b))
include hE hF

theorem coeFn_mF_G0 (u : H ν) (a : Fin ν) : mF F (dia (G0op E) u) a
    =ᵐ[volume] fun x => ∑ b, F a b x * ⟪so b (gr E x), u⟫ := by
  have h1 : mF F (dia (G0op E) u) a = ∑ b, mulOp (F a b) (G0op E (u b)) := by
    rw [mF, mat_apply]; simp only [dia_apply]
  rw [h1]
  have h2 : ∀ᵐ x ∂(volume : Measure E3), ∀ b, mulOp (F a b) (G0op E (u b)) x
      = F a b x * ⟪so b (gr E x), u⟫ := by
    refine ae_all_iff.mpr fun b => ?_
    filter_upwards [coeFn_mulOp (hF a b) (G0op E (u b)), G0op_rep hE (u b)] with x h3 h4
    rw [h3, h4, inner_so]
  filter_upwards [h2, Lp.coeFn_fun_finsetSum Finset.univ fun b => mulOp (F a b) (G0op E (u b))]
    with x h3 h4
  rw [h4]
  exact Finset.sum_congr rfl fun b _ => h3 b

theorem hs_F_G0 (B : H ν →L[ℂ] H ν) : hs (mF F * (dia (G0op E) * B))
    = ∑ a, ∫⁻ x, ‖∑ b, conj (F a b x) • star B (so b (gr E x))‖ₑ ^ 2 := by
  refine hs_kernelV fun u a => ?_
  refine (coeFn_mF_G0 hE hF (B u) a).trans (Eventually.of_forall fun x => ?_)
  simp only [sum_inner, inner_smul_left, Complex.conj_conj, inner_star_left]

/-- the sum over `a` inside the integral -/
theorem hs_F_G0_sum (B : H ν →L[ℂ] H ν) : hs (mF F * (dia (G0op E) * B))
    = ∫⁻ x, ∑ a, ‖∑ b, conj (F a b x) • star B (so b (gr E x))‖ₑ ^ 2 := by
  rw [hs_F_G0 hE hF B, lintegral_finsetSum']
  intro a _
  refine aem_kernelV (A := mF F * (dia (G0op E) * B))
    (k := fun a x => ∑ b, conj (F a b x) • star B (so b (gr E x))) (fun u a => ?_) a
  refine (coeFn_mF_G0 hE hF (B u) a).trans (Eventually.of_forall fun x => ?_)
  simp only [sum_inner, inner_smul_left, Complex.conj_conj, inner_star_left]

theorem hs_F_G0' : hs (mF F * dia (G0op E))
    = ‖gk E‖ₑ ^ 2 * ∑ a, ∑ b, ∫⁻ x, ‖F a b x‖ₑ ^ 2 := by
  have h := hs_F_G0 hE hF 1
  rw [mul_one] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← lintegral_finsetSum _ fun b _ => ((hF a b).cont.measurable.eNorm.pow_const 2),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  refine lintegral_congr fun x => ?_
  rw [eNorm_sq_co, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (∑ c, conj (F a c x) • star (1 : H ν →L[ℂ] H ν) (so c (gr E x))) b
      = conj (F a b x) • gr E x := by
    rw [sum_co, Finset.sum_eq_single b]
    · rw [star_one, smul_co]
      change _ • so b (gr E x) b = _
      rw [so_apply, ite_eq_left rfl]
    · intro c _ hc
      rw [star_one, smul_co]
      change _ • so c (gr E x) b = _
      rw [so_apply, ite_eq_right (Ne.symm hc), smul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [h1, eNorm_smul, mul_pow, mul_comm]
  congr 2
  · rw [← ofReal_norm, norm_gr, ofReal_norm]
  · rw [← ofReal_norm (conj (F a b x)), RCLike.norm_conj, ofReal_norm]

theorem isHS_F_G0 (h2 : ∀ a b, MemLp (F a b) 2 (volume : Measure E3)) :
    IsHS (mF F * dia (G0op E)) := by
  rw [IsHS, hs_F_G0' hE hF]
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) ?_
  exact ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun b _ => lintegral_sq_lt_top (h2 a b)

end G0

namespace RT
variable {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)
include h

theorem sc (a b : Fin ν) : SC (φ a b) := (h.rt a b).sc
theorem bc (a b : Fin ν) : BC (φ a b) := (h.sc a b).bc
theorem real (a b : Fin ν) (x : E3) : conj (φ a b x) = φ a b x := (h.rt a b).real x

theorem scV (a b : Fin ν) : SC (VV φ a b) := sc_sum _ fun c _ => (h.sc a c).mul (h.sc c b)

theorem realV (a b : Fin ν) (x : E3) : conj (VV φ a b x) = VV φ a b x := by
  simp only [VV, map_sum, map_mul, h.real]

theorem symmV (a b : Fin ν) : VV φ a b = VV φ b a := by
  funext x
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h.symm a c, h.symm c b, mul_comm]

/-- `V = φ²` is again a symmetric matrix of real test functions -/
theorem rtV : RT (VV φ) := ⟨fun a b => ⟨h.scV a b, h.realV a b⟩, h.symmV⟩

theorem mF_VV : mF φ * mF φ = mF (VV φ) := mF_mul h.bc h.bc

theorem star_mF' : star (mF φ) = mF φ := star_mF h.bc h.real h.symm

/-- the matrix `∂ⱼφ` -/
theorem pd (j : Fin 3) : RT fun a b => BeatLieb.pd j (φ a b) :=
  ⟨fun a b => ⟨(h.sc a b).pd j, SC.conj_pd (h.real a b) j⟩, fun a b => by simp only [h.symm a b]⟩

theorem isHS {E : ℝ} (hE : 0 < E) : IsHS (mF φ * dia (G0op E)) :=
  isHS_F_G0 hE h.bc fun a b => (h.sc a b).memLp 2

/-- `G₀ (∂ⱼV) G₀` is trace class: `∂ⱼV = (∂ⱼφ)φ + φ(∂ⱼφ)` -/
theorem tc_V1 (j : Fin 3) {E : ℝ} (hE : 0 < E) :
    dia (G0op E) * mF (fun a b => BeatLieb.pd j (VV φ a b)) * dia (G0op E) ∈ TC (H ν) := by
  have h1 := h.pd j
  have e1 : mF (fun a b => BeatLieb.pd j (VV φ a b))
      = mF (fun a b => BeatLieb.pd j (φ a b)) * mF φ + mF φ * mF fun a b => BeatLieb.pd j (φ a b) := by
    rw [mF_mul h1.bc h.bc, mF_mul h.bc h1.bc, mF_add
      (fun a b => bc_sum _ fun c _ => (h1.bc a c).mul (h.bc c b))
      (fun a b => bc_sum _ fun c _ => (h.bc a c).mul (h1.bc c b))]
    congr 1; funext a b x
    rw [← Finset.sum_add_distrib]
    refine (pd_sum _ (fun c _ => (h.sc a c).mul (h.sc c b)) j x).trans ?_
    exact Finset.sum_congr rfl fun c _ => (h.sc a c).pd_mul (h.sc c b) j x
  have a1 := h.isHS hE
  have a2 := h1.isHS hE
  have s0 : star (dia (G0op E) : H ν →L[ℂ] H ν) = dia (G0op E) := by rw [star_dia, star_G0op hE]
  have s1 : star (mF φ * dia (G0op E)) = dia (G0op E) * mF φ := by
    rw [star_mul, s0, h.star_mF']
  have s2 : star (mF (fun a b => BeatLieb.pd j (φ a b)) * dia (G0op E))
      = dia (G0op E) * mF fun a b => BeatLieb.pd j (φ a b) := by
    rw [star_mul, s0, h1.star_mF']
  have e2 : dia (G0op E) * mF (fun a b => BeatLieb.pd j (VV φ a b)) * dia (G0op E)
      = star (mF (fun a b => BeatLieb.pd j (φ a b)) * dia (G0op E)) * (mF φ * dia (G0op E))
        + star (mF φ * dia (G0op E)) * (mF (fun a b => BeatLieb.pd j (φ a b)) * dia (G0op E)) := by
    rw [e1, s1, s2]; simp only [mul_add, add_mul, mul_assoc]
  rw [e2]
  exact add_mem (mul_mem_TC a2.star a1) (mul_mem_TC a1.star a2)

/-- **The concrete operators**: `G₀ = (-Δ+E)⁻¹` and multiplication by `φ` on `L²(ℝ³; ℂ^ν)`. -/
def op : OpData (H ν) where
  G0 E := dia (G0op E)
  D0 j E := dia (D0op j E)
  φ := mF φ
  V1 j := mF fun a b => BeatLieb.pd j (VV φ a b)
  V2 i j := mF fun a b => BeatLieb.pd j (BeatLieb.pd i (VV φ a b))
  star_G0 hE := by rw [star_dia, star_G0op hE]
  star_D0 j _ hE := by rw [star_dia, star_D0op hE j, dia_neg]
  star_φ := h.star_mF'
  star_V1 j := (h.rtV.pd j).star_mF'
  V2_symm i j := by congr 1; funext a b x; exact (h.scV a b).pd_comm j i x
  comm_G0_D0 j _ hE := by rw [dia_mul, dia_mul, comm_G0op_D0op hE j]
  comm_D0 i j _ hE := by rw [dia_mul, dia_mul, comm_D0op hE i j]
  sum_D0 hE := by
    simp only [dia_mul]
    rw [dia_sum, sum_D0op hE, dia_smul, dia_sub]
  res_G0 hE hE' := by rw [dia_sub, dia_mul, dia_smul, res_G0op hE hE']
  res_D0 j _ _ hE hE' := by rw [dia_sub, dia_mul, dia_smul, res_D0op hE hE' j]
  prod_V j _ hE := by
    rw [h.mF_VV]; exact prod_mF hE fun a b => (h.scV a b).derivPair j
  prod_V1 i j _ hE := prod_mF hE fun a b => ((h.scV a b).pd i).derivPair j
  hs_φ hE := h.isHS hE
  tc_V1 j _ hE := h.tc_V1 j hE
  U j t := dia (Uop j t)
  U_zero j := by rw [Uop_zero, dia_one]
  U_star_mul j t := by rw [star_dia, dia_mul, Uop, star_mul_chi, dia_one]
  U_mul_star j t := by rw [star_dia, dia_mul, Uop, mul_star_chi, dia_one]
  U_φ j t := dia_comm_mF fun a b => mulOp_comm (BC_chi _) (h.bc a b)
  U_V1 j t i := dia_comm_mF fun a b => mulOp_comm (BC_chi _) ((h.scV a b).pd i).bc
  M j E t := dia (Mop j E t)
  U_G0 j t _ hE := by rw [star_dia, dia_mul, dia_mul, dia_mul, Uop_G0op hE j t]
  U_G0' j t _ hE := by rw [star_dia, dia_mul, dia_mul, dia_mul, Uop_G0op' hE j t]
  M_zero j _ hE := by rw [Mop_zero hE j, dia_one]
  deriv_M j _ hE := by rw [dia_smul]; exact hasDerivAt_dia (deriv_Mop hE j)
  deriv_D0 j k E hE := by
    have h1 := hasDerivAt_dia (ν := ν) (deriv_conj_D0 hE j k)
    simp only [star_dia, dia_mul]
    convert h1 using 1
    rw [dia_smul, ← dia_sub]
    congr 1
    split_ifs
    · rw [dia_smul]
    · rw [dia_zero]

end RT

end

end BeatLieb.V2.Nd
