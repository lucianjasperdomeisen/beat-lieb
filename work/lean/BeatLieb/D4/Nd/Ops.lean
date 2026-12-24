module

public import BeatLieb.Nd.Mat
public import BeatLieb.D4.Kernel
public import BeatLieb.D4.Concrete
public import BeatLieb.D4.OpD

/-!
# The operators on `L²(ℝ⁴; ℂ^ν)` for a matrix potential

`φ` is a symmetric matrix of real test functions and `V = φ²`. The abstract resolvent needs the
structure `OpD`, which is proved here for `-Δ + V` on `L²(ℝ⁴; ℂ^ν)`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open BeatLieb.V2.Nd (HK hv hv_apply hk_ext add_co sub_co neg_co zero_co smul_co inner_co norm_sq_co
  norm_co_le pr pr_apply sum_co norm_le_sum so so_apply norm_so inner_so sum_so op_ext mat mat_apply
  dia dia_apply mat_mul dia_mul_mat mat_mul_dia mat_add mat_sub dia_mul dia_add dia_sub dia_neg
  dia_smul dia_one dia_zero dia_sum norm_dia_le dia_so star_mat star_dia)
open scoped ComplexConjugate ENNReal

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ}

/-- `L²(ℝ⁴; ℂ^ν)` -/
abbrev H (ν : ℕ) := HK ν L2

/-- a symmetric matrix of real test functions -/
structure RT (φ : Fin ν → Fin ν → E4 → ℂ) : Prop where
  rt : ∀ a b, D4.RT (φ a b)
  symm : ∀ a b, φ a b = φ b a

/-- the matrix potential `V = φ²` -/
def VV (φ : Fin ν → Fin ν → E4 → ℂ) (a b : Fin ν) (x : E4) : ℂ := ∑ c, φ a c x * φ c b x

/-! ### Finite sums -/

theorem sc_zero : SC (fun _ : E4 => (0 : ℂ)) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem sc_sum {ι : Type*} (s : Finset ι) {f : ι → E4 → ℂ} (hf : ∀ i ∈ s, SC (f i)) :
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

theorem bc_sum {ι : Type*} (s : Finset ι) {f : ι → E4 → ℂ} (hf : ∀ i ∈ s, BC (f i)) :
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
  filter_upwards [coeFn_mulOp (BC.const 0) f, Lp.coeFn_zero ℂ 2 (volume : Measure E4)] with x h1 h2
  rw [h1, zero_mul]; exact h2.symm

theorem mulOp_sum {ι : Type*} (s : Finset ι) {f : ι → E4 → ℂ} (hf : ∀ i ∈ s, BC (f i)) :
    ∑ i ∈ s, mulOp (f i) = mulOp fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulOp_zero]
  | insert i s hi ih =>
    have h2 : ∀ j ∈ s, BC (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ih h2, mulOp_add (hf i (Finset.mem_insert_self _ _)) (bc_sum s h2)]
    simp only [Finset.sum_insert hi]

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → E4 → ℂ} (hf : ∀ i ∈ s, SC (f i)) (j : Fin 4)
    (x : E4) : pd j (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, pd j (f i) x := by
  simp only [pd]
  rw [fderiv_fun_sum fun i hi => (hf i hi).diff x, _root_.sum_apply]

/-! ### Multiplication by a matrix of functions -/

/-- multiplication by a matrix of functions -/
def mF (F : Fin ν → Fin ν → E4 → ℂ) : H ν →L[ℂ] H ν := mat fun a b => mulOp (F a b)

theorem mF_mul {F G : Fin ν → Fin ν → E4 → ℂ} (hF : ∀ a b, BC (F a b)) (hG : ∀ a b, BC (G a b)) :
    mF F * mF G = mF fun a b x => ∑ c, F a c x * G c b x := by
  rw [mF, mF, mat_mul, mF]
  congr 1; funext a b
  rw [← mulOp_sum _ fun c _ => (hF a c).mul (hG c b)]
  exact Finset.sum_congr rfl fun c _ => mulOp_mul (hF a c) (hG c b)

theorem mF_add {F G : Fin ν → Fin ν → E4 → ℂ} (hF : ∀ a b, BC (F a b)) (hG : ∀ a b, BC (G a b)) :
    mF F + mF G = mF fun a b x => F a b x + G a b x := by
  rw [mF, mF, mat_add, mF]
  congr 1; funext a b
  exact mulOp_add (hF a b) (hG a b)

theorem star_mF {F : Fin ν → Fin ν → E4 → ℂ} (hF : ∀ a b, BC (F a b))
    (hr : ∀ a b x, conj (F a b x) = F a b x) (hs : ∀ a b, F a b = F b a) : star (mF F) = mF F := by
  rw [mF, star_mat]
  congr 1; funext a b
  rw [hs a b, star_mulOp (hF b a)]
  congr 1; funext x; exact hr b a x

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
theorem hs_kernelV {A : H ν →L[ℂ] H ν} {k : Fin ν → E4 → H ν}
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

theorem aem_kernelV {A : H ν →L[ℂ] H ν} {k : Fin ν → E4 → H ν}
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

namespace RT
variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)
include h

theorem sc (a b : Fin ν) : SC (φ a b) := (h.rt a b).sc
theorem bc (a b : Fin ν) : BC (φ a b) := (h.sc a b).bc
theorem real (a b : Fin ν) (x : E4) : conj (φ a b x) = φ a b x := (h.rt a b).real x

theorem scV (a b : Fin ν) : SC (VV φ a b) := sc_sum _ fun c _ => (h.sc a c).mul (h.sc c b)

theorem realV (a b : Fin ν) (x : E4) : conj (VV φ a b x) = VV φ a b x := by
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
theorem pd (j : Fin 4) : RT fun a b => D4.pd j (φ a b) :=
  ⟨fun a b => ⟨(h.sc a b).pd j, SC.conj_pd (h.real a b) j⟩, fun a b => by simp only [h.symm a b]⟩

/-- **The concrete operators**: `G₀ = (-Δ+E)⁻¹` and multiplication by `φ` on `L²(ℝ⁴; ℂ^ν)`. -/
def op : OpD (H ν) where
  G0 E := dia (G0op E)
  D0 j E := dia (D0op j E)
  φ := mF φ
  star_G0 hE := by rw [star_dia, star_G0op hE]
  star_D0 j _ hE := by rw [star_dia, star_D0op hE j, dia_neg]
  star_φ := h.star_mF'
  sum_D0 hE := by
    simp only [dia_mul]
    rw [dia_sum, sum_D0op hE, dia_smul, dia_sub]
  res_G0 hE hE' := by rw [dia_sub, dia_mul, dia_smul, res_G0op hE hE']

end RT

end

end BeatLieb.D4.Nd
