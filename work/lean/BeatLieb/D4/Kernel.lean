module

public import BeatLieb.D4.Modul
public import BeatLieb.Trace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Operators given by a kernel `x ↦ k x ∈ L²`, and their Hilbert–Schmidt norm
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

instance fact2 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- `L²(ℝ⁴)` is separable, so a Hilbert basis is countable. -/
instance countable_stdIdx4 : Countable (stdIdx L2) := by
  have hb := (stdB L2).orthonormal
  have : SecondCountableTopology L2 := inferInstance
  have h : (Set.univ : Set (stdIdx L2)).PairwiseDisjoint
      fun i => Metric.ball (stdB L2 i) (1 / 2) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    have h2 : ‖stdB L2 i - stdB L2 j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hb.1 i, hb.1 j, hb.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (stdB L2 i - stdB L2 j)]
  exact Set.countable_univ_iff.mp (h.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    fun i _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)

theorem eNorm_sq_L2 (f : L2) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem inner_L2 (f g : L2) : ⟪f, g⟫ = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply]; ring

/-- **The Hilbert–Schmidt norm of an operator with a kernel.** -/
theorem hs_kernel {A : L2 →L[ℂ] L2} {k : E4 → L2}
    (hk : ∀ u : L2, A u =ᵐ[volume] fun x => ⟪k x, u⟫) : hs A = ∫⁻ x, ‖k x‖ₑ ^ 2 := by
  have h1 : ∀ i, ‖A (stdB L2 i)‖ₑ ^ 2 = ∫⁻ x, ‖⟪k x, stdB L2 i⟫‖ₑ ^ 2 := fun i => by
    rw [eNorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [hk (stdB L2 i)] with x hx
    rw [hx]
  rw [hs, hsSq]
  simp_rw [h1]
  rw [← lintegral_tsum]
  · refine lintegral_congr fun x => ?_
    rw [← (stdB L2).tsum_eNorm_inner_sq (k x)]
    refine tsum_congr fun i => ?_
    rw [← inner_conj_symm, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
  · intro i
    exact (((Lp.aestronglyMeasurable (A (stdB L2 i))).congr (hk _)).eNorm).pow_const 2

/-- multiplying by `φ` on the left -/
theorem hs_mulOp_kernel {A : L2 →L[ℂ] L2} {k : E4 → L2} {φ : E4 → ℂ} (hφ : BC φ)
    (hk : ∀ u : L2, A u =ᵐ[volume] fun x => ⟪k x, u⟫) :
    hs (mulOp φ * A) = ∫⁻ x, ‖φ x‖ₑ ^ 2 * ‖k x‖ₑ ^ 2 := by
  rw [hs_kernel (k := fun x => conj (φ x) • k x)]
  · refine lintegral_congr fun x => ?_
    rw [eNorm_smul, mul_pow, ← ofReal_norm (conj (φ x)), RCLike.norm_conj, ofReal_norm]
  · intro u
    filter_upwards [coeFn_mulOp hφ (A u), hk u] with x h1 h2
    change mulOp φ (A u) x = _
    rw [h1, h2, inner_smul_left, Complex.conj_conj]

theorem norm_Fi (g : L2) : ‖Fi g‖ = ‖g‖ := (Lp.fourierTransformₗᵢ E4 ℂ).symm.norm_map g
theorem norm_Fo (g : L2) : ‖Fo g‖ = ‖g‖ := (Lp.fourierTransformₗᵢ E4 ℂ).norm_map g

theorem mulOp_comm {m n : E4 → ℂ} (hm : BC m) (hn : BC n) :
    mulOp m * mulOp n = mulOp n * mulOp m := by
  rw [mulOp_mul hm hn, mulOp_mul hn hm]; congr 1; funext x; ring

end

end BeatLieb.D4
