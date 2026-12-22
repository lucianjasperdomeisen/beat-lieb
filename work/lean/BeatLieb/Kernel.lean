module

public import BeatLieb.Modul
public import BeatLieb.Trace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Operators given by a kernel `x ↦ k x ∈ L²`, and their Hilbert–Schmidt norm
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- `L²(ℝ³)` is separable, so a Hilbert basis is countable. -/
instance countable_stdIdx : Countable (stdIdx L2) := by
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
theorem hs_kernel {A : L2 →L[ℂ] L2} {k : E3 → L2}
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
theorem hs_mulOp_kernel {A : L2 →L[ℂ] L2} {k : E3 → L2} {φ : E3 → ℂ} (hφ : BC φ)
    (hk : ∀ u : L2, A u =ᵐ[volume] fun x => ⟪k x, u⟫) :
    hs (mulOp φ * A) = ∫⁻ x, ‖φ x‖ₑ ^ 2 * ‖k x‖ₑ ^ 2 := by
  rw [hs_kernel (k := fun x => conj (φ x) • k x)]
  · refine lintegral_congr fun x => ?_
    rw [eNorm_smul, mul_pow, ← ofReal_norm (conj (φ x)), RCLike.norm_conj, ofReal_norm]
  · intro u
    filter_upwards [coeFn_mulOp hφ (A u), hk u] with x h1 h2
    change mulOp φ (A u) x = _
    rw [h1, h2, inner_smul_left, Complex.conj_conj]

/-! ### Kernels of Fourier multipliers -/

/-- the function whose Fourier transform is `e^{-2πi⟨x,ξ⟩}k(ξ)`: `k̂` moved to the point `x` -/
def Ke (k : L2) (x : E3) : L2 := Fi (star (mulOp (chi x)) k)

theorem kernel_em {m : E3 → ℂ} (hm : BC m) (ht : m.HasTemperateGrowth) {k : L2}
    (hk : k =ᵐ[volume] fun ξ => conj (m ξ)) (ψ : 𝓢(E3, ℂ)) :
    Fi (mulOp m (em ψ)) =ᵐ[volume] fun x => ⟪star (mulOp (chi x)) k, em ψ⟫ := by
  rw [mulOp_em hm ht, Fi_em]
  filter_upwards [coeFn_em (𝓕⁻ (smulLeftCLM ℂ m ψ))] with x hx
  rw [hx, fourierInv_coe, Real.fourierInv_eq', inner_L2, star_mulOp (BC_chi x)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp (BC_chi x).star' k, hk, coeFn_em ψ] with ξ h1 h2 h3
  rw [h1, h2, h3, map_mul, Complex.conj_conj, Complex.conj_conj, smulLeftCLM_apply_apply ht,
    chi, real_inner_comm, smul_eq_mul, smul_eq_mul]
  ring_nf

theorem kernel_rep {m : E3 → ℂ} (hm : BC m) (ht : m.HasTemperateGrowth) {k : L2}
    (hk : k =ᵐ[volume] fun ξ => conj (m ξ)) (u : L2) :
    fm m u =ᵐ[volume] fun x => ⟪Ke k x, u⟫ := by
  have h : ∀ v : L2, Fi (mulOp m v) =ᵐ[volume] fun x => ⟪star (mulOp (chi x)) k, v⟫ := by
    intro v
    have hcl : IsClosed {v : L2 | Fi (mulOp m v) =ᵐ[volume]
        fun x => ⟪star (mulOp (chi x)) k, v⟫} := by
      refine IsSeqClosed.isClosed fun vs v hvs hv => ?_
      have h1 : Tendsto (fun n => Fi (mulOp m (vs n))) atTop (𝓝 (Fi (mulOp m v))) :=
        ((Fi.continuous.comp (mulOp m).continuous).tendsto v).comp hv
      obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
      have h3 : ∀ᵐ x ∂(volume : Measure E3), ∀ n,
          Fi (mulOp m (vs n)) x = ⟪star (mulOp (chi x)) k, vs n⟫ := ae_all_iff.mpr hvs
      filter_upwards [h2, h3] with x h4 h5
      refine tendsto_nhds_unique h4 ?_
      simp only [h5]
      exact (tendsto_const_nhds.inner hv).comp hns.tendsto_atTop
    have hd : DenseRange (toLpCLM ℂ (E := E3) ℂ 2 volume) := denseRange_toLpCLM ENNReal.ofNat_ne_top
    exact hd.induction_on v hcl fun ψ => kernel_em hm ht hk ψ
  refine (h (Fo u)).trans (Eventually.of_forall fun x => ?_)
  change ⟪star (mulOp (chi x)) k, Fo u⟫ = ⟪Fi (star (mulOp (chi x)) k), u⟫
  rw [← star_Fo]
  exact (inner_star_left Fo _ u).symm

theorem norm_star_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : H →L[ℂ] H} (h : U * star U = 1) (k : H) : ‖star U k‖ = ‖k‖ := by
  have h2 : ⟪star U k, star U k⟫ = ⟪k, k⟫ := by
    rw [inner_star_left]
    exact congrArg (fun y => ⟪k, y⟫) (DFunLike.congr_fun h k)
  rw [@norm_eq_sqrt_re_inner ℂ, h2, ← @norm_eq_sqrt_re_inner ℂ]

theorem norm_Fi (g : L2) : ‖Fi g‖ = ‖g‖ := (Lp.fourierTransformₗᵢ E3 ℂ).symm.norm_map g
theorem norm_Fo (g : L2) : ‖Fo g‖ = ‖g‖ := (Lp.fourierTransformₗᵢ E3 ℂ).norm_map g

theorem norm_Ke (k : L2) (x : E3) : ‖Ke k x‖ = ‖k‖ := by
  rw [Ke, norm_Fi, norm_star_apply (mul_star_chi x)]

theorem Ke_add (k l : L2) (x : E3) : Ke (k + l) x = Ke k x + Ke l x := by
  simp only [Ke, map_add]
theorem Ke_sub (k l : L2) (x : E3) : Ke (k - l) x = Ke k x - Ke l x := by
  simp only [Ke, map_sub]
theorem Ke_smul (c : ℂ) (k : L2) (x : E3) : Ke (c • k) x = c • Ke k x := by
  simp only [Ke, map_smul]

theorem mulOp_comm {m n : E3 → ℂ} (hm : BC m) (hn : BC n) :
    mulOp m * mulOp n = mulOp n * mulOp m := by
  rw [mulOp_mul hm hn, mulOp_mul hn hm]; congr 1; funext x; ring

/-- a multiplier acts on the symbol -/
theorem fm_Ke {m : E3 → ℂ} (hm : BC m) (k : L2) (x : E3) : fm m (Ke k x) = Ke (mulOp m k) x := by
  have h : fm m * (Fi * star (mulOp (chi x))) = Fi * star (mulOp (chi x)) * mulOp m := by
    rw [fm, star_mulOp (BC_chi x)]
    simp only [mul_assoc]
    rw [← mul_assoc Fo Fi, Fo_Fi, one_mul, mulOp_comm hm (BC_chi x).star']
  exact DFunLike.congr_fun h k

theorem chi_sub_right (a x y : E3) : chi a (x - y) = chi a x * conj (chi a y) := by
  simp only [chi, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1; rw [inner_sub_right]; push_cast; ring

theorem chi_symm (a x : E3) : chi a x = chi x a := by rw [chi, chi, real_inner_comm]

/-- a modulation translates the symbol -/
theorem chi_Ke (a : E3) (k : L2) (x : E3) : mulOp (chi a) (Ke k x) = chi a x • Ke (Ta a k) x := by
  have h1 : mulOp (chi a) (Ke k x) = Fi (Ta a (star (mulOp (chi x)) k)) := by
    have := congrArg (fun X : L2 →L[ℂ] L2 => Fi (X (Ke k x))) (Fo_chi a)
    change Fi (Fo (mulOp (chi a) (Ke k x))) = Fi (Ta a (Fo (Ke k x))) at this
    rwa [Fi_Fo_apply, Ke, Fo_Fi_apply] at this
  rw [h1, ← Ke_smul, Ke]
  congr 1
  rw [star_mulOp (BC_chi x)]
  apply Lp.ext
  filter_upwards [coeFn_Ta a (mulOp (fun ξ => conj (chi x ξ)) k),
    ae_sub a (coeFn_mulOp (BC_chi x).star' k),
    coeFn_mulOp (BC_chi x).star' (chi a x • Ta a k), Lp.coeFn_smul (chi a x) (Ta a k),
    coeFn_Ta a k] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, Pi.smul_apply, h5, chi_sub_right, map_mul, Complex.conj_conj, smul_eq_mul,
    chi_symm a x]
  ring

end

end BeatLieb
