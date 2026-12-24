module

public import BeatLieb.D4.Concrete
public import BeatLieb.D4.Kernel
public import BeatLieb.D4.Weight

/-!
# Multiplication by a real test function `f`, in momentum space

* `ex h p` is the function `f(x) e^{2πi⟨p,x⟩}`, and `ft h` is the Fourier transform of `f`.
* `Fo (f y)(p) = ⟪f e_p, y⟫` for every `y ∈ L²`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {f : E4 → ℂ} (h : RT f)
include h

/-- `f` as a Schwartz function -/
def sch : 𝓢(E4, ℂ) := h.sc.supp.toSchwartzMap h.sc.smooth

theorem sch_apply (x : E4) : sch h x = f x := rfl

/-- `f̂` -/
def ft (p : E4) : ℂ := 𝓕 (sch h) p

theorem ft_eq (p : E4) : ft h p = ∫ x, conj (chi p x) * f x := by
  rw [ft, fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [chi, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, sch_apply,
    smul_eq_mul]
  rw [real_inner_comm]
  congr 2
  push_cast; ring

theorem conj_ft (p : E4) : conj (ft h p) = ft h (-p) := by
  rw [ft_eq, ft_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : conj (chi (-p) x) = chi p x := by
    simp only [chi, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_left]
    congr 1
    push_cast; ring
  simp only [map_mul, Complex.conj_conj, h.real, h1]

theorem conj_ft_sub (p q : E4) : conj (ft h (q - p)) = ft h (p - q) := by rw [conj_ft, neg_sub]

theorem continuous_ft : Continuous (ft h) := (𝓕 (sch h)).continuous

theorem ft_decay (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ N * ‖ft h p‖ ≤ C := by
  refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 (sch h)),
    by positivity, fun p => ?_⟩
  have := one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) le_rfl le_rfl (𝓕 (sch h)) p
  rwa [norm_iteratedFDeriv_zero] at this

/-- `f(x) e^{2πi⟨p,x⟩}` -/
def ex (p : E4) : L2 := mulOp (chi p) (em (sch h))

theorem coeFn_ex (p : E4) : ex h p =ᵐ[volume] fun x => chi p x * f x := by
  filter_upwards [coeFn_mulOp (BC_chi p) (em (sch h)), coeFn_em (sch h)] with x h1 h2
  rw [ex, h1, h2, sch_apply]

theorem norm_ex_le (p : E4) : ‖ex h p‖ ≤ ‖em (sch h)‖ := by
  refine ((mulOp (chi p)).le_opNorm _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_mulOp_le (BC_chi p) fun x => (norm_chi p x).le)

/-- the Fourier transform of `f e_q` is `f̂(· - q)` -/
theorem Fo_ex (q : E4) : Fo (ex h q) =ᵐ[volume] fun r => ft h (r - q) := by
  have h1 : Fo (ex h q) = em (compSubConstCLM ℂ q (𝓕 (sch h))) := by
    have := DFunLike.congr_fun (Fo_chi q) (em (sch h))
    change Fo (mulOp (chi q) (em (sch h))) = Ta q (Fo (em (sch h))) at this
    rw [ex, this, Fo_em, Ta_em]
  rw [h1]
  filter_upwards [coeFn_em (compSubConstCLM ℂ q (𝓕 (sch h)))] with r hr
  rw [hr, compSubConstCLM_apply]; rfl

/-- **`Fo (f y)(p) = ⟪f e_p, y⟫`** -/
theorem Fo_mulOp_rep (y : L2) : Fo (mulOp f y) =ᵐ[volume] fun p => ⟪ex h p, y⟫ := by
  have hcl : IsClosed {v : L2 | Fo (mulOp f v) =ᵐ[volume] fun p => ⟪ex h p, v⟫} := by
    refine IsSeqClosed.isClosed fun vs v hvs hv => ?_
    have h1 : Tendsto (fun n => Fo (mulOp f (vs n))) atTop (𝓝 (Fo (mulOp f v))) :=
      ((Fo.continuous.comp (mulOp f).continuous).tendsto v).comp hv
    obtain ⟨ns, hns, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    have h3 : ∀ᵐ x ∂(volume : Measure E4), ∀ n,
        Fo (mulOp f (vs n)) x = ⟪ex h x, vs n⟫ := ae_all_iff.mpr hvs
    filter_upwards [h2, h3] with x h4 h5
    refine tendsto_nhds_unique h4 ?_
    simp only [h5]
    exact (tendsto_const_nhds.inner hv).comp hns.tendsto_atTop
  have hd : DenseRange (toLpCLM ℂ (E := E4) ℂ 2 volume) := denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on y hcl fun ψ => ?_
  change Fo (mulOp f (em ψ)) =ᵐ[volume] fun p => ⟪ex h p, em ψ⟫
  rw [mulOp_em h.sc.bc h.sc.tg, Fo_em]
  filter_upwards [coeFn_em (𝓕 (smulLeftCLM ℂ f ψ))] with p hp
  rw [hp, fourier_coe, Real.fourier_eq', inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ex h p, coeFn_em ψ] with x h1 h2
  rw [h1, h2, map_mul, h.real, smulLeftCLM_apply_apply h.sc.tg, smul_eq_mul, smul_eq_mul, chi,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, real_inner_comm, ← mul_assoc]
  congr 3
  push_cast; ring

/-- `p ↦ f e_p` is Lipschitz -/
theorem continuous_ex : Continuous (ex h) := by
  have hg : MemLp (fun x : E4 => (‖x‖ : ℂ) * f x) 2 (volume : Measure E4) :=
    ((Complex.continuous_ofReal.comp continuous_norm).mul
      h.sc.smooth.continuous).memLp_of_hasCompactSupport h.sc.supp.mul_left
  have h1 : ∀ p q, ‖ex h p - ex h q‖ ≤ 2 * π * ‖p - q‖ * ‖hg.toLp‖ := fun p q => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (ex h p) (ex h q), coeFn_ex h p, coeFn_ex h q, hg.coeFn_toLp]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, ← sub_mul, norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h5 : chi p x - chi q x = chi q x * (Complex.exp (I * (2 * π * inner ℝ (p - q) x : ℝ)) - 1) := by
      rw [mul_sub, mul_one, chi, chi, ← Complex.exp_add]
      congr 2
      rw [inner_sub_left]; push_cast; ring
    rw [h5, norm_mul, norm_chi, one_mul]
    refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    have h6 : (0 : ℝ) < 2 * π := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h6, Complex.norm_real, norm_norm,
      mul_assoc (2 * π) ‖p - q‖]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (p - q) x) h6.le
  refine continuous_iff_continuousAt.mpr fun q => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun p => norm_nonneg _) (fun p => h1 p q) ?_
  have h2 : Tendsto (fun p : E4 => 2 * π * ‖p - q‖ * ‖hg.toLp‖) (𝓝 q)
      (𝓝 (2 * π * ‖q - q‖ * ‖hg.toLp‖)) :=
    Continuous.tendsto (by fun_prop) q
  simpa using h2

/-- `⟪f e_p, f e_q⟫ = (f²)^(p-q)` -/
theorem inner_ex {g : E4 → ℂ} (hg : RT g) (hfg : ∀ x, g x = f x * f x) (p q : E4) :
    ⟪ex h p, ex h q⟫ = ft hg (p - q) := by
  rw [inner_L2, ft_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ex h p, coeFn_ex h q] with x h1 h2
  rw [h1, h2, hfg, map_mul, h.real]
  have : conj (chi (p - q) x) = conj (chi p x) * chi q x := by
    simp only [chi, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    rw [inner_sub_left]; push_cast; ring
  rw [this]; ring

/-- Plancherel with the free resolvent -/
theorem inner_ex_G0 {e : ℝ} (he : 0 < e) (p : E4) (y : L2) :
    ⟪ex h p, G0op e y⟫ = ∫ r, ft h (p - r) * (gs e r * Fo y r) := by
  have h1 : Fo (G0op e y) = mulOp (gs e) (Fo y) := Fo_Fi_apply _
  rw [← inner_Fo, h1, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [Fo_ex h p, coeFn_mulOp (BC_gs he) (Fo y)] with r h2 h3
  rw [h2, h3, conj_ft_sub]

end

end BeatLieb.D4
