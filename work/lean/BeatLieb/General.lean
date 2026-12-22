module

public import BeatLieb.CountLimit
public import BeatLieb.Stab
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# From `φ ∈ C_c^∞` to `ψ = √V₊ ∈ L³`
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory SchwartzMap Real Filter Topology Set
open scoped ComplexConjugate ENNReal LineDeriv ContDiff

noncomputable section

instance holder362 : ENNReal.HolderTriple 3 6 2 where
  inv_add_inv_eq_inv := by
    have h : ∀ n : ℕ, 0 < n → (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := fun n hn => by
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
    have h3 := h 3 (by norm_num)
    have h6 := h 6 (by norm_num)
    have h2 := h 2 (by norm_num)
    simp only [Nat.cast_ofNat] at h3 h6 h2
    rw [h3, h6, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

variable {ψ : E3 → ℝ} (hψ : MemLp ψ 3 (volume : Measure E3))

include hψ in
theorem memLp_weight (f : 𝓢(E3, ℂ)) :
    MemLp (fun x => (ψ x : ℂ) * f x) 2 (volume : Measure E3) := by
  have h1 : MemLp (fun x => (ψ x : ℂ)) 3 (volume : Measure E3) := hψ.ofReal
  exact h1.mul (q := 6) (f.memLp (p := 6) (by norm_num) volume)

/-- multiplication by `ψ ∈ L³`, from Schwartz functions to `L²` -/
def Wlin : 𝓢(E3, ℂ) →ₗ[ℂ] L2 where
  toFun f := (memLp_weight hψ f).toLp
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    change (ψ x : ℂ) * (f x + g x) = ψ x * f x + ψ x * g x
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    change (ψ x : ℂ) * (c * f x) = c * (ψ x * f x)
    ring

theorem coeFn_Wlin (f : 𝓢(E3, ℂ)) : Wlin hψ f =ᵐ[volume] fun x => (ψ x : ℂ) * f x :=
  (memLp_weight hψ f).coeFn_toLp

/-- Hölder: the error of replacing `ψ` by a test function `φ` -/
theorem norm_Wlin_sub {φ : E3 → ℂ} (h : RT φ) (f : 𝓢(E3, ℂ)) :
    ‖mulOp φ (em f) - Wlin hψ f‖
      ≤ (eLpNorm (fun x => φ x - ψ x) 3 volume).toReal * (eLpNorm f 6 volume).toReal := by
  have hψ' : MemLp (fun x => (ψ x : ℂ)) 3 (volume : Measure E3) := hψ.ofReal
  have hd : MemLp (fun x => φ x - ψ x) 3 (volume : Measure E3) := (h.sc.memLp 3).sub hψ'
  have hf6 : MemLp f 6 (volume : Measure E3) := f.memLp (p := 6) (by norm_num) volume
  have h1 : eLpNorm (mulOp φ (em f) - Wlin hψ f : L2) 2 volume
      ≤ eLpNorm (fun x => φ x - ψ x) 3 volume * eLpNorm f 6 volume := by
    have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2)
      hd.aestronglyMeasurable hf6.aestronglyMeasurable
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) h2
    filter_upwards [Lp.coeFn_sub (mulOp φ (em f)) (Wlin hψ f), coeFn_mulOp h.sc.bc (em f),
      coeFn_em f, coeFn_Wlin hψ f] with x e1 e2 e3 e4
    rw [e1, Pi.sub_apply, e2, e3, e4]
    change _ = (φ x - ψ x) * f x
    ring
  rw [Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hd.eLpNorm_ne_top hf6.eLpNorm_ne_top) h1

theorem cube_norm {F : Type*} [NormedAddCommGroup F] {f : E3 → F}
    (hf : MemLp f 3 (volume : Measure E3)) :
    (eLpNorm f 3 volume).toReal ^ 3 = ∫ x, ‖f x‖ ^ 3 := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 3 := integral_nonneg fun x => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h3 : (3 : ℝ≥0∞).toReal = ((3 : ℕ) : ℝ) := by norm_num
  simp only [h3, rpow_natCast]
  rw [ENNReal.toReal_ofReal (rpow_nonneg h0 _), ← rpow_natCast, ← rpow_mul h0]
  norm_num

/-- **The bound for `V = ψ²`, `ψ ∈ L³`**, on spaces of Schwartz functions with
`∫|∇u|² < ∫V|u|²`. -/
theorem count_L3 {K : Type} [Fintype K] (C : Cert K) {n : ℕ}
    (U : (Fin n → ℂ) →ₗ[ℂ] 𝓢(E3, ℂ))
    (hU : ∀ c, c ≠ 0 → ∑ j, ‖em (∂_{ej j} (U c))‖ ^ 2 < ‖Wlin hψ (U c)‖ ^ 2) :
    (n : ℝ) ≤ C.B / (4 * π * √C.M) * ∫ x, ‖ψ x‖ ^ 3 := by
  obtain ⟨ε, hε, E, hE, hst⟩ := stab (Wlin hψ ∘ₗ U) (emL ∘ₗ U)
    (fun j => emL ∘ₗ (LineDeriv.lineDerivOpCLM ℂ 𝓢(E3, ℂ) (ej j)).toLinearMap ∘ₗ U) hU
  -- `‖U c‖₆ ≤ κ‖c‖`
  let T : (Fin n → ℂ) →L[ℂ] Lp ℂ 6 (volume : Measure E3) := LinearMap.toContinuousLinearMap
    ((toLpCLM ℂ (E := E3) ℂ 6 volume).toLinearMap ∘ₗ U)
  have hT : ∀ c, (eLpNorm (U c) 6 volume).toReal ≤ ‖T‖ * ‖c‖ := fun c => by
    have h1 := T.le_opNorm c
    have h2 : ‖T c‖ = (eLpNorm (U c) 6 volume).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae ((U c).coeFn_toLp (p := 6) (by norm_num) volume)
    rwa [h2] at h1
  set a := (eLpNorm ψ 3 volume).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C.B / (4 * π * √C.M) := div_nonneg C.hB.le (by positivity)
  -- the bound for a test function close to `ψ`
  have key : ∀ η : ℝ, 0 < η → η * ‖T‖ ≤ ε → (n : ℝ) ≤ C.B / (4 * π * √C.M) * (a + η) ^ 3 := by
    intro η hη hηT
    obtain ⟨g, hg1, hg2, hg3⟩ := hψ.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hη
    let φ : E3 → ℂ := fun x => (g x : ℂ)
    have hφ : RT φ := by
      refine ⟨⟨Complex.ofRealCLM.contDiff.comp hg2, ?_⟩, fun x => Complex.conj_ofReal _⟩
      exact hg1.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have hgm : MemLp g 3 (volume : Measure E3) := hg2.continuous.memLp_of_hasCompactSupport hg1
    have hdiff : (eLpNorm (fun x => φ x - ψ x) 3 volume).toReal ≤ η := by
      have h1 : eLpNorm (fun x => φ x - ψ x) 3 (volume : Measure E3) = eLpNorm (ψ - g) 3 volume := by
        refine eLpNorm_congr_norm_ae ((hφ.sc.memLp 3).sub hψ.ofReal).aestronglyMeasurable
          (hψ.sub hgm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        simp only [φ, Pi.sub_apply]
        rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      rw [h1]
      exact ENNReal.toReal_le_of_le_ofReal hη.le hg3
    have h2 := hst ((mulOp φ).toLinearMap ∘ₗ emL ∘ₗ U) (fun c => by
      refine (norm_Wlin_sub hψ hφ (U c)).trans ?_
      calc _ ≤ η * (‖T‖ * ‖c‖) := mul_le_mul hdiff (hT c) ENNReal.toReal_nonneg hη.le
        _ = η * ‖T‖ * ‖c‖ := by ring
        _ ≤ ε * ‖c‖ := by gcongr)
    have h3 := hφ.count_schwartz C U hE h2
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have h4 : intV32 φ = (eLpNorm g 3 volume).toReal ^ 3 := by
      rw [cube_norm hgm, intV32]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [φ, Complex.norm_real]
    rw [h4]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 3
    have h5 : eLpNorm g 3 (volume : Measure E3) ≤ eLpNorm ψ 3 volume + eLpNorm (ψ - g) 3 volume := by
      have h6 : g = ψ - (ψ - g) := by abel
      nth_rewrite 1 [h6]
      exact eLpNorm_sub_le (by norm_num)
    have h7 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hψ.eLpNorm_ne_top, (hψ.sub hgm).eLpNorm_ne_top⟩) h5
    rw [ENNReal.toReal_add hψ.eLpNorm_ne_top (hψ.sub hgm).eLpNorm_ne_top] at h7
    exact h7.trans (add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal hη.le hg3))
  rw [← cube_norm hψ, ← ha]
  have hlim : Tendsto (fun η : ℝ => C.B / (4 * π * √C.M) * (a + η) ^ 3) (𝓝[>] 0)
      (𝓝 (C.B / (4 * π * √C.M) * (a + 0) ^ 3)) := by
    have : Continuous fun η : ℝ => C.B / (4 * π * √C.M) * (a + η) ^ 3 := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  have h8 : 0 < ε / (‖T‖ + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT h8] with η hη
  refine key η hη.1 ?_
  calc η * ‖T‖ ≤ ε / (‖T‖ + 1) * (‖T‖ + 1) := by
        refine mul_le_mul hη.2 (by linarith) (norm_nonneg _) h8.le
    _ = ε := by field_simp

end

end BeatLieb
