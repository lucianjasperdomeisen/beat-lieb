module

public import BeatLieb.Nd.Fam
public import BeatLieb.D4.Nd.Thm4
public import BeatLieb.Main

/-!
# The bound for real test functions and smooth potentials in four dimensions
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Filter Topology SchwartzMap Real
open scoped ContDiff ENNReal LineDeriv ComplexConjugate
open BeatLieb.V2.Nd (HK norm_sq_co mat_apply tp pdv DD PP ap NegD sum_sq_co Mt BdS)
open BeatLieb (norm_sq_combo)

noncomputable section

variable {ν n : ℕ}

/-- the norm in `L²` -/
theorem norm_sq_L2 (f : L2) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := inner_L2 f f
  have h1 : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : (fun x => conj (f x) * f x) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [Complex.conj_mul']; push_cast; rfl
  rw [h1, h2, integral_complex_ofReal] at h
  exact_mod_cast h

/-- `‖∑ᵢ cᵢ fᵢ‖²` for real functions `fᵢ` and complex `cᵢ` -/
theorem norm_sq_combo_L2 {f : Fin n → E4 → ℝ} (hf : ∀ i, MemLp (f i) 2 (volume : Measure E4))
    (c : Fin n → ℂ) {F : L2} (hF : F =ᵐ[volume] fun x => ∑ i, c i * ((f i x : ℝ) : ℂ)) :
    ‖F‖ ^ 2 = ∑ i, ∑ j, (c i).re * (c j).re * (∫ x, f i x * f j x)
      + ∑ i, ∑ j, (c i).im * (c j).im * ∫ x, f i x * f j x := by
  have h1 : ∀ d : Fin n → ℝ, Integrable (fun x => (∑ i, d i * f i x) ^ 2) (volume : Measure E4) :=
    fun d => by
      have h2 : MemLp (fun x => ∑ i, d i * f i x) 2 (volume : Measure E4) :=
        memLp_finsetSum _ fun i _ => (hf i).const_mul (d i)
      exact h2.integrable_sq
  rw [sum_sq_co hf fun i => (c i).re, sum_sq_co hf fun i => (c i).im,
    ← integral_add (h1 _) (h1 _), norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [hF] with x hx
  have h3 : ∑ i, c i * ((f i x : ℝ) : ℂ)
      = ((∑ i, (c i).re * f i x : ℝ) : ℂ) + ((∑ i, (c i).im * f i x : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    nth_rewrite 1 [← Complex.re_add_im (c i)]
    ring
  rw [hx, h3, norm_sq_combo]

theorem sum_lin3 (D M P : Fin n → Fin n → ℝ) (E : ℝ) (d : Fin n → ℝ) :
    ∑ i, ∑ j, d i * d j * (D i j + E * M i j - P i j)
      = ∑ i, ∑ j, d i * d j * D i j + E * ∑ i, ∑ j, d i * d j * M i j
        - ∑ i, ∑ j, d i * d j * P i j := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Four dimensions, smooth `S`.** -/
theorem bdS4 : BdS 4 (One.beta0 / (32 * π ^ 2)) := by
  intro ν n S hS hs u hu hneg
  -- the complex version of `S`
  let φ : Fin ν → Fin ν → E4 → ℂ := fun a b x => ((S x a b : ℝ) : ℂ)
  have hφ : RT φ := by
    refine ⟨fun a b => ⟨⟨Complex.ofRealCLM.contDiff.comp (hS a b).sm, ?_⟩,
      fun x => Complex.conj_ofReal _⟩, fun a b => ?_⟩
    · exact (hS a b).cs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    · funext x
      have h1 := (hs x).apply a b
      rw [star_trivial] at h1
      simp only [φ, h1]
  -- the complex versions of the functions
  have hcs : ∀ i a, HasCompactSupport fun x => ((u i a x : ℝ) : ℂ) := fun i a =>
    (hu i a).cs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  let w : Fin n → Fin ν → 𝓢(E4, ℂ) := fun i a =>
    (hcs i a).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hu i a).sm)
  have hw : ∀ i a x, w i a x = ((u i a x : ℝ) : ℂ) := fun i a x => rfl
  let U : (Fin n → ℂ) →ₗ[ℂ] (Fin ν → 𝓢(E4, ℂ)) :=
    LinearMap.pi fun a => Fintype.linearCombination ℂ fun i => w i a
  have hU : ∀ c a, U c a = ∑ i, c i • w i a := fun c a => by
    simp only [U, LinearMap.pi_apply, Fintype.linearCombination_apply]
  -- the three norms
  have h1 : ∀ c, ‖emV (U c)‖ ^ 2
      = ∑ i, ∑ j, (c i).re * (c j).re * (∑ a, ∫ x, u i a x * u j a x)
        + ∑ i, ∑ j, (c i).im * (c j).im * (∑ a, ∫ x, u i a x * u j a x) := fun c => by
    have h2 : ∀ a, ‖em (U c a)‖ ^ 2 = _ := fun a =>
      norm_sq_combo_L2 (f := fun i => u i a) (fun i => (hu i a).memLp 2) c (F := em (U c a)) (by
        filter_upwards [coeFn_em (U c a)] with x hx
        rw [hx, hU]
        simp only [sum_apply, smul_apply, smul_eq_mul, hw])
    rw [norm_sq_co]
    simp only [emV_apply, h2, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    congr 1 <;>
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : ∀ c, ∑ j, ‖emV (dV j (U c))‖ ^ 2
      = ∑ i, ∑ j, (c i).re * (c j).re * DD u i j + ∑ i, ∑ j, (c i).im * (c j).im * DD u i j :=
    fun c => by
    have h2 : ∀ s a, ‖em (∂_{ej s} (U c a))‖ ^ 2 = _ := fun s a =>
      norm_sq_combo_L2 (f := fun i => pdv s (u i a)) (fun i => ((hu i a).pdv s).memLp 2) c
        (F := em (∂_{ej s} (U c a))) (by
        filter_upwards [coeFn_em (∂_{ej s} (U c a))] with x hx
        have h5 : ∂_{ej s} (∑ i, c i • w i a) = ∑ i, c i • ∂_{ej s} (w i a) := by
          have h6 := map_sum (LineDeriv.lineDerivOpCLM ℂ 𝓢(E4, ℂ) (ej s)) (fun i => c i • w i a)
            Finset.univ
          simp only [map_smul] at h6
          exact h6
        rw [hx, hU, h5]
        simp only [sum_apply, smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [lineDerivOp_apply_eq_fderiv]
        have h3 : HasFDerivAt (fun y => ((u i a y : ℝ) : ℂ))
            (Complex.ofRealCLM ∘L fderiv ℝ (u i a) x) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x ((hu i a).diff x).hasFDerivAt
        have h4 : (w i a : E4 → ℂ) = fun y => ((u i a y : ℝ) : ℂ) := funext (hw i a)
        rw [h4, h3.fderiv]
        rfl)
    simp only [norm_sq_co, emV_apply, dV, h2, DD, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;>
    · rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  have hap : ∀ i a, MemLp (ap S (u i) a) 2 (volume : Measure E4) := fun i a =>
    (V2.Nd.TF.sum Finset.univ fun b _ => (hS a b).mul (hu i b)).memLp 2
  have h3 : ∀ c, ‖mF φ (emV (U c))‖ ^ 2
      = ∑ i, ∑ j, (c i).re * (c j).re * PP S u i j + ∑ i, ∑ j, (c i).im * (c j).im * PP S u i j :=
    fun c => by
    have h2 : ∀ a, ‖mF φ (emV (U c)) a‖ ^ 2 = _ := fun a =>
      norm_sq_combo_L2 (f := fun i => ap S (u i) a) (fun i => hap i a) c
        (F := mF φ (emV (U c)) a) (by
        have h4 : ∀ᵐ x ∂(volume : Measure E4), ∀ b, mulOp (φ a b) (em (U c b)) x
            = φ a b x * U c b x := by
          rw [ae_all_iff]
          intro b
          filter_upwards [coeFn_mulOp (hφ.rt a b).sc.bc (em (U c b)), coeFn_em (U c b)] with x h5 h6
          rw [h5, h6]
        rw [mF, mat_apply]
        filter_upwards [h4, Lp.coeFn_fun_finsetSum Finset.univ
          fun b => mulOp (φ a b) (em (U c b))] with x hx h5
        simp only [emV_apply]
        rw [h5, Finset.sum_congr rfl fun b _ => hx b]
        simp only [hU, sum_apply, smul_apply, smul_eq_mul, hw, φ, ap]
        push_cast
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring)
    rw [norm_sq_co]
    simp only [h2, PP, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    congr 1 <;>
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  -- a small mass term does not matter
  obtain ⟨E₀, hE₀, hneg'⟩ : ∃ E₀ : ℝ, 0 < E₀ ∧
      NegD fun i j => DD u i j + E₀ * (∑ a, ∫ x, u i a x * u j a x) - PP S u i j := by
    have h4 : ∀ᶠ E : ℝ in 𝓝[>] 0,
        NegD fun i j => DD u i j + E * (∑ a, ∫ x, u i a x * u j a x) - PP S u i j := by
      refine hneg.ev fun i j => ?_
      have h5 : Continuous fun E : ℝ =>
        DD u i j + E * (∑ a, ∫ x, u i a x * u j a x) - PP S u i j := by fun_prop
      have h6 := h5.tendsto 0
      simp only [zero_mul, add_zero] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    obtain ⟨E, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨E, h6, h5⟩
  have h5 := bd4 hφ U hE₀ fun c hc => by
    rw [h1, h2, h3]
    have h6 : ∀ d : Fin n → ℝ, ∑ i, ∑ j, d i * d j *
        (DD u i j + E₀ * (∑ a, ∫ x, u i a x * u j a x) - PP S u i j)
        = ∑ i, ∑ j, d i * d j * DD u i j
          + E₀ * ∑ i, ∑ j, d i * d j * (∑ a, ∫ x, u i a x * u j a x)
          - ∑ i, ∑ j, d i * d j * PP S u i j := fun d => sum_lin3 _ _ _ _ _
    have h7 : ∀ d : Fin n → ℝ, ∑ i, ∑ j, d i * d j *
        (DD u i j + E₀ * (∑ a, ∫ x, u i a x * u j a x) - PP S u i j) ≤ 0 := fun d => by
      by_cases hd : d = 0
      · simp [hd]
      · exact (hneg' d hd).le
    have h8 : (fun i => (c i).re) ≠ 0 ∨ (fun i => (c i).im) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hc (funext fun i => Complex.ext (congrFun hcon.1 i) (congrFun hcon.2 i))
    have h9 := h6 fun i => (c i).re
    have h10 := h6 fun i => (c i).im
    have h11 := h7 fun i => (c i).re
    have h12 := h7 fun i => (c i).im
    rcases h8 with h8 | h8
    · have := hneg' _ h8
      beta_reduce at this h9 h10 h11 h12
      linarith
    · have := hneg' _ h8
      beta_reduce at this h9 h10 h11 h12
      linarith
  refine h5.trans (le_of_eq ?_)
  congr 1
  have h6 : ∀ x, tp (4 : ℕ) (S x) = ∑ a, ∑ b, ‖VV φ a b x‖ ^ 2 := fun x => by
    have h7 := tp_four (hs x)
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, h7]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h8 : VV φ a b x = ((∑ c, S x a c * S x c b : ℝ) : ℂ) := by
      simp only [VV, φ]; push_cast; rfl
    rw [h8, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h7 : ∀ a b, Integrable (fun x => ‖VV φ a b x‖ ^ 2) (volume : Measure E4) := fun a b =>
    ((sch ((rtV hφ).rt a b)).memLp (p := 2) two_ne_zero (volume : Measure E4)).integrable_norm_pow
      two_ne_zero
  simp only [h6]
  rw [nV, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h7 a b]
  exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => h7 a b).symm

end

end BeatLieb.D4.Nd
