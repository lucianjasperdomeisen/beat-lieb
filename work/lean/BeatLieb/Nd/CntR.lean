module

public import BeatLieb.V2.CntR
public import BeatLieb.Nd.WeakR
public import BeatLieb.Nd.Bir

/-!
# The bound `n ≤ B S₀(M)` for matrix-valued potentials
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory SchwartzMap Real Filter Topology Set intervalIntegral
open scoped LineDeriv

noncomputable section

variable {ν : ℕ}

variable {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

theorem Rf_shift {a : ℝ} (ha : 0 < a) (s : ℝ) : Rf h (exp (log a + s)) = Rf h (a * exp s) := by
  rw [exp_add, exp_log ha]

/-- the averages of `R_E` converge as `E → 0` -/
theorem int_lim (P : List ℤ) {T : ℝ} (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun E => ∫ s in (-T)..T, psi P T s * RE (fun x => h.en.S x E) (a * exp s)) (𝓝[>] 0)
      (𝓝 (∫ s in (-T)..T, psi P T s * Rf h (a * exp s))) := by
  have hI : ∀ s ∈ uIoc (-T) T, s ∈ Icc (-T) T := fun s hs => by
    rw [uIoc_of_le (by linarith)] at hs; exact ⟨hs.1.le, hs.2⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => |psi P T s| * (5 / 2 * (a * exp T * h.en.S0 (a * exp T)))) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E hE
    obtain ⟨ι, μ, J, h1, _, _⟩ := exists_Ev h.op hE (n := 0) 0
      fun c hc => absurd (Subsingleton.elim c 0) hc
    have h2 : ContinuousOn (fun s => RE (fun x => h.en.S x E) (a * exp s)) (Icc (-T) T) :=
      (h1.psi_sum P hT ha.le).1
    rw [uIoc_of_le (by linarith)]
    exact ((psi_cont P T).continuousOn.mul (h2.mono Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with E hE
    refine ae_of_all _ fun s hs => ?_
    have h3 : 0 < a * exp s := mul_pos ha (exp_pos s)
    have h4 : a * exp s ≤ a * exp T :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hI s hs).2) ha.le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((RE_bdd h.en h3 hE).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul h4 (h.en.S0_mono h3 h4) (h.en.S0_nonneg h3)
      (h3.le.trans h4)) (by norm_num)
  · exact (((psi_cont P T).abs).mul continuous_const).intervalIntegrable _ _
  · exact ae_of_all _ fun s _ => (RE_lim h.en (mul_pos ha (exp_pos s))).const_mul _


/-- `emV` as a linear map -/
def emVL : (Fin ν → 𝓢(E3, ℂ)) →ₗ[ℂ] H ν where
  toFun := emV
  map_add' u v := hk_ext fun a => by
    rw [add_co, emV_apply, emV_apply, emV_apply]; exact map_add emL (u a) (v a)
  map_smul' c u := hk_ext fun a => by
    rw [RingHom.id_apply, smul_co, emV_apply, emV_apply]; exact map_smul emL c (u a)

/-- **The count.** `u` parametrises an `n`-dimensional space of Schwartz functions on which
`∫|∇u|² + E₀∫|u|² < ∫V|u|²`. The combination of finitely many inequalities `p_k(θ)R ≥ 0` is governed
by the inequality `hD` of one variable. -/
theorem cnt {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (C : ∀ k, Crt (P k)) {B M : ℝ} (hM : 0 < M)
    (hD : ∀ μ : ℝ, 0 < μ → (if 1 < μ then (1 : ℝ) else 0)
      ≤ B * sm M μ - ∑ k, c k * Gp (P k) (a k * μ))
    {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin ν → 𝓢(E3, ℂ))) {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hu : ∀ c, c ≠ 0 → ∑ j, ‖emV (dV j (u c))‖ ^ 2 + E₀ * ‖emV (u c)‖ ^ 2
      < ‖mF φ (emV (u c))‖ ^ 2) :
    (n : ℝ) ≤ B * h.en.S0 M := by
  choose D hD0 hD1 using fun k => Gp_avg (hP k)
  -- a fixed interval, `E → 0`
  have h1 : ∀ T : ℝ, 0 < T → T ≤ 1 → (n : ℝ) ≤ B * h.en.S0 M
      + T * ∑ k, c k * (D k * (exp 1 * a k * h.en.S0 (exp 1 * a k))) := by
    intro T hT hT1
    have hX := Xs_pos hT
    have hae : ∀ k, 0 < exp 1 * a k := fun k => mul_pos (exp_pos 1) (ha k)
    have hlim : Tendsto (fun E => Xs T * (B * h.en.S M E)
        - ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * RE (fun x => h.en.S x E) (a k * exp s))
        + ∑ k, c k * (Xs T * (T * (D k * (exp 1 * a k * h.en.S (exp 1 * a k) E))))) (𝓝[>] 0)
        (𝓝 (Xs T * (B * h.en.S0 M)
        - ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * Rf h (a k * exp s))
        + ∑ k, c k * (Xs T * (T * (D k * (exp 1 * a k * h.en.S0 (exp 1 * a k))))))) := by
      refine ((((h.en.tendsto_S hM).const_mul B).const_mul _).sub
        (tendsto_finsetSum _ fun k _ => (int_lim h (P k) hT.le (ha k)).const_mul _)).add
        (tendsto_finsetSum _ fun k _ => ?_)
      exact ((((h.en.tendsto_S (hae k)).const_mul _).const_mul _).const_mul _).const_mul _
        |>.const_mul _
    have h2 : Xs T * n ≤ Xs T * (B * h.en.S0 M)
        - ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * Rf h (a k * exp s))
        + ∑ k, c k * (Xs T * (T * (D k * (exp 1 * a k * h.en.S0 (exp 1 * a k))))) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT hE₀] with E hE
      obtain ⟨ι, μ, J, h3, hn, hJ⟩ := exists_Ev h.op hE.1 ((mF φ).toLinearMap ∘ₗ emVL ∘ₗ u)
        fun c hc => by
          refine h.birman hE.1 (u c) (lt_of_le_of_lt ?_ (hu c hc))
          have : E * ‖emV (u c)‖ ^ 2 ≤ E₀ * ‖emV (u c)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hE.2 (sq_nonneg _)
          linarith
      exact h3.cnt_S hn hJ hc ha hM hD hT fun k x hx => hD1 k T hT hT1 x hx
    have h4 : 0 ≤ ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * Rf h (a k * exp s)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (by
        have := weak h (C k) (hP k) (hP0 k) hT.le (log (a k))
        simpa only [Rf_shift h (ha k)] using this)
    have h5 : ∑ k, c k * (Xs T * (T * (D k * (exp 1 * a k * h.en.S0 (exp 1 * a k)))))
        = Xs T * (T * ∑ k, c k * (D k * (exp 1 * a k * h.en.S0 (exp 1 * a k)))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h5] at h2
    refine le_of_mul_le_mul_left ?_ hX
    rw [mul_add]
    linarith
  -- the interval shrinks
  set R := ∑ k, c k * (D k * (exp 1 * a k * h.en.S0 (exp 1 * a k)))
  have hlim : Tendsto (fun T : ℝ => B * h.en.S0 M + T * R) (𝓝[>] 0) (𝓝 (B * h.en.S0 M + 0 * R)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const R).const_add _
  rw [zero_mul, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with T hT using h1 T hT.1 hT.2


include h in
/-- the constant: `S₀(M)/√M ≤ ∫|φ|³/(4π)` -/
theorem cnt_le {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (C : ∀ k, Crt (P k)) {A M : ℝ} (hA : 0 ≤ A) (hM : 0 < M)
    (hD : ∀ μ : ℝ, 0 < μ → (if 1 < μ then (1 : ℝ) else 0)
      ≤ A / √M * sm M μ - ∑ k, c k * Gp (P k) (a k * μ))
    {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin ν → 𝓢(E3, ℂ))) {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hu : ∀ c, c ≠ 0 → ∑ j, ‖emV (dV j (u c))‖ ^ 2 + E₀ * ‖emV (u c)‖ ^ 2
      < ‖mF φ (emV (u c))‖ ^ 2) :
    (n : ℝ) ≤ A / (4 * π) * intV32 φ := by
  refine (cnt h hc ha hP hP0 C hM hD u hE₀ hu).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (h.S0_upper hM) hA
  calc A / √M * h.en.S0 M = A * (h.en.S0 M / √M) := by ring
    _ ≤ A * (intV32 φ / (4 * π)) := h1
    _ = _ := by ring

end

end BeatLieb.V2.Nd
