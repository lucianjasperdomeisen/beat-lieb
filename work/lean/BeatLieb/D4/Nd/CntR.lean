module

public import BeatLieb.D4.Nd.Cnt
public import BeatLieb.D4.Nd.Bir
public import BeatLieb.D4.Nd.WeakR

/-!
# The bound for sums over the eigenvalues in four dimensions

`Φ(μ) = ∑_k c_k (p_k(θ)g)(a_k μ)`, and every `p_k` has a certificate. Then the sum of `Φ` over the
eigenvalues is at most `(∑_k c_k p_k(2) a_k²) · (1/(32π²)) ∫ tr V²`, in the limit `E → 0`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory SchwartzMap Real Filter Topology Set intervalIntegral
open scoped LineDeriv
open BeatLieb.V2 (psi psi_cont Xs Xs_pos)
open BeatLieb.V2.Nd (HK hv hk_ext add_co smul_co)

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

theorem Rf_nn {α : ℝ} (hα : 0 < α) : 0 ≤ Rf h α :=
  setIntegral_nonneg measurableSet_Ioi fun _ hx => Fh_nn h hα.le hx

/-- the list of eigenvalues exists at every energy -/
theorem exists_Ev0 {E : ℝ} (hE : 0 < E) : ∃ (ι : Type) (μ : ι → ℝ), Ev h E μ := by
  obtain ⟨ι, μ, J, h1, _, _⟩ := exists_Ev h hE (n := 0) 0
    fun c hc => absurd (Subsingleton.elim c 0) hc
  exact ⟨ι, μ, h1⟩

section
variable {c : ℝ} (hc : ∀ α, 0 < α → Tendsto (fun E => Bf h α E) atTop (𝓝 (α ^ 2 * c)))
include hc

theorem Gf_le {α E : ℝ} (hα : 0 < α) (hE : 0 < E) : Gf h α E ≤ α ^ 2 * c := by
  have h1 := (Rf_formula h hc hα).2.2.2 E hE
  have h2 := mul_nonneg hE.le (tA_nn h hα.le hE)
  rw [Bf] at h1
  linarith

/-- `∑ g(αμ_i(E)) → α² c - R(α)` for `E → 0` -/
theorem Gf_lim {α : ℝ} (hα : 0 < α) :
    Tendsto (fun E => Gf h α E) (𝓝[>] 0) (𝓝 (α ^ 2 * c - Rf h α)) := by
  have h1 : Tendsto (fun E => E * tA h α E) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (tU0_lim h).const_mul (α ^ 2)
    rw [mul_zero] at h2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [self_mem_nhdsWithin] with E hE
      exact mul_nonneg (le_of_lt hE) (tA_nn h hα.le hE)
    · filter_upwards [self_mem_nhdsWithin] with E hE
      have h3 := mul_le_mul_of_nonneg_left (tA_le h hα.le hE) (le_of_lt hE)
      linarith
  have h3 := ((Rf_formula h hc hα).2.2.1).sub h1
  rw [sub_zero] at h3
  refine h3.congr fun E => ?_
  simp only [Bf]; ring

variable {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
include ha hT

omit hc in
theorem Gf_meas {E : ℝ} (hE : 0 < E) :
    AEStronglyMeasurable (fun s => Gf h (a * exp s) E) (volume.restrict (uIoc (-T) T)) := by
  obtain ⟨ι, μ, h1⟩ := exists_Ev0 h hE
  have h2 : ContinuousOn (fun s => Gf h (a * exp s) E) (Icc (-T) T) := (h1.psi_sum [] hT ha.le).1
  rw [uIoc_of_le (by linarith)]
  exact (h2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

theorem Rf_meas : AEStronglyMeasurable (fun s => Rf h (a * exp s)) (volume.restrict (uIoc (-T) T)) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
      simp only [mem_Ioi]; positivity⟩
  have h2 : AEStronglyMeasurable (fun s => (a * exp s) ^ 2 * c - Rf h (a * exp s))
      (volume.restrict (uIoc (-T) T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) s => Gf h (a * exp s) (1 / ((n : ℝ) + 1)))
      (fun n => Gf_meas h ha hT (by positivity)) (ae_of_all _ fun s => ?_)
    exact (Gf_lim h hc (mul_pos ha (exp_pos s))).comp h1
  have h3 : AEStronglyMeasurable (fun s : ℝ => (a * exp s) ^ 2 * c) (volume.restrict (uIoc (-T) T)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine (h3.sub h2).congr (ae_of_all _ fun s => ?_)
  simp only [Pi.sub_apply]; ring

/-- the averages converge as `E → 0` -/
theorem int_lim (P : List ℤ) :
    Tendsto (fun E => ∫ s in (-T)..T, psi P T s * Gf h (a * exp s) E) (𝓝[>] 0)
      (𝓝 (∫ s in (-T)..T, psi P T s * ((a * exp s) ^ 2 * c - Rf h (a * exp s)))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => |psi P T s| * ((a * exp s) ^ 2 * c)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E hE
    exact (psi_cont P T).aestronglyMeasurable.mul (Gf_meas h ha hT hE)
  · filter_upwards [self_mem_nhdsWithin] with E hE
    refine ae_of_all _ fun s _ => ?_
    have h3 : 0 < a * exp s := mul_pos ha (exp_pos s)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Gf_nn h h3 hE)]
    exact mul_le_mul_of_nonneg_left (Gf_le h hc h3 hE) (abs_nonneg _)
  · exact (((psi_cont P T).abs).mul (by fun_prop)).intervalIntegrable _ _
  · exact ae_of_all _ fun s _ => (Gf_lim h hc (mul_pos ha (exp_pos s))).const_mul _

/-- the limit is at most `a² c p(2)`, up to the factor `e^{2T}` -/
theorem int_le {P : List ℤ} (C : Crt P) (hP : P.length ≤ 7) (hP0 : 0 < P.length) (h2 : 0 ≤ P2 P)
    (hc0 : 0 ≤ c) (hT0 : 0 < T) :
    ∫ s in (-T)..T, psi P T s * ((a * exp s) ^ 2 * c - Rf h (a * exp s))
      ≤ Xs T * (c * (a ^ 2 * P2 P) * exp T ^ 2) := by
  have i1 : IntervalIntegrable (fun s => psi P T s * ((a * exp s) ^ 2 * c)) volume (-T) T :=
    ((psi_cont P T).mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => psi P T s * Rf h (a * exp s)) volume (-T) T := by
    refine (((psi_cont P T).abs.mul (g := fun s => (a * exp s) ^ 2 * c)
      (by fun_prop)).intervalIntegrable (-T) T).mono_fun
      ((psi_cont P T).aestronglyMeasurable.mul (Rf_meas h hc ha hT)) (ae_of_all _ fun s => ?_)
    have h3 : 0 < a * exp s := mul_pos ha (exp_pos s)
    change ‖psi P T s * Rf h (a * exp s)‖ ≤ ‖|psi P T s| * ((a * exp s) ^ 2 * c)‖
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_abs, abs_of_nonneg (Rf_nn h h3), abs_of_nonneg (by positivity : 0 ≤ (a * exp s) ^ 2 * c)]
    exact mul_le_mul_of_nonneg_left (Rf_formula h hc h3).2.1 (abs_nonneg _)
  have h3 := weak h C hP hP0 (fun a ha => (Rf_formula h hc ha).1)
    (fun a ha => (Rf_formula h hc ha).2.1) hT (log a)
  have h4 : ∀ s, exp (log a + s) = a * exp s := fun s => by rw [exp_add, exp_log ha]
  simp only [h4] at h3
  have h5 : ∫ s in (-T)..T, psi P T s * ((a * exp s) ^ 2 * c - Rf h (a * exp s))
      = a ^ 2 * c * (∫ s in (-T)..T, psi P T s * exp s ^ 2)
        - ∫ s in (-T)..T, psi P T s * Rf h (a * exp s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ?_ i2]
    · exact intervalIntegral.integral_congr fun s _ => by ring
    · exact i1.congr fun s _ => by ring
  have h6 := mul_le_mul_of_nonneg_left (sq_avg hP h2 hT0) (by positivity : 0 ≤ a ^ 2 * c)
  rw [h5]
  calc _ ≤ a ^ 2 * c * (Xs T * (P2 P * exp T ^ 2)) := by linarith
    _ = _ := by ring

end

/-- `emV` as a linear map -/
def emVL : (Fin ν → 𝓢(E4, ℂ)) →ₗ[ℂ] H ν where
  toFun := emV
  map_add' u v := hk_ext fun a => by
    rw [add_co, emV_apply, emV_apply, emV_apply]; exact map_add (toLpCLM ℂ ℂ 2 volume) (u a) (v a)
  map_smul' c u := hk_ext fun a => by
    rw [RingHom.id_apply, smul_co, emV_apply, emV_apply]
    exact map_smul (toLpCLM ℂ ℂ 2 volume) c (u a)

/-- `Φ(μ) = ∑_k c_k (p_k(θ)g)(a_k μ)` -/
def Phi {K : Type} [Fintype K] (c a : K → ℝ) (P : K → List ℤ) (μ : ℝ) : ℝ :=
  ∑ k, c k * Gp (P k) (a k * μ)

/-- **Sums over the eigenvalues.** If `n` is at most the sum of `Φ` over the positive eigenvalues of
`φ(-Δ+E)⁻¹φ` for every small `E > 0`, then `n ≤ (∑_k c_k p_k(2) a_k²) (1/(32π²)) ∫ tr V²`. -/
theorem sum_le {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (h2 : ∀ k, 0 ≤ P2 (P k)) (C : ∀ k, Crt (P k)) {n E₀ : ℝ} (hE₀ : 0 < E₀)
    (hn : ∀ E, 0 < E → E ≤ E₀ → ∃ (ι : Type) (μ : ι → ℝ), Ev h E μ ∧
      ∀ S, HasSum (fun i => Phi c a P (μ i)) S → n ≤ S) :
    n ≤ (∑ k, c k * (a k ^ 2 * P2 (P k))) * (1 / (32 * π ^ 2) * nV φ) := by
  obtain ⟨c₀, hcK, hlimc⟩ := exists_c h (K := 1 / (32 * π ^ 2) * nV φ) fun E hE => tU0_le h hE
  have hc0 : 0 ≤ c₀ := by
    have h3 := ge_of_tendsto (hlimc 1 one_pos) (by
      filter_upwards [Ioi_mem_atTop 0] with E hE using Bf_nn h one_pos hE)
    linarith
  have hB : 0 ≤ ∑ k, c k * (a k ^ 2 * P2 (P k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (mul_nonneg (by positivity) (h2 k))
  set B := ∑ k, c k * (a k ^ 2 * P2 (P k)) with hBd
  choose D hD0 hD1 using fun k => Gp_avg (hP k)
  set R := ∑ k, c k * (D k * ((exp 1 * a k) ^ 2 * c₀)) with hR
  -- a fixed interval, `E → 0`
  have h1 : ∀ T : ℝ, 0 < T → T ≤ 1 → n ≤ B * c₀ * exp T ^ 2 + T * R := by
    intro T hT hT1
    have hX := Xs_pos hT
    have hlim : Tendsto (fun E => ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * Gf h (a k * exp s) E)
        + ∑ k, c k * (Xs T * (T * (D k * ((exp 1 * a k) ^ 2 * c₀))))) (𝓝[>] 0)
        (𝓝 (∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * ((a k * exp s) ^ 2 * c₀ - Rf h (a k * exp s)))
        + ∑ k, c k * (Xs T * (T * (D k * ((exp 1 * a k) ^ 2 * c₀)))))) :=
      (tendsto_finsetSum _ fun k _ =>
        (int_lim h hlimc (ha k) hT.le (P k)).const_mul _).add_const _
    have h3 : Xs T * n ≤ ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s
          * ((a k * exp s) ^ 2 * c₀ - Rf h (a k * exp s)))
        + ∑ k, c k * (Xs T * (T * (D k * ((exp 1 * a k) ^ 2 * c₀)))) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT hE₀] with E hE
      obtain ⟨ι, μ, H, hS⟩ := hn E hE.1 hE.2
      refine (H.cnt_S hc ha hT (fun k x hx => hD1 k T hT hT1 x hx) hS).trans ?_
      refine add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _
      have h4 := Gf_le h hlimc (mul_pos (exp_pos 1) (ha k)) hE.1
      have h5 := hc k
      have h6 := hD0 k
      gcongr
    have h4 : ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * ((a k * exp s) ^ 2 * c₀ - Rf h (a k * exp s)))
        ≤ Xs T * (B * c₀ * exp T ^ 2) := by
      rw [hBd, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h5 := mul_le_mul_of_nonneg_left
        (int_le h hlimc (ha k) hT.le (C k) (hP k) (hP0 k) (h2 k) hc0 hT) (hc k)
      linarith
    have h5 : ∑ k, c k * (Xs T * (T * (D k * ((exp 1 * a k) ^ 2 * c₀)))) = Xs T * (T * R) := by
      rw [hR, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h5] at h3
    refine le_of_mul_le_mul_left ?_ hX
    rw [mul_add]
    linarith
  -- the interval shrinks
  have hlim : Tendsto (fun T : ℝ => B * c₀ * exp T ^ 2 + T * R) (𝓝[>] 0) (𝓝 (B * c₀)) := by
    have h3 : Tendsto (fun T : ℝ => B * c₀ * exp T ^ 2 + T * R) (𝓝 0) (𝓝 (B * c₀ * exp 0 ^ 2 + 0 * R)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [exp_zero, one_pow, mul_one, zero_mul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h3 : n ≤ B * c₀ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with T hT using h1 T hT.1 hT.2
  exact h3.trans (mul_le_mul_of_nonneg_left hcK hB)

include h in
/-- **The count.** `u` parametrises an `n`-dimensional space of Schwartz functions on which
`∫|∇u|² + E₀∫|u|² < ∫⟨Vu,u⟩`. The function `Φ` is at least `1` on `(1,∞)` and nonnegative on `(0,1]`. -/
theorem cnt {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (h2 : ∀ k, 0 ≤ P2 (P k)) (C : ∀ k, Crt (P k))
    (hD : ∀ μ : ℝ, 0 < μ → (if 1 < μ then (1 : ℝ) else 0) ≤ Phi c a P μ)
    {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] (Fin ν → 𝓢(E4, ℂ))) {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hu : ∀ c, c ≠ 0 → ∑ j, ‖emV (dV j (u c))‖ ^ 2 + E₀ * ‖emV (u c)‖ ^ 2
      < ‖mF φ (emV (u c))‖ ^ 2) :
    (n : ℝ) ≤ (∑ k, c k * (a k ^ 2 * P2 (P k))) * (1 / (32 * π ^ 2) * nV φ) := by
  refine sum_le h hc ha hP hP0 h2 C hE₀ fun E hE hE' => ?_
  obtain ⟨ι, μ, J, H, hn, hJ⟩ := exists_Ev h hE ((mF φ).toLinearMap ∘ₗ emVL ∘ₗ u) fun c hc => by
    refine h.birman hE (u c) (lt_of_le_of_lt ?_ (hu c hc))
    have : E * ‖emV (u c)‖ ^ 2 ≤ E₀ * ‖emV (u c)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hE' (sq_nonneg _)
    linarith
  refine ⟨ι, μ, H, fun S hS => ?_⟩
  have h3 : ∀ i, 0 ≤ Phi c a P (μ i) := fun i =>
    le_trans (by split_ifs <;> norm_num) (hD (μ i) (H.pos i))
  calc (n : ℝ) ≤ J.card := by exact_mod_cast hn
    _ = ∑ i ∈ J, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ J, Phi c a P (μ i) := Finset.sum_le_sum fun i hi => by
        have h4 := hD (μ i) (H.pos i)
        rwa [ite_eq_left (hJ i hi)] at h4
    _ ≤ S := sum_le_hasSum J (fun i _ => h3 i) hS

end

end BeatLieb.D4.Nd
