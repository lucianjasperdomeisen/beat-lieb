module

public import BeatLieb.D4.Nd.Eig
public import BeatLieb.D4.Nd.VCon
public import BeatLieb.D4.OneG

/-!
# Counting eigenvalues in four dimensions

The inequality of one variable is averaged against the test functions and summed over the eigenvalues of
the Birman–Schwinger operator at energy `E`. Then `E → 0` and the length of the interval tends to zero.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology Set intervalIntegral
open BeatLieb.V2 (psi psi_cont Xs Xs_pos)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- `μ` lists the positive eigenvalues of the Birman–Schwinger operator at energy `E` -/
structure Ev (E : ℝ) {ι : Type} (μ : ι → ℝ) : Prop where
  ct : Countable ι
  pos : ∀ i, 0 < μ i
  cub : Summable fun i => μ i ^ 3
  sum : ∀ a, 0 ≤ a → HasSum (fun i => (μ i / (1 + a * μ i)) ^ 3) (tW h a E)

/-- If `⟪w, Q_E w⟫ > ‖w‖²` on an `n`-dimensional space, then `Q_E` has at least `n` eigenvalues `> 1`. -/
theorem exists_Ev {E : ℝ} (hE : 0 < E) {n : ℕ} (w : (Fin n → ℂ) →ₗ[ℂ] H ν)
    (hw : ∀ c, c ≠ 0 → ‖w c‖ ^ 2 < (⟪w c, h.op.Q E (w c)⟫).re) :
    ∃ (ι : Type) (μ : ι → ℝ) (J : Finset ι), Ev h E μ ∧ n ≤ J.card ∧ ∀ i ∈ J, 1 < μ i := by
  obtain ⟨ι, b, μ, hμ, hb, hS⟩ := exists_eig h hE
  have h2 : Summable fun i => μ i ^ 3 := by simpa using (hS 0 le_rfl).summable
  have hfin : {i | 1 < μ i}.Finite := by
    have h3 : ∀ᶠ i in cofinite, μ i ^ 3 < 1 :=
      (h2.tendsto_cofinite_zero).eventually (gt_mem_nhds one_pos)
    refine (Filter.eventually_cofinite.mp h3).subset fun i hi => ?_
    simp only [mem_ofPred_eq, not_lt] at hi ⊢
    exact one_le_pow₀ hi.le
  set J := hfin.toFinset with hJ
  have hJ1 : ∀ i ∈ J, 1 < μ i := fun i hi => by
    rw [hJ, Set.Finite.mem_toFinset] at hi; exact hi
  let T : (Fin n → ℂ) →ₗ[ℂ] (J → ℂ) :=
    LinearMap.pi fun i => (innerSL ℂ (b i.1)).toLinearMap ∘ₗ w
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    have h1 := hw c hne
    have h3 : ∀ i, 1 < μ i → ⟪b i, w c⟫ = 0 := fun i hi => by
      have hi' : i ∈ J := by rw [hJ, Set.Finite.mem_toFinset]; exact hi
      exact congrFun hc ⟨i, hi'⟩
    have h4 : ∀ i, ⟪w c, b i⟫ * ⟪b i, h.op.Q E (w c)⟫ = ((μ i * ‖⟪b i, w c⟫‖ ^ 2 : ℝ) : ℂ) := fun i => by
      have e1 : ⟪b i, h.op.Q E (w c)⟫ = (μ i : ℂ) * ⟪b i, w c⟫ := by
        have h5 := inner_star_left (h.op.Q E) (b i) (w c)
        rw [h.op.star_Q hE, hb i, inner_smul_left, Complex.conj_ofReal] at h5
        exact h5.symm
      have e2 : ⟪w c, b i⟫ * ⟪b i, w c⟫ = ((‖⟪b i, w c⟫‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm (w c) (b i), Complex.conj_mul']; push_cast; rfl
      rw [e1]
      calc ⟪w c, b i⟫ * ((μ i : ℂ) * ⟪b i, w c⟫) = (μ i : ℂ) * (⟪w c, b i⟫ * ⟪b i, w c⟫) := by ring
        _ = _ := by rw [e2]; push_cast; ring
    have h5 : HasSum (fun i => μ i * ‖⟪b i, w c⟫‖ ^ 2) (⟪w c, h.op.Q E (w c)⟫).re := by
      have h6 := Complex.hasSum_re (b.hasSum_inner_mul_inner (w c) (h.op.Q E (w c)))
      simp only [h4, Complex.ofReal_re] at h6
      exact h6
    have h6 : HasSum (fun i => ‖⟪b i, w c⟫‖ ^ 2) (‖w c‖ ^ 2) := by
      have h7 := Complex.hasSum_re (b.hasSum_inner_mul_inner (w c) (w c))
      have e2 : ∀ i, ⟪w c, b i⟫ * ⟪b i, w c⟫ = ((‖⟪b i, w c⟫‖ ^ 2 : ℝ) : ℂ) := fun i => by
        rw [← inner_conj_symm (w c) (b i), Complex.conj_mul']; push_cast; rfl
      simp only [e2, Complex.ofReal_re] at h7
      rwa [re_self] at h7
    refine absurd (hasSum_le (fun i => ?_) h5 h6) (not_le.mpr h1)
    rcases le_or_gt (μ i) 1 with h7 | h7
    · exact mul_le_of_le_one_left (by positivity) h7
    · rw [h3 i h7]; simp
  have h1 := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  -- restriction to the positive eigenvalues
  let s : Set ι := {i | 0 < μ i}
  have hs : ∀ i, i ∉ s → μ i = 0 := fun i hi => le_antisymm (not_lt.mp hi) (hμ i)
  classical
  refine ⟨s, fun i => μ i, J.subtype (· ∈ s), ⟨?_, fun i => i.2, h2.comp_injective
    Subtype.val_injective, fun a ha => ?_⟩, ?_, fun i hi => hJ1 _ (Finset.mem_subtype.mp hi)⟩
  · have h4 : s ⊆ Function.support fun i => μ i ^ 3 := fun i hi => (pow_pos hi 3).ne'
    exact (h2.countable_support.mono h4).to_subtype
  · exact (hasSum_subtype_iff_of_support_subset (f := fun i => (μ i / (1 + a * μ i)) ^ 3) fun i hi => by
      by_contra h5
      exact hi (by simp [hs i h5])).mpr (hS a ha)
  · rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi =>
      show i ∈ s from zero_lt_one.trans (hJ1 i hi)]
    exact h1

/-- `∫₀^α 2a(α-a) (μ/(1+aμ))³ da = g(αμ)` -/
theorem gg_int {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) :
    ∫ a in (0 : ℝ)..α, 2 * (a * (α - a)) * (μ / (1 + a * μ)) ^ 3 = gg (α * μ) := by
  have h4 : ∀ a ∈ uIcc 0 α, 1 + a * μ ≠ 0 := fun a ha => by
    rw [uIcc_of_le hα] at ha
    have := mul_nonneg ha.1 hμ
    linarith
  let F : ℝ → ℝ := fun a => (α * μ + 1) / (1 + a * μ) ^ 2 - 2 * (α * μ + 2) / (1 + a * μ)
    - 2 * log (1 + a * μ)
  have h3 : ∀ a ∈ uIcc 0 α, HasDerivAt F (2 * (a * (α - a)) * (μ / (1 + a * μ)) ^ 3) a := fun a ha => by
    have h6 := h4 a ha
    have h5 : HasDerivAt (fun a => 1 + a * μ) μ a := by
      simpa using ((hasDerivAt_id a).mul_const μ).const_add 1
    refine ((((hasDerivAt_const a (α * μ + 1)).div (h5.pow 2) (pow_ne_zero 2 h6)).sub
      ((hasDerivAt_const a (2 * (α * μ + 2))).div h5 h6)).sub ((h5.log h6).const_mul 2)).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  have h7 : ContinuousOn (fun a => 2 * (a * (α - a)) * (μ / (1 + a * μ)) ^ 3) (uIcc 0 α) :=
    ContinuousOn.mul (by fun_prop) ((ContinuousOn.div (by fun_prop) (by fun_prop) h4).pow 3)
  rw [integral_eq_sub_of_hasDerivAt h3 h7.intervalIntegrable]
  have h8 : 1 + α * μ ≠ 0 := h4 α right_mem_uIcc
  simp only [F, gg, zero_mul, add_zero, log_one, mul_zero, sub_zero, one_pow, div_one]
  field_simp
  ring

namespace Ev
variable {h}
variable {ι : Type} {μ : ι → ℝ} {E : ℝ} (H : Ev h E μ)
include H

/-- `∑ g(αμ_i) = Gf(α, E)` -/
theorem gg_sum {α : ℝ} (hα : 0 ≤ α) : HasSum (fun i => gg (α * μ i)) (Gf h α E) := by
  have := H.ct
  have h1 : HasSum (fun i => ∫ a in (0 : ℝ)..α, 2 * (a * (α - a)) * (μ i / (1 + a * μ i)) ^ 3)
      (∫ a in (0 : ℝ)..α, 2 * (a * (α - a)) * tW h a E) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i _ => 2 * (α * α) * μ i ^ 3) ?_ ?_ ?_ ?_ ?_
    · intro i
      have : Measurable fun a => 2 * (a * (α - a)) * (μ i / (1 + a * μ i)) ^ 3 := by fun_prop
      exact this.aestronglyMeasurable
    · refine fun i => ae_of_all _ fun a ha => ?_
      rw [uIoc_of_le hα] at ha
      have h0 := H.pos i
      have h2 := ha.1.le
      have h3 : 0 ≤ α - a := by linarith [ha.2]
      have h4 : 0 ≤ a * μ i := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h5 : μ i / (1 + a * μ i) ≤ μ i := div_le_self h0.le (by linarith)
      have h6 : 0 ≤ μ i / (1 + a * μ i) := by positivity
      have h7 : α - a ≤ α := by linarith
      have h8 := ha.2
      gcongr
    · exact ae_of_all _ fun _ _ => H.cub.mul_left _
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun a ha => ?_
      rw [uIoc_of_le hα] at ha
      exact (H.sum a ha.1.le).mul_left _
  simp only [gg_int hα (H.pos _).le] at h1
  exact h1

theorem psi_sum (P : List ℤ) {T : ℝ} (hT : 0 ≤ T) {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (fun s => Gf h (α * exp s) E) (Icc (-T) T) ∧
    HasSum (fun i => ∫ s in (-T)..T, psi P T s * gg (α * μ i * exp s))
      (∫ s in (-T)..T, psi P T s * Gf h (α * exp s) E) := by
  have := H.ct
  have e1 : ∀ i s, α * exp s * μ i = α * μ i * exp s := fun i s => by ring
  have h1 : ∀ s, HasSum (fun i => gg (α * μ i * exp s)) (Gf h (α * exp s) E) := fun s => by
    have := H.gg_sum (α := α * exp s) (by positivity)
    simpa only [e1] using this
  have h2 : ∀ i, ∀ s ∈ Icc (-T) T, ‖gg (α * μ i * exp s)‖ ≤ (α * exp T) ^ 3 * μ i ^ 3 :=
    fun i s hs => by
      have h0 := (H.pos i).le
      have h3 : 0 ≤ α * μ i * exp s := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (gg_nonneg h3), ← mul_pow]
      refine (gg_le h3).trans (pow_le_pow_left₀ h3 ?_ 3)
      have : exp s ≤ exp T := exp_le_exp.mpr hs.2
      calc α * μ i * exp s ≤ α * μ i * exp T := by gcongr
        _ = _ := by ring
  have c1 : ∀ i, Continuous fun s => gg (α * μ i * exp s) := fun i =>
    gk_cont (mul_nonneg hα (H.pos i).le) 0
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (psi_cont P T).continuousOn
  have hI : ∀ s ∈ uIoc (-T) T, s ∈ Icc (-T) T := fun s hs => by
    rw [uIoc_of_le (by linarith)] at hs; exact ⟨hs.1.le, hs.2⟩
  constructor
  · have := continuousOn_tsum (fun i => (c1 i).continuousOn) (H.cub.mul_left ((α * exp T) ^ 3)) h2
    exact this.congr fun s _ => (h1 s).tsum_eq.symm
  · refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i _ => K * ((α * exp T) ^ 3 * μ i ^ 3)) ?_ ?_ ?_ ?_ ?_
    · exact fun i => ((psi_cont P T).mul (c1 i)).aestronglyMeasurable
    · refine fun i => ae_of_all _ fun s hs => ?_
      rw [norm_mul]
      exact mul_le_mul (hK s (hI s hs)) (h2 i s (hI s hs)) (norm_nonneg _)
        ((norm_nonneg _).trans (hK s (hI s hs)))
    · exact ae_of_all _ fun _ _ => (H.cub.mul_left _).mul_left K
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun s _ => (h1 s).mul_left _

/-- the averaged inequality, summed over the eigenvalues -/
theorem cnt_S {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) {C : K → ℝ} {T : ℝ} (hT : 0 < T)
    (hC : ∀ k x, 0 ≤ x → Xs T * Gp (P k) x ≤ (∫ s in (-T)..T, psi (P k) T s * gg (x * exp s))
      + Xs T * (T * (C k * gg (exp 1 * x))))
    {n : ℝ} (hn : ∀ S, HasSum (fun i => ∑ k, c k * Gp (P k) (a k * μ i)) S → n ≤ S) :
    Xs T * n ≤ ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * Gf h (a k * exp s) E)
      + ∑ k, c k * (Xs T * (T * (C k * Gf h (exp 1 * a k) E))) := by
  have hX : 0 < Xs T := Xs_pos hT
  have h1 : HasSum (fun i => ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * gg (a k * μ i * exp s))
      + ∑ k, c k * (Xs T * (T * (C k * gg (exp 1 * a k * μ i)))))
      (∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * Gf h (a k * exp s) E)
      + ∑ k, c k * (Xs T * (T * (C k * Gf h (exp 1 * a k) E)))) := by
    refine (hasSum_sum fun k _ => (H.psi_sum (P k) hT.le (ha k).le).2.mul_left (c k)).add
      (hasSum_sum fun k _ => ?_)
    have h2 := H.gg_sum (α := exp 1 * a k) (mul_pos (exp_pos 1) (ha k)).le
    exact (((h2.mul_left _).mul_left _).mul_left _).mul_left _
  have h2 : Summable fun i => ∑ k, c k * Gp (P k) (a k * μ i) := by
    refine summable_sum fun k _ => Summable.mul_left _ ?_
    obtain ⟨D, hD, h3⟩ := Gp_bdd (P k)
    refine Summable.of_norm_bounded ((H.gg_sum (ha k).le).summable.mul_left D) fun i => ?_
    exact h3 _ (mul_nonneg (ha k).le (H.pos i).le)
  refine (mul_le_mul_of_nonneg_left (hn _ h2.hasSum) hX.le).trans
    (hasSum_le (fun i => ?_) (h2.hasSum.mul_left (Xs T)) h1)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h5 := mul_le_mul_of_nonneg_left (hC k (a k * μ i) (mul_nonneg (ha k).le (H.pos i).le)) (hc k)
  rw [← mul_assoc (exp 1)] at h5
  linarith

end Ev

end

end BeatLieb.D4.Nd
