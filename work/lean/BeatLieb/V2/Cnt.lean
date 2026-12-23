module

public import BeatLieb.V2.Enl

/-!
# Counting eigenvalues

The inequality of one variable is averaged against the test functions and summed over the
eigenvalues of the Birman–Schwinger operator at energy `E`. Then `E → 0` and the length of the
interval tends to zero.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology Set intervalIntegral

noncomputable section

universe u

/-- `μ` lists the positive eigenvalues, and `S(α) = ∑ αμ²/(1+αμ)` -/
structure Ev {ι : Type u} (S : ℝ → ℝ) (μ : ι → ℝ) : Prop where
  ct : Countable ι
  pos : ∀ i, 0 < μ i
  sq : Summable fun i => μ i ^ 2
  sum : ∀ α, 0 ≤ α → HasSum (fun i => sm α (μ i)) (S α)

section
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H) {E : ℝ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- If `⟪w, Q_E w⟫ > ‖w‖²` on an `n`-dimensional space, then `Q_E` has at least `n` eigenvalues `> 1`. -/
theorem exists_Ev (hE : 0 < E) {n : ℕ} (w : (Fin n → ℂ) →ₗ[ℂ] H)
    (hw : ∀ c, c ≠ 0 → ‖w c‖ ^ 2 < (⟪w c, O.Q E (w c)⟫).re) :
    ∃ (ι : Type u) (μ : ι → ℝ) (J : Finset ι), Ev (fun α => O.Sf α E) μ ∧ n ≤ J.card ∧
      ∀ i ∈ J, 1 < μ i := by
  obtain ⟨ι, b, μ, hμ, hb, h2, hS⟩ := O.exists_eigen hE
  have hfin : {i | 1 < μ i}.Finite := by
    have h3 : ∀ᶠ i in cofinite, μ i ^ 2 < 1 :=
      (h2.summable.tendsto_cofinite_zero).eventually (gt_mem_nhds one_pos)
    refine (Filter.eventually_cofinite.mp h3).subset fun i hi => ?_
    simp only [mem_ofPred_eq, not_lt] at hi ⊢
    nlinarith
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
    have h4 : ∀ i, ⟪w c, b i⟫ * ⟪b i, O.Q E (w c)⟫ = ((μ i * ‖⟪b i, w c⟫‖ ^ 2 : ℝ) : ℂ) := fun i => by
      have e1 : ⟪b i, O.Q E (w c)⟫ = (μ i : ℂ) * ⟪b i, w c⟫ := by
        have h5 := inner_star_left (O.Q E) (b i) (w c)
        rw [O.star_Q hE, hb i, inner_smul_left, Complex.conj_ofReal] at h5
        exact h5.symm
      have e2 : ⟪w c, b i⟫ * ⟪b i, w c⟫ = ((‖⟪b i, w c⟫‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm (w c) (b i), Complex.conj_mul']; push_cast; rfl
      rw [e1]
      calc ⟪w c, b i⟫ * ((μ i : ℂ) * ⟪b i, w c⟫) = (μ i : ℂ) * (⟪w c, b i⟫ * ⟪b i, w c⟫) := by ring
        _ = _ := by rw [e2]; push_cast; ring
    have h5 : HasSum (fun i => μ i * ‖⟪b i, w c⟫‖ ^ 2) (⟪w c, O.Q E (w c)⟫).re := by
      have h6 := Complex.hasSum_re (b.hasSum_inner_mul_inner (w c) (O.Q E (w c)))
      simp only [h4, Complex.ofReal_re] at h6
      exact h6
    have h6 : HasSum (fun i => ‖⟪b i, w c⟫‖ ^ 2) (‖w c‖ ^ 2) := by
      have h7 := Complex.hasSum_re (b.hasSum_inner_mul_inner (w c) (w c))
      have e2 : ∀ i, ⟪w c, b i⟫ * ⟪b i, w c⟫ = ((‖⟪b i, w c⟫‖ ^ 2 : ℝ) : ℂ) := fun i => by
        rw [← inner_conj_symm (w c) (b i), Complex.conj_mul']; push_cast; rfl
      simp only [e2, Complex.ofReal_re] at h7
      rwa [OpData.re_inner_self] at h7
    refine absurd (hasSum_le (fun i => ?_) h5 h6) (not_le.mpr h1)
    rcases le_or_gt (μ i) 1 with h7 | h7
    · exact mul_le_of_le_one_left (by positivity) h7
    · rw [h3 i h7]; simp
  have h1 := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  -- restriction to the positive eigenvalues
  let s : Set ι := {i | 0 < μ i}
  have hs : ∀ i, i ∉ s → μ i = 0 := fun i hi => le_antisymm (not_lt.mp hi) (hμ i)
  have h3 : Summable fun i => μ i ^ 2 := h2.summable
  classical
  refine ⟨s, fun i => μ i, J.subtype (· ∈ s), ⟨?_, fun i => i.2, h3.comp_injective
    Subtype.val_injective, fun α hα => ?_⟩, ?_, fun i hi => hJ1 _ (Finset.mem_subtype.mp hi)⟩
  · have h4 : s ⊆ Function.support fun i => μ i ^ 2 := fun i hi => (pow_pos hi 2).ne'
    exact (h3.countable_support.mono h4).to_subtype
  · exact (hasSum_subtype_iff_of_support_subset (f := fun i => sm α (μ i)) fun i hi => by
      by_contra h5
      exact hi (by simp [sm, hs i h5])).mpr (hS α hα)
  · rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi =>
      show i ∈ s from zero_lt_one.trans (hJ1 i hi)]
    exact h1

end

namespace Ev
variable {ι : Type u} {S : ℝ → ℝ} {μ : ι → ℝ} (h : Ev S μ)
include h

/-- `R_E(α) = ∑ ρ(αμ)` -/
theorem rho_sum {α : ℝ} (hα : 0 ≤ α) : HasSum (fun i => rho (α * μ i)) (RE S α) := by
  have := h.ct
  have h1 : HasSum (fun i => ∫ a in (0 : ℝ)..α, sm a (μ i)) (∫ a in (0 : ℝ)..α, S a) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => α * μ i ^ 2)
      ?_ ?_ ?_ ?_ ?_
    · intro i
      have : Measurable fun a => sm a (μ i) := by unfold sm; fun_prop
      exact this.aestronglyMeasurable
    · refine fun i => ae_of_all _ fun a ha => ?_
      rw [uIoc_of_le hα] at ha
      have h0 := h.pos i
      have h3 := ha.1
      have h2 : 0 ≤ a * μ i := by positivity
      rw [sm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (div_le_self (by positivity) (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_right ha.2 (sq_nonneg _)
    · exact ae_of_all _ fun _ _ => h.sq.mul_left α
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun a ha => ?_
      rw [uIoc_of_le hα] at ha
      exact h.sum a ha.1.le
  have h2 : ∀ i, ∫ a in (0 : ℝ)..α, sm a (μ i) = α * μ i - log (1 + α * μ i) := fun i => by
    have h0 := h.pos i
    have h4 : ∀ a ∈ uIcc 0 α, 1 + a * μ i ≠ 0 := fun a ha => by
      rw [uIcc_of_le hα] at ha
      have := mul_nonneg ha.1 h0.le
      linarith
    have h3 : ∀ a ∈ uIcc 0 α, HasDerivAt (fun a => a * μ i - log (1 + a * μ i)) (sm a (μ i)) a :=
      fun a ha => by
        have h6 := h4 a ha
        have h5 : HasDerivAt (fun a => a * μ i) (μ i) a := by
          simpa using (hasDerivAt_id a).mul_const (μ i)
        refine (h5.sub ((h5.const_add 1).log h6)).congr_deriv ?_
        rw [sm, eq_div_iff h6, sub_mul, div_mul_cancel₀ _ h6]; ring
    have h7 : ContinuousOn (fun a => sm a (μ i)) (uIcc 0 α) := by
      unfold sm
      exact ContinuousOn.div (by fun_prop) (by fun_prop) h4
    rw [integral_eq_sub_of_hasDerivAt h3 h7.intervalIntegrable]
    simp
  simp only [h2] at h1
  refine (((h.sum α hα).mul_left α).sub (h1.mul_left (3 / 2))).congr_fun fun i => ?_
  rw [wt_sm]; rfl

theorem psi_sum (P : List ℤ) {T : ℝ} (hT : 0 ≤ T) {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (fun s => RE S (α * exp s)) (Icc (-T) T) ∧
    HasSum (fun i => ∫ s in (-T)..T, psi P T s * rho (α * μ i * exp s))
      (∫ s in (-T)..T, psi P T s * RE S (α * exp s)) := by
  have := h.ct
  have e1 : ∀ i s, α * exp s * μ i = α * μ i * exp s := fun i s => by ring
  have h1 : ∀ s, HasSum (fun i => rho (α * μ i * exp s)) (RE S (α * exp s)) := fun s => by
    have := h.rho_sum (α := α * exp s) (by positivity)
    simpa only [e1] using this
  have h2 : ∀ i, ∀ s ∈ Icc (-T) T, ‖rho (α * μ i * exp s)‖ ≤ (α * exp T) ^ 2 * μ i ^ 2 :=
    fun i s hs => by
      have h0 := (h.pos i).le
      have h3 : 0 ≤ α * μ i * exp s := by positivity
      refine (rho_bdd h3).trans ((wt_le h3).trans ?_)
      rw [← mul_pow]
      refine pow_le_pow_left₀ h3 ?_ 2
      have : exp s ≤ exp T := exp_le_exp.mpr hs.2
      calc α * μ i * exp s ≤ α * μ i * exp T := by gcongr
        _ = _ := by ring
  have c1 : ∀ i, Continuous fun s => rho (α * μ i * exp s) := fun i =>
    gk_cont (mul_nonneg hα (h.pos i).le) 0
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (psi_cont P T).continuousOn
  have hI : ∀ s ∈ uIoc (-T) T, s ∈ Icc (-T) T := fun s hs => by
    rw [uIoc_of_le (by linarith)] at hs; exact ⟨hs.1.le, hs.2⟩
  constructor
  · have := continuousOn_tsum (fun i => (c1 i).continuousOn) (h.sq.mul_left ((α * exp T) ^ 2)) h2
    exact this.congr fun s _ => (h1 s).tsum_eq.symm
  · refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i _ => K * ((α * exp T) ^ 2 * μ i ^ 2)) ?_ ?_ ?_ ?_ ?_
    · exact fun i => ((psi_cont P T).mul (c1 i)).aestronglyMeasurable
    · refine fun i => ae_of_all _ fun s hs => ?_
      rw [norm_mul]
      exact mul_le_mul (hK s (hI s hs)) (h2 i s (hI s hs)) (norm_nonneg _)
        ((norm_nonneg _).trans (hK s (hI s hs)))
    · exact ae_of_all _ fun _ _ => (h.sq.mul_left _).mul_left K
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun s _ => (h1 s).mul_left _

/-- the averaged inequality, summed over the eigenvalues -/
theorem cnt_S {n : ℕ} {J : Finset ι} (hn : n ≤ J.card) (hJ : ∀ i ∈ J, 1 < μ i)
    {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k) (ha : ∀ k, 0 < a k)
    {B M : ℝ} (hM : 0 < M) (hD : ∀ μ : ℝ, 0 < μ → (if 1 < μ then (1 : ℝ) else 0)
      ≤ B * sm M μ - ∑ k, c k * Gp (P k) (a k * μ))
    {C : K → ℝ} {T : ℝ} (hT : 0 < T) (hC : ∀ k x, 0 ≤ x → ∫ s in (-T)..T, psi (P k) T s
      * rho (x * exp s) ≤ Xs T * (Gp (P k) x + T * (C k * wt (exp 1 * x)))) :
    Xs T * n ≤ Xs T * (B * S M)
      - ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * RE S (a k * exp s))
      + ∑ k, c k * (Xs T * (T * (C k * (exp 1 * a k * S (exp 1 * a k))))) := by
  set X := Xs T with hXd
  have hX : 0 < X := Xs_pos hT
  let F : ι → ℝ := fun i => X * (B * sm M (μ i))
    - ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * rho (a k * μ i * exp s))
    + ∑ k, c k * (X * (T * (C k * (exp 1 * a k * sm (exp 1 * a k) (μ i)))))
  have h1 : HasSum F (X * (B * S M)
      - ∑ k, c k * (∫ s in (-T)..T, psi (P k) T s * RE S (a k * exp s))
      + ∑ k, c k * (X * (T * (C k * (exp 1 * a k * S (exp 1 * a k)))))) := by
    refine ((((h.sum M hM.le).mul_left B).mul_left X).sub (hasSum_sum fun k _ =>
      (h.psi_sum (P k) hT.le (ha k).le).2.mul_left (c k))).add (hasSum_sum fun k _ => ?_)
    have h2 := h.sum (exp 1 * a k) (mul_pos (exp_pos 1) (ha k)).le
    exact ((((h2.mul_left _).mul_left _).mul_left _).mul_left _).mul_left _
  have h2 : ∀ i, X * (if 1 < μ i then (1 : ℝ) else 0) ≤ F i := fun i => by
    have h3 := mul_le_mul_of_nonneg_left (hD (μ i) (h.pos i)) hX.le
    have h4 : ∀ k, c k * ∫ s in (-T)..T, psi (P k) T s * rho (a k * μ i * exp s)
        ≤ c k * (X * (Gp (P k) (a k * μ i)
          + T * (C k * (exp 1 * a k * sm (exp 1 * a k) (μ i))))) := fun k => by
      refine mul_le_mul_of_nonneg_left ?_ (hc k)
      have h5 := hC k (a k * μ i) (mul_nonneg (ha k).le (h.pos i).le)
      rwa [← mul_assoc (exp 1), ← wt_sm] at h5
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4 k
    have h6 : ∑ k, c k * (X * (Gp (P k) (a k * μ i)
          + T * (C k * (exp 1 * a k * sm (exp 1 * a k) (μ i)))))
        = X * ∑ k, c k * Gp (P k) (a k * μ i)
          + ∑ k, c k * (X * (T * (C k * (exp 1 * a k * sm (exp 1 * a k) (μ i))))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [F]
    rw [mul_sub] at h3
    linarith
  calc X * n ≤ X * J.card := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hX.le
    _ = ∑ i ∈ J, X * (if 1 < μ i then (1 : ℝ) else 0) := by
        rw [Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (hJ i hi), mul_one]]
        simp [mul_comm]
    _ ≤ ∑ i ∈ J, F i := Finset.sum_le_sum fun i _ => h2 i
    _ ≤ _ := sum_le_hasSum J (fun i _ => le_trans (mul_nonneg hX.le (by split_ifs <;> norm_num))
        (h2 i)) h1

end Ev

end

end BeatLieb.V2
