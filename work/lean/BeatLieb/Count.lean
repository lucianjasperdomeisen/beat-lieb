module

public import BeatLieb.Spectral
public import BeatLieb.EnergyInst

/-!
# Counting eigenvalues with a certificate (Steps 3, 5 and 24, at positive energy)
-/

@[expose] public section

namespace BeatLieb

open Real Filter Topology Set
open scoped ComplexConjugate

noncomputable section

/-- A certificate: `g(x) = B/(x+M) + ∑ bₖ (aₖ-x)/(x+aₖ)²` with `g(x) ≥ x` on `(0,1]`, `g ≥ 0` on
`[1,∞)`. -/
structure Cert (K : Type) [Fintype K] where
  B : ℝ
  M : ℝ
  a : K → ℝ
  b : K → ℝ
  hB : 0 < B
  hM : 0 < M
  ha : ∀ k, 0 < a k
  hb : ∀ k, 0 ≤ b k
  hg1 : ∀ x, 0 < x → x ≤ 1 → x ≤ B / (x + M) + ∑ k, b k * ((a k - x) / (x + a k) ^ 2)
  hg0 : ∀ x, 1 ≤ x → 0 ≤ B / (x + M) + ∑ k, b k * ((a k - x) / (x + a k) ^ 2)

/-- `aμ²/(1+aμ)`, the contribution of the eigenvalue `μ` to `S(a)` -/
def sm (a μ : ℝ) : ℝ := a * μ ^ 2 / (1 + a * μ)

theorem sm_diff {a h μ : ℝ} (ha : 0 < a) (hh : 0 < h) (hμ : 0 < μ) :
    μ * ((a - 1 / μ) / (1 / μ + a) ^ 2) ≤ sm a μ / a - 2 / h * (sm (a + h) μ - sm a μ) := by
  have h1 : 0 < 1 + a * μ := by positivity
  have h2 : 0 < 1 + (a + h) * μ := by positivity
  have e1 : μ * ((a - 1 / μ) / (1 / μ + a) ^ 2) = μ ^ 2 / (1 + a * μ) - 2 * μ ^ 2 / (1 + a * μ) ^ 2 := by
    field_simp; ring
  have e2 : sm a μ / a - 2 / h * (sm (a + h) μ - sm a μ)
      = μ ^ 2 / (1 + a * μ) - 2 * μ ^ 2 / ((1 + a * μ) * (1 + (a + h) * μ)) := by
    unfold sm; field_simp; ring
  rw [e1, e2]
  refine sub_le_sub_left ?_ _
  rw [sq (1 + a * μ)]
  gcongr
  linarith

theorem Cert.pointwise {K : Type} [Fintype K] (C : Cert K) {h μ : ℝ} (hh : 0 < h) (hμ : 0 ≤ μ) :
    (if 1 < μ then (1 : ℝ) else 0) ≤ C.B * (sm C.M μ / C.M)
      + ∑ k, C.b k * (sm (C.a k) μ / C.a k - 2 / h * (sm (C.a k + h) μ - sm (C.a k) μ)) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · have h0 : ¬ (1 : ℝ) < 0 := by norm_num
    simp [sm, h0]
  have hx : 0 < 1 / μ := by positivity
  set g := C.B / (1 / μ + C.M) + ∑ k, C.b k * ((C.a k - 1 / μ) / (1 / μ + C.a k) ^ 2) with hg
  have h1 : μ * g ≤ C.B * (sm C.M μ / C.M)
      + ∑ k, C.b k * (sm (C.a k) μ / C.a k - 2 / h * (sm (C.a k + h) μ - sm (C.a k) μ)) := by
    rw [hg, mul_add, Finset.mul_sum]
    refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun k _ => ?_)
    · have := C.hM
      unfold sm; field_simp
    · have := mul_le_mul_of_nonneg_left (sm_diff (C.ha k) hh hμ) (C.hb k)
      refine le_trans (le_of_eq ?_) this
      ring
  refine le_trans ?_ h1
  split_ifs with h2
  · have h3 := C.hg1 (1 / μ) hx ((div_le_one hμ).mpr h2.le)
    rw [← hg] at h3
    calc (1 : ℝ) = μ * (1 / μ) := by field_simp
      _ ≤ μ * g := mul_le_mul_of_nonneg_left h3 hμ.le
  · have h3 := C.hg0 (1 / μ) ((one_le_div hμ).mpr (not_lt.mp h2))
    exact mul_nonneg hμ.le h3

namespace OpData
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H) {E : ℝ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the right hand side of the count at energy `E` with difference quotients of step `h` -/
def rhs {K : Type} [Fintype K] (C : Cert K) (S : ℝ → ℝ) (h : ℝ) : ℝ :=
  C.B * (S C.M / C.M) + ∑ k, C.b k * (S (C.a k) / C.a k - 2 / h * (S (C.a k + h) - S (C.a k)))

theorem hasSum_rhs {K : Type} [Fintype K] (C : Cert K) {ι : Type*} {μ : ι → ℝ} {S : ℝ → ℝ}
    (hS : ∀ α, 0 ≤ α → HasSum (fun i => sm α (μ i)) (S α)) {h : ℝ} (hh : 0 < h) :
    HasSum (fun i => C.B * (sm C.M (μ i) / C.M) + ∑ k, C.b k * (sm (C.a k) (μ i) / C.a k
      - 2 / h * (sm (C.a k + h) (μ i) - sm (C.a k) (μ i)))) (rhs C S h) := by
  refine (((hS _ C.hM.le).div_const _).mul_left _).add (hasSum_sum fun k _ => ?_)
  have h1 := hS _ (C.ha k).le
  have h2 := hS (C.a k + h) (add_pos (C.ha k) hh).le
  exact ((h1.div_const _).sub ((h2.sub h1).mul_left _)).mul_left _

/-- **Birman–Schwinger count.** If `⟪w, Q_E w⟫ > ‖w‖²` on an `n`-dimensional space, then `n` is at
most the number of eigenvalues `> 1` of `Q_E`, hence at most the certificate sum. -/
theorem dim_le (hE : 0 < E) {n : ℕ} (w : (Fin n → ℂ) →ₗ[ℂ] H)
    (hw : ∀ c, c ≠ 0 → ‖w c‖ ^ 2 < (⟪w c, O.Q E (w c)⟫).re)
    {K : Type} [Fintype K] (C : Cert K) {h : ℝ} (hh : 0 < h) :
    (n : ℝ) ≤ rhs C (fun α => O.Sf α E) h := by
  obtain ⟨ι, b, μ, hμ, hb, h2, hS⟩ := O.exists_eigen hE
  have hfin : {i | 1 < μ i}.Finite := by
    have h3 : ∀ᶠ i in cofinite, μ i ^ 2 < 1 :=
      (h2.summable.tendsto_cofinite_zero).eventually (gt_mem_nhds one_pos)
    refine (Filter.eventually_cofinite.mp h3).subset fun i hi => ?_
    simp only [mem_ofPred_eq, not_lt] at hi ⊢
    nlinarith
  set J := hfin.toFinset with hJ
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
      rwa [re_inner_self] at h7
    refine absurd (hasSum_le (fun i => ?_) h5 h6) (not_le.mpr h1)
    rcases le_or_gt (μ i) 1 with h7 | h7
    · exact mul_le_of_le_one_left (by positivity) h7
    · rw [h3 i h7]; simp
  have h1 := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h3 := hasSum_rhs C (S := fun α => O.Sf α E) (μ := μ) (fun α hα => hS α hα) hh
  calc (n : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast h1
    _ = ∑ i ∈ J, (if 1 < μ i then (1 : ℝ) else 0) := by
        rw [Finset.sum_congr rfl fun i hi => ite_eq_left (by
          rw [hJ, Set.Finite.mem_toFinset] at hi; exact hi)]
        simp
    _ ≤ ∑ i ∈ J, _ := Finset.sum_le_sum fun i _ => C.pointwise hh (hμ i)
    _ ≤ _ := sum_le_hasSum J (fun i _ => le_trans (by split_ifs <;> norm_num)
        (C.pointwise hh (hμ i))) h3

end OpData

end

end BeatLieb
