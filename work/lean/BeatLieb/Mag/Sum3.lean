module

public import BeatLieb.V2.CntR

/-!
# Sums over the eigenvalues in three dimensions

`Ev.cnt_S`, `cnt` and `cnt_le` of round 2 count eigenvalues `> 1`. Here the indicator function is replaced by
any function `t ≥ 0`: if `t(μ) ≤ (A/√M) S_M(μ) - ∑ c_k (p_k(θ)ρ)(a_k μ)` for all `μ > 0`, then
`∑ t(μ_i(E)) ≥ n` for all small `E` implies `n ≤ A/(4π) ∫|φ|³`.
-/

@[expose] public section

namespace BeatLieb.Mag

open MeasureTheory SchwartzMap Real Filter Topology Set intervalIntegral
open BeatLieb.V2 (Ev Gp Gp_avg Xs Xs_pos psi rho RE Crt Rf Rf_shift int_lim weak)

noncomputable section

universe u

/-- the averaged inequality, summed over the eigenvalues -/
theorem ev_sum {ι : Type u} {S : ℝ → ℝ} {μ : ι → ℝ} (h : Ev S μ) {t : ℝ → ℝ}
    {n : ℝ} (hs : Summable fun i => t (μ i)) (hn : n ≤ ∑' i, t (μ i))
    {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k) (ha : ∀ k, 0 < a k)
    {B M : ℝ} (hM : 0 < M) (hD : ∀ μ : ℝ, 0 < μ → t μ ≤ B * sm M μ - ∑ k, c k * Gp (P k) (a k * μ))
    {C : K → ℝ} {T : ℝ} (hT : 0 < T) (hC : ∀ k x, 0 ≤ x → ∫ s in (-T)..T, psi (P k) T s
      * rho (x * exp s) ≤ Xs T * (Gp (P k) x + T * (C k * V2.wt (exp 1 * x)))) :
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
  have h2 : ∀ i, X * t (μ i) ≤ F i := fun i => by
    have h3 := mul_le_mul_of_nonneg_left (hD (μ i) (h.pos i)) hX.le
    have h4 : ∀ k, c k * ∫ s in (-T)..T, psi (P k) T s * rho (a k * μ i * exp s)
        ≤ c k * (X * (Gp (P k) (a k * μ i)
          + T * (C k * (exp 1 * a k * sm (exp 1 * a k) (μ i))))) := fun k => by
      refine mul_le_mul_of_nonneg_left ?_ (hc k)
      have h5 := hC k (a k * μ i) (mul_nonneg (ha k).le (h.pos i).le)
      rwa [← mul_assoc (exp 1), ← V2.wt_sm] at h5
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
  calc X * n ≤ X * ∑' i, t (μ i) := mul_le_mul_of_nonneg_left hn hX.le
    _ ≤ _ := hasSum_le h2 (hs.hasSum.mul_left X) h1

variable {φ : E3 → ℂ} (h : RT φ)

/-- the bound `n ≤ B S₀(M)` -/
theorem sum_le' {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (C : ∀ k, Crt (P k)) {B M : ℝ} (hM : 0 < M) {t : ℝ → ℝ}
    (hD : ∀ μ : ℝ, 0 < μ → t μ ≤ B * sm M μ - ∑ k, c k * Gp (P k) (a k * μ))
    {n E₀ : ℝ} (hE₀ : 0 < E₀) (hn : ∀ E, 0 < E → E ≤ E₀ → ∃ (ι : Type) (μ : ι → ℝ),
      Ev (fun α => h.op.Sf α E) μ ∧ (Summable fun i => t (μ i)) ∧ n ≤ ∑' i, t (μ i)) :
    n ≤ B * h.en.S0 M := by
  choose D hD0 hD1 using fun k => Gp_avg (hP k)
  -- a fixed interval, `E → 0`
  have h1 : ∀ T : ℝ, 0 < T → T ≤ 1 → n ≤ B * h.en.S0 M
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
      obtain ⟨ι, μ, h3, hs, hn'⟩ := hn E hE.1 hE.2
      exact ev_sum h3 hs hn' hc ha hM hD hT fun k x hx => hD1 k T hT hT1 x hx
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

/-- **the bound for sums over the eigenvalues in three dimensions** -/
theorem sum_le3 {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (C : ∀ k, Crt (P k)) {A M : ℝ} (hA : 0 ≤ A) (hM : 0 < M) {t : ℝ → ℝ}
    (hD : ∀ μ : ℝ, 0 < μ → t μ ≤ A / √M * sm M μ - ∑ k, c k * Gp (P k) (a k * μ))
    {n E₀ : ℝ} (hE₀ : 0 < E₀) (hn : ∀ E, 0 < E → E ≤ E₀ → ∃ (ι : Type) (μ : ι → ℝ),
      Ev (fun α => h.op.Sf α E) μ ∧ (Summable fun i => t (μ i)) ∧ n ≤ ∑' i, t (μ i)) :
    n ≤ A / (4 * π) * intV32 φ := by
  refine (sum_le' h hc ha hP hP0 C hM hD hE₀ hn).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (h.S0_upper hM) hA
  calc A / √M * h.en.S0 M = A * (h.en.S0 M / √M) := by ring
    _ ≤ A * (intV32 φ / (4 * π)) := h1
    _ = _ := by ring

end

end BeatLieb.Mag
