module

public import BeatLieb.V2.One

/-!
# The functions of one variable in four dimensions

`g(x) = 1 + x - 1/(1+x) - 2 log(1+x)` is the contribution of one eigenvalue to
`(1/(32π²)) α² ∫V² - R₄(α)`, and `gk k = θ^k g` with `θ = x d/dx`. For `k ≥ 1`, `gk k x = x q_k(t)` with
`t = x/(1+x)` and polynomials `q_k`, given by lists of integer coefficients, with `q₁ = t²`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology Set intervalIntegral
open BeatLieb.V2 (pv ad dv nx pv_ad pv_neg pv_dv pv_nx pv_bdd chi_cont chi_nonneg psi psi_cont
  parts_sum Xs Xs_pos)

/-- `q_k` for `k ≥ 1` -/
def ql : ℕ → List ℤ
  | 0 => []
  | 1 => [0, 0, 1]
  | k + 2 => nx (ql (k + 1))

noncomputable section

/-! ### Polynomials with a double zero -/

/-- a double zero at `0` -/
def Z2 (l : List ℤ) : Prop := pv l 0 = 0 ∧ pv (dv l) 0 = 0

theorem Z2.le {l : List ℤ} (hl : Z2 l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |pv l t| ≤ C * t ^ 2 := by
  match l, hl with
  | [], _ => exact ⟨0, le_rfl, fun t _ _ => by simp [pv]⟩
  | [a], h =>
    have h1 : (a : ℝ) = 0 := by simpa [pv] using h.1
    exact ⟨0, le_rfl, fun t _ _ => by simp [pv, h1]⟩
  | a :: b :: l, h =>
    have h1 : (a : ℝ) = 0 := by simpa [pv] using h.1
    have h2 : (b : ℝ) = 0 := by simpa [dv, pv_ad, pv] using h.2
    obtain ⟨C, hC, h3⟩ := pv_bdd l
    refine ⟨C, hC, fun t h0 h4 => ?_⟩
    have h5 : pv (a :: b :: l) t = t ^ 2 * pv l t := by simp only [pv, h1, h2]; ring
    rw [h5, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2), mul_comm]
    exact mul_le_mul_of_nonneg_right (h3 t h0 h4) (by positivity)

theorem Z2.nx {l : List ℤ} (hl : Z2 l) : Z2 (nx l) := by
  refine ⟨by rw [pv_nx, hl.1]; simp, ?_⟩
  have h1 := pv_dv (V2.nx l) 0
  have h2 : HasDerivAt (fun t => pv l t + t * (1 - t) * pv (dv l) t) 0 0 := by
    have h3 : HasDerivAt (fun t : ℝ => t * (1 - t)) 1 0 := by
      refine ((hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).const_sub 1)).congr_deriv ?_
      simp
    refine ((pv_dv l 0).add (h3.mul (pv_dv (dv l) 0))).congr_deriv ?_
    rw [hl.2]; simp
  have h4 : pv (V2.nx l) = fun t => pv l t + t * (1 - t) * pv (dv l) t := funext fun t => pv_nx l t
  rw [h4] at h1
  exact h1.unique h2

theorem ql_Z2 (k : ℕ) : Z2 (ql (k + 1)) := by
  induction k with
  | zero => constructor <;> simp [ql, pv, dv, ad]
  | succ k ih => exact ih.nx

/-! ### `g` and its derivatives -/

/-- the contribution of an eigenvalue -/
def gg (x : ℝ) : ℝ := 1 + x - 1 / (1 + x) - 2 * log (1 + x)

/-- `θ^k g` -/
def gk : ℕ → ℝ → ℝ
  | 0, x => gg x
  | k + 1, x => x * pv (ql (k + 1)) (x / (1 + x))

theorem gk_zero (x : ℝ) : gk 0 x = gg x := rfl
theorem gk_succ (k : ℕ) (x : ℝ) : gk (k + 1) x = x * pv (ql (k + 1)) (x / (1 + x)) := rfl

theorem gg_zero : gg 0 = 0 := by simp [gg]

theorem gg_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt gg (x ^ 2 / (1 + x) ^ 2) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
  have h3 := (h2.sub ((hasDerivAt_const x (1 : ℝ)).div h2 h1)).sub ((h2.log h1).const_mul 2)
  refine h3.congr_deriv ?_
  field_simp
  ring

theorem gg_mono : MonotoneOn gg (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x hx => (gg_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (gg_deriv (interior_subset hx)).hasDerivWithinAt) fun x hx => by positivity

theorem gg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gg x := by
  rw [← gg_zero]; exact gg_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx

/-- `x³/(1+x)² ≤ 3 g(x)` -/
theorem cub_le {x : ℝ} (hx : 0 ≤ x) : x * (x / (1 + x)) ^ 2 ≤ 3 * gg x := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => 3 * gg y - y ^ 3 / (1 + y) ^ 2)
      (2 * y ^ 3 / (1 + y) ^ 3) y := fun y hy => by
    have hy' : 0 ≤ y := hy
    have h1 : 1 + y ≠ 0 := by linarith
    have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + y)) y := by
      refine (((hasDerivAt_id y).const_add 1).pow 2).congr_deriv ?_
      simp
    refine (((gg_deriv hy').const_mul 3).sub ((hasDerivAt_pow 3 y).div h2 (by positivity))).congr_deriv ?_
    field_simp
    push_cast
    ring
  have h1 : MonotoneOn (fun y => 3 * gg y - y ^ 3 / (1 + y) ^ 2) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' : 0 ≤ x := interior_subset hx
    positivity
  have h2 := h1 (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici (0 : ℝ) from hx) hx
  simp only [gg_zero] at h2
  have h3 : x * (x / (1 + x)) ^ 2 = x ^ 3 / (1 + x) ^ 2 := by rw [div_pow]; ring
  rw [h3]
  norm_num at h2
  linarith

theorem gg_le {x : ℝ} (hx : 0 ≤ x) : gg x ≤ x ^ 3 := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y => y ^ 3 - gg y) (3 * y ^ 2 - y ^ 2 / (1 + y) ^ 2) y :=
    fun y hy => by
      refine ((hasDerivAt_pow 3 y).sub (gg_deriv hy)).congr_deriv ?_
      norm_num
  have h1 : MonotoneOn (fun y => y ^ 3 - gg y) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' : 0 ≤ x := interior_subset hx
    have h2 : x ^ 2 / (1 + x) ^ 2 ≤ x ^ 2 := div_le_self (by positivity) (one_le_pow₀ (by linarith))
    have h3 : 0 ≤ x ^ 2 := by positivity
    linarith
  have h2 := h1 (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici (0 : ℝ) from hx) hx
  simp only [gg_zero] at h2
  norm_num at h2
  linarith

theorem gk_bdd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |gk k x| ≤ C * gg x := by
  cases k with
  | zero => exact ⟨1, zero_le_one, fun x hx => by rw [one_mul, gk_zero, abs_of_nonneg (gg_nonneg hx)]⟩
  | succ k =>
    obtain ⟨C, hC, h1⟩ := (ql_Z2 k).le
    refine ⟨C * 3, by positivity, fun x hx => ?_⟩
    have h2 := h1 (x / (1 + x)) (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    rw [gk, abs_mul, abs_of_nonneg hx]
    calc x * |pv (ql (k + 1)) (x / (1 + x))| ≤ x * (C * (x / (1 + x)) ^ 2) := by gcongr
      _ = C * (x * (x / (1 + x)) ^ 2) := by ring
      _ ≤ C * (3 * gg x) := mul_le_mul_of_nonneg_left (cub_le hx) hC
      _ = _ := by ring

theorem gk_deriv {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => gk k (x * exp s)) (gk (k + 1) (x * exp s)) s := by
  have h0 : HasDerivAt (fun s => x * exp s) (x * exp s) s := (Real.hasDerivAt_exp s).const_mul x
  have hy : 0 ≤ x * exp s := by positivity
  set y := x * exp s with hyd
  have h1 : (1 + y) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun s => 1 + x * exp s) y s := h0.const_add 1
  cases k with
  | zero =>
    have h5 : HasDerivAt gg (y ^ 2 / (1 + y) ^ 2) ((fun s => x * exp s) s) := gg_deriv hy
    have h3 : HasDerivAt (fun s => gg (x * exp s)) (y ^ 2 / (1 + y) ^ 2 * y) s :=
      HasDerivAt.comp (h₂ := gg) (h := fun s => x * exp s) s h5 h0
    refine h3.congr_deriv ?_
    simp only [gk, ql, pv]
    push_cast
    field_simp
    ring
  | succ k =>
    have h4 : HasDerivAt (fun s => x * exp s / (1 + x * exp s)) (y / (1 + y) * (1 - y / (1 + y))) s := by
      refine (h0.div h2 h1).congr_deriv ?_
      field_simp
      ring
    have h3 := h0.mul ((pv_dv (ql (k + 1)) (y / (1 + y))).comp s h4)
    refine h3.congr_deriv ?_
    simp only [gk, ql, pv_nx, Function.comp_apply]
    ring

theorem gk_cont {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Continuous fun s => gk k (x * exp s) :=
  continuous_iff_continuousAt.mpr fun s => (gk_deriv hx k s).continuousAt

/-- `p(θ) g` -/
def Gp (P : List ℤ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gk k x

theorem Gp_bdd (P : List ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |Gp P x| ≤ C * gg x := by
  choose D hD h1 using gk_bdd
  refine ⟨∑ k ∈ Finset.range P.length, |(P.getD k 0 : ℝ)| * D k,
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hD _), fun x hx => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 k x hx) (abs_nonneg _)

/-- averaging of `p(θ)g` over a short interval -/
theorem Gp_avg {P : List ℤ} (hP : P.length ≤ 7) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 < S → S ≤ 1 →
    ∀ x : ℝ, 0 ≤ x → Xs S * Gp P x ≤ (∫ s in (-S)..S, psi P S s * gg (x * exp s))
      + Xs S * (S * (C * gg (exp 1 * x))) := by
  choose D hD h1 using gk_bdd
  refine ⟨∑ k ∈ Finset.range P.length, |(P.getD k 0 : ℝ)| * D (k + 1),
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hD _), fun S hS hS1 x hx => ?_⟩
  set C := ∑ k ∈ Finset.range P.length, |(P.getD k 0 : ℝ)| * D (k + 1) with hC
  have h2 := parts_sum S hP (g := fun k s => gk k (x * exp s)) (fun k _ s => gk_deriv hx k s)
    (fun k _ => gk_cont hx k) (gk_cont hx 0)
  have h3 : ∫ s in (-S)..S, psi P S s * gg (x * exp s)
      = ∫ s in (-S)..S, V2.chi S 0 s * Gp P (x * exp s) := h2.symm
  have h4 : ∀ s, HasDerivAt (fun s => Gp P (x * exp s))
      (∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gk (k + 1) (x * exp s)) s := fun s =>
    HasDerivAt.fun_sum fun k _ => (gk_deriv hx k s).const_mul _
  have h5 : ∀ s ∈ Icc (-S) S, ‖∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gk (k + 1) (x * exp s)‖
      ≤ C * gg (exp 1 * x) := fun s hs => by
    refine (norm_sum_le _ _).trans ?_
    rw [hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h6 : x * exp s ≤ exp 1 * x := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hs.2.trans hS1)) hx
    have h0 : 0 ≤ x * exp s := by positivity
    have h7 := (h1 (k + 1) (x * exp s) h0).trans
      (mul_le_mul_of_nonneg_left (gg_mono h0 (h0.trans h6) h6) (hD _))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
  have h6 : ∀ s ∈ Icc (-S) S, Gp P x - S * (C * gg (exp 1 * x)) ≤ Gp P (x * exp s) := fun s hs => by
    have h7 := (convex_Icc (-S) S).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => Gp P (x * exp s)) (fun s _ => (h4 s).hasDerivWithinAt) h5
      (show (0 : ℝ) ∈ Icc (-S) S from ⟨by linarith, hS.le⟩) hs
    simp only [exp_zero, mul_one, sub_zero, Real.norm_eq_abs] at h7
    have h8 : |s| ≤ S := abs_le.mpr hs
    have h9 : 0 ≤ C * gg (exp 1 * x) := (norm_nonneg _).trans (h5 s hs)
    have h10 := mul_le_mul_of_nonneg_left h8 h9
    linarith [neg_abs_le (Gp P (x * exp s) - Gp P x)]
  have h7 : Xs S * (Gp P x - S * (C * gg (exp 1 * x))) ≤ ∫ s in (-S)..S, V2.chi S 0 s * Gp P (x * exp s) := by
    rw [Xs, ← intervalIntegral.integral_mul_const]
    refine integral_mono_on (by linarith) ?_ ?_ fun s hs =>
      mul_le_mul_of_nonneg_left (h6 s hs) (chi_nonneg hs)
    · exact ((chi_cont S 0).mul continuous_const).intervalIntegrable _ _
    · exact ((chi_cont S 0).mul (continuous_iff_continuousAt.mpr fun s =>
        (h4 s).continuousAt)).intervalIntegrable _ _
  rw [h3]
  linarith

/-- `p(2)` -/
def P2 (P : List ℤ) : ℝ := ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * 2 ^ k

/-- `p(θ) α² = p(2) α²`, averaged -/
theorem sq_avg {P : List ℤ} (hP : P.length ≤ 7) (h0 : 0 ≤ P2 P) {S : ℝ} (hS : 0 < S) :
    ∫ s in (-S)..S, psi P S s * exp s ^ 2 ≤ Xs S * (P2 P * exp S ^ 2) := by
  have hd : ∀ (k : ℕ) (s : ℝ), HasDerivAt (fun s => 2 ^ k * exp s ^ 2) (2 ^ (k + 1) * exp s ^ 2) s :=
    fun k s => by
      refine (((Real.hasDerivAt_exp s).pow 2).const_mul (2 ^ k)).congr_deriv ?_
      push_cast; ring
  have hc : ∀ k : ℕ, Continuous fun s : ℝ => 2 ^ k * exp s ^ 2 := fun k => by fun_prop
  have h2 := parts_sum S hP (g := fun k s => 2 ^ k * exp s ^ 2) (fun k _ s => hd k s)
    (fun k _ => hc k) (hc 0)
  simp only [pow_zero, one_mul] at h2
  rw [← h2]
  have h3 : ∀ s, ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * (2 ^ k * exp s ^ 2)
      = P2 P * exp s ^ 2 := fun s => by
    rw [P2, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h3]
  rw [Xs, ← intervalIntegral.integral_mul_const]
  refine integral_mono_on (by linarith) ?_ ?_ fun s hs => ?_
  · exact ((chi_cont S 0).mul (by fun_prop)).intervalIntegrable _ _
  · exact ((chi_cont S 0).mul continuous_const).intervalIntegrable _ _
  · refine mul_le_mul_of_nonneg_left ?_ (chi_nonneg hs)
    have : exp s ≤ exp S := exp_le_exp.mpr hs.2
    gcongr

end

end BeatLieb.D4
