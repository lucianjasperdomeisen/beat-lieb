module

public import BeatLieb.V2.WeakR
public import BeatLieb.CountLimit

/-!
# The functions of one variable

`ρ(x) = x²/(1+x) - (3/2)(x - log(1+x))` is the contribution of one eigenvalue to `R`, and
`gk k = θ^k ρ` with `θ = x d/dx`. For `k ≥ 1`, `gk k x = x q_k(t)` with `t = x/(1+x)` and polynomials
`q_k`, given by lists of integer coefficients.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology Set intervalIntegral

noncomputable section

/-! ### Polynomials as lists -/

/-- the value of a polynomial, constant coefficient first -/
def pv : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => a + t * pv l t

end

/-- sum -/
def ad : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: ad l l'

/-- derivative -/
def dv : List ℤ → List ℤ
  | [] => []
  | _ :: l => ad l (0 :: dv l)

/-- `q ↦ q + X(1-X) q'` -/
def nx (l : List ℤ) : List ℤ := ad l (ad (0 :: dv l) (0 :: 0 :: (dv l).map fun a => -a))

/-- `2 q_k` for `k ≥ 1` -/
def ql : ℕ → List ℤ
  | 0 => []
  | 1 => [0, 1, -2]
  | k + 2 => nx (ql (k + 1))

noncomputable section

theorem pv_ad (l l' : List ℤ) (t : ℝ) : pv (ad l l') t = pv l t + pv l' t := by
  induction l generalizing l' with
  | nil => simp [ad, pv]
  | cons a l ih =>
    cases l' with
    | nil => simp [ad, pv]
    | cons b l' => simp only [ad, pv, ih]; push_cast; ring

theorem pv_neg (l : List ℤ) (t : ℝ) : pv (l.map fun a => -a) t = -pv l t := by
  induction l with
  | nil => simp [pv]
  | cons a l ih => simp only [List.map_cons, pv, ih]; push_cast; ring

theorem pv_dv (l : List ℤ) (t : ℝ) : HasDerivAt (pv l) (pv (dv l) t) t := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons a l ih =>
    refine (((hasDerivAt_id t).mul ih).const_add (a : ℝ)).congr_deriv ?_
    rw [dv, pv_ad, pv]
    simp only [id, Int.cast_zero]
    ring

theorem pv_nx (l : List ℤ) (t : ℝ) : pv (nx l) t = pv l t + t * (1 - t) * pv (dv l) t := by
  simp only [nx, pv_ad, pv, pv_neg, Int.cast_zero]; ring

theorem pv_bdd (l : List ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |pv l t| ≤ C := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun t _ _ => by simp [pv]⟩
  | cons a l ih =>
    obtain ⟨C, hC, h1⟩ := ih
    refine ⟨|(a : ℝ)| + C, by positivity, fun t h0 h2 => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_of_nonneg h0]
    have := mul_le_mul h2 (h1 t h0 h2) (abs_nonneg _) zero_le_one
    linarith

theorem pv_lin {l : List ℤ} (hl : pv l 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |pv l t| ≤ C * t := by
  cases l with
  | nil => exact ⟨0, le_rfl, fun t _ _ => by simp [pv]⟩
  | cons a l =>
    obtain ⟨C, hC, h1⟩ := pv_bdd l
    have h2 : (a : ℝ) = 0 := by simpa [pv] using hl
    refine ⟨C, hC, fun t h0 h3 => ?_⟩
    rw [pv, h2, zero_add, abs_mul, abs_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1 t h0 h3) h0

theorem ql_zero (k : ℕ) : pv (ql k) 0 = 0 := by
  match k with
  | 0 => rfl
  | 1 => simp [ql, pv]
  | k + 2 => rw [ql, pv_nx, ql_zero (k + 1)]; simp

/-! ### `ρ` and its derivatives -/

/-- `x²/(1+x)` -/
def wt (x : ℝ) : ℝ := x ^ 2 / (1 + x)

/-- the contribution of an eigenvalue to `R` -/
def rho (x : ℝ) : ℝ := wt x - 3 / 2 * (x - log (1 + x))

/-- `θ^k ρ` -/
def gk : ℕ → ℝ → ℝ
  | 0, x => rho x
  | k + 1, x => x * pv (ql (k + 1)) (x / (1 + x)) / 2

theorem gk_zero (x : ℝ) : gk 0 x = rho x := rfl
theorem gk_succ (k : ℕ) (x : ℝ) : gk (k + 1) x = x * pv (ql (k + 1)) (x / (1 + x)) / 2 := rfl

theorem wt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wt x := by unfold wt; positivity

theorem wt_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : wt x ≤ wt y := by
  unfold wt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy), mul_nonneg (hx.trans hxy) (sub_nonneg.mpr hxy),
    mul_nonneg (mul_nonneg hx (hx.trans hxy)) (sub_nonneg.mpr hxy)]

theorem wt_le {x : ℝ} (hx : 0 ≤ x) : wt x ≤ x ^ 2 := by
  unfold wt
  exact div_le_self (by positivity) (by linarith)

theorem wt_sm {a μ : ℝ} : a * sm a μ = wt (a * μ) := by unfold sm wt; ring

theorem log_le' {x : ℝ} (hx : 0 ≤ x) : log (1 + x) ≤ x := by
  have := log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  linarith

theorem le_log' {x : ℝ} (hx : 0 ≤ x) : x - wt x ≤ log (1 + x) := by
  have h1 := one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have h2 : x - wt x = 1 - (1 + x)⁻¹ := by
    unfold wt
    have : 1 + x ≠ 0 := by linarith
    field_simp; ring
  rwa [h2]

theorem rho_bdd {x : ℝ} (hx : 0 ≤ x) : |rho x| ≤ wt x := by
  have h1 := log_le' hx
  have h2 := le_log' hx
  have h3 := wt_nonneg hx
  rw [rho, abs_le]
  constructor <;> linarith

theorem gk_bdd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |gk k x| ≤ C * wt x := by
  cases k with
  | zero => exact ⟨1, zero_le_one, fun x hx => by rw [one_mul, gk_zero]; exact rho_bdd hx⟩
  | succ k =>
    obtain ⟨C, hC, h1⟩ := pv_lin (ql_zero (k + 1))
    refine ⟨C / 2, by positivity, fun x hx => ?_⟩
    have h2 := h1 (x / (1 + x)) (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    rw [gk, abs_div, abs_mul, abs_of_nonneg hx, abs_two]
    calc x * |pv (ql (k + 1)) (x / (1 + x))| / 2 ≤ x * (C * (x / (1 + x))) / 2 := by gcongr
      _ = C / 2 * wt x := by unfold wt; ring

theorem gk_deriv {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun s => gk k (x * exp s)) (gk (k + 1) (x * exp s)) s := by
  have h0 : HasDerivAt (fun s => x * exp s) (x * exp s) s := (Real.hasDerivAt_exp s).const_mul x
  have hy : 0 ≤ x * exp s := by positivity
  set y := x * exp s with hyd
  have h1 : (1 + y) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun s => 1 + x * exp s) y s := h0.const_add 1
  cases k with
  | zero =>
    have h3 : HasDerivAt (fun s => rho (x * exp s)) _ s :=
      ((h0.pow 2).div h2 h1).sub ((h0.sub (h2.log h1)).const_mul (3 / 2))
    refine h3.congr_deriv ?_
    simp only [gk, ql, pv, Pi.pow_apply, ← hyd]
    push_cast
    field_simp
    ring
  | succ k =>
    have h4 : HasDerivAt (fun s => x * exp s / (1 + x * exp s)) (y / (1 + y) * (1 - y / (1 + y))) s := by
      refine (h0.div h2 h1).congr_deriv ?_
      field_simp
      ring
    have h3 := ((h0.mul ((pv_dv (ql (k + 1)) (y / (1 + y))).comp s h4)).div_const 2)
    refine h3.congr_deriv ?_
    simp only [gk, ql, pv_nx, Function.comp_apply]
    ring

theorem gk_cont {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Continuous fun s => gk k (x * exp s) :=
  continuous_iff_continuousAt.mpr fun s => (gk_deriv hx k s).continuousAt

/-- `p(θ) ρ` -/
def Gp (P : List ℤ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gk k x

/-- the integral of the test function -/
def Xs (S : ℝ) : ℝ := ∫ s in (-S)..S, chi S 0 s

theorem Xs_pos {S : ℝ} (hS : 0 < S) : 0 < Xs S := by
  refine intervalIntegral_pos_of_pos_on ((chi_cont S 0).intervalIntegrable _ _) (fun s hs => ?_)
    (by linarith)
  rw [chi_zero]
  exact pow_pos (by nlinarith [hs.1, hs.2]) _

/-- averaging of `p(θ)ρ` over a short interval -/
theorem Gp_avg {P : List ℤ} (hP : P.length ≤ 7) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 < S → S ≤ 1 →
    ∀ x : ℝ, 0 ≤ x → ∫ s in (-S)..S, psi P S s * rho (x * exp s)
      ≤ Xs S * (Gp P x + S * (C * wt (exp 1 * x))) := by
  choose D hD h1 using gk_bdd
  refine ⟨∑ k ∈ Finset.range P.length, |(P.getD k 0 : ℝ)| * D (k + 1),
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hD _), fun S hS hS1 x hx => ?_⟩
  set C := ∑ k ∈ Finset.range P.length, |(P.getD k 0 : ℝ)| * D (k + 1) with hC
  have h2 := parts_sum S hP (g := fun k s => gk k (x * exp s)) (fun k _ s => gk_deriv hx k s)
    (fun k _ => gk_cont hx k) (gk_cont hx 0)
  have h3 : ∫ s in (-S)..S, psi P S s * rho (x * exp s)
      = ∫ s in (-S)..S, chi S 0 s * Gp P (x * exp s) := h2.symm
  have h4 : ∀ s, HasDerivAt (fun s => Gp P (x * exp s))
      (∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gk (k + 1) (x * exp s)) s := fun s =>
    HasDerivAt.fun_sum fun k _ => (gk_deriv hx k s).const_mul _
  have h5 : ∀ s ∈ Icc (-S) S, ‖∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gk (k + 1) (x * exp s)‖
      ≤ C * wt (exp 1 * x) := fun s hs => by
    refine (norm_sum_le _ _).trans ?_
    rw [hC, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h6 : x * exp s ≤ exp 1 * x := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hs.2.trans hS1)) hx
    have h7 := (h1 (k + 1) (x * exp s) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (wt_mono (by positivity) h6) (hD _))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
  have h6 : ∀ s ∈ Icc (-S) S, Gp P (x * exp s) ≤ Gp P x + S * (C * wt (exp 1 * x)) := fun s hs => by
    have h7 := (convex_Icc (-S) S).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => Gp P (x * exp s)) (fun s _ => (h4 s).hasDerivWithinAt) h5
      (show (0 : ℝ) ∈ Icc (-S) S from ⟨by linarith, hS.le⟩) hs
    simp only [exp_zero, mul_one, sub_zero, Real.norm_eq_abs] at h7
    have h8 : |s| ≤ S := abs_le.mpr hs
    have h9 : 0 ≤ C * wt (exp 1 * x) := (norm_nonneg _).trans (h5 s hs)
    have h10 := mul_le_mul_of_nonneg_left h8 h9
    linarith [le_abs_self (Gp P (x * exp s) - Gp P x)]
  rw [h3, Xs, ← intervalIntegral.integral_mul_const]
  refine integral_mono_on (by linarith) ?_ ?_ fun s hs =>
    mul_le_mul_of_nonneg_left (h6 s hs) (chi_nonneg hs)
  · exact ((chi_cont S 0).mul (continuous_iff_continuousAt.mpr fun s =>
      (h4 s).continuousAt)).intervalIntegrable _ _
  · exact ((chi_cont S 0).mul continuous_const).intervalIntegrable _ _

end

end BeatLieb.V2
