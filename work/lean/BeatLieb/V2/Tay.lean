module

public import BeatLieb.V2.One
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor expansion for sums of functions of one variable

`gF p L x = p ρ(x) + x L(t)/2` with `t = x/(1+x)`. The operator `x d/dx` maps `gF p L` to
`gF 0 (dF p L)`. `Hj X j` is a combination of such functions, `j` times differentiated.
-/

@[expose] public section

namespace BeatLieb.V2

open Real Filter Topology Set

/-- the polynomial of the derivative -/
def dF (p : ℤ) (L : List ℤ) : List ℤ := ad [0, p, -2 * p] (nx L)

/-- remove zeros at the end -/
def trm : List ℤ → List ℤ
  | [] => []
  | a :: l => match trm l with
    | [] => if a = 0 then [] else [a]
    | b :: l' => a :: b :: l'

/-- one summand: multiplier, coupling, coefficient of `ρ`, and the polynomials of the function and of
its derivatives -/
structure At where
  c : ℚ
  a : ℚ
  p : ℤ
  L : List (List ℤ)

/-- the list of polynomials is the list of derivatives -/
def At.ok (N : ℕ) (x : At) : Bool :=
  decide (0 < x.a) && (x.L.getD 1 [] == trm (dF x.p (x.L.getD 0 []))) &&
    (List.range N).all fun j => j == 0 || x.L.getD (j + 1) [] == trm (dF 0 (x.L.getD j []))

noncomputable section

/-- `p ρ(x) + x L(t)/2` -/
def gF (p : ℤ) (L : List ℤ) (x : ℝ) : ℝ := p * rho x + x * pv L (x / (1 + x)) / 2

theorem pv_trm (l : List ℤ) (t : ℝ) : pv (trm l) t = pv l t := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [trm]
    split
    · next h =>
      rw [h] at ih
      simp only [pv] at ih
      split_ifs with h0
      · simp only [pv]; rw [← ih, h0]; simp
      · simp only [pv]; rw [← ih]
    · next b l' h => rw [h] at ih; rw [pv, ih, pv]

theorem gF_trm (p : ℤ) (L : List ℤ) (x : ℝ) : gF p (trm L) x = gF p L x := by
  rw [gF, gF, pv_trm]

theorem pv_dF (p : ℤ) (L : List ℤ) (t : ℝ) : pv (dF p L) t
    = p * (t - 2 * t ^ 2) + (pv L t + t * (1 - t) * pv (dv L) t) := by
  rw [dF, pv_ad, pv_nx]
  simp only [pv]
  push_cast
  ring

theorem gF_deriv {x : ℝ} (hx : 0 ≤ x) (p : ℤ) (L : List ℤ) (s : ℝ) :
    HasDerivAt (fun s => gF p L (x * exp s)) (gF 0 (dF p L) (x * exp s)) s := by
  have h0 : HasDerivAt (fun s => x * exp s) (x * exp s) s := (Real.hasDerivAt_exp s).const_mul x
  have hy : 0 ≤ x * exp s := by positivity
  have h5 := gk_deriv hx 0 s
  set y := x * exp s with hyd
  have h1 : (1 + y) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun s => 1 + x * exp s) y s := h0.const_add 1
  have h4 : HasDerivAt (fun s => x * exp s / (1 + x * exp s)) (y / (1 + y) * (1 - y / (1 + y))) s := by
    refine (h0.div h2 h1).congr_deriv ?_
    field_simp
    ring
  have h3 := ((h0.mul ((pv_dv L (y / (1 + y))).comp s h4)).div_const 2)
  refine ((h5.const_mul (p : ℝ)).add h3).congr_deriv ?_
  simp only [gF, pv_dF, gk, ql, pv, Function.comp_apply]
  push_cast
  ring

/-- the `j`-th derivative of one summand -/
def At.f (x : At) (j : ℕ) (μ : ℝ) : ℝ :=
  x.c * gF (if j = 0 then x.p else 0) (x.L.getD j []) (x.a * μ)

/-- the `j`-th derivative of the sum -/
def Hj (X : List At) (j : ℕ) (μ : ℝ) : ℝ := (X.map fun x => x.f j μ).sum

theorem At.ok_pos {N : ℕ} {x : At} (h : x.ok N = true) : (0 : ℝ) < x.a := by
  simp only [At.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.1.1

theorem At.f_deriv {N : ℕ} {x : At} (h : x.ok N = true) {m : ℝ} (hm : 0 ≤ m) {j : ℕ} (hj : j < N)
    (s : ℝ) : HasDerivAt (fun s => x.f j (m * exp s)) (x.f (j + 1) (m * exp s)) s := by
  have ha := At.ok_pos h
  simp only [At.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  have h1 := gF_deriv (mul_nonneg ha.le hm) (if j = 0 then x.p else 0) (x.L.getD j []) s
  have h2 : x.L.getD (j + 1) [] = trm (dF (if j = 0 then x.p else 0) (x.L.getD j [])) := by
    rcases Nat.eq_zero_or_pos j with rfl | h3
    · simpa using h.1.2
    · have h4 := (h.2 j hj).resolve_left h3.ne'
      rwa [ite_eq_right h3.ne']
  simp only [At.f, h2, gF_trm, ite_eq_right (Nat.succ_ne_zero j), ← mul_assoc]
  exact h1.const_mul _

theorem Hj_deriv {N : ℕ} {X : List At} (hX : ∀ x ∈ X, x.ok N = true) {m : ℝ} (hm : 0 ≤ m) {j : ℕ}
    (hj : j < N) (s : ℝ) :
    HasDerivAt (fun s => Hj X j (m * exp s)) (Hj X (j + 1) (m * exp s)) s := by
  induction X with
  | nil => exact hasDerivAt_const _ _
  | cons x X ih =>
    exact (At.f_deriv (hX x (by simp)) hm hj s).add (ih fun y hy => hX y (by simp [hy]))

/-! ### Taylor's formula -/

theorem tay_deriv {f : ℕ → ℝ → ℝ} (s : ℝ) (N : ℕ) (hf : ∀ j < N + 1, ∀ s, HasDerivAt (f j) (f (j + 1) s) s)
    (τ : ℝ) : HasDerivAt (fun τ => ∑ j ∈ Finset.range (N + 1), f j (τ * s) * (s * (1 - τ)) ^ j / j.factorial)
      (f (N + 1) (τ * s) * s * (s * (1 - τ)) ^ N / N.factorial) τ := by
  have h0 : ∀ j < N + 1, HasDerivAt (fun τ => f j (τ * s)) (f (j + 1) (τ * s) * s) τ := fun j hj => by
    have h1 : HasDerivAt (fun τ : ℝ => τ * s) s τ := by simpa using (hasDerivAt_id τ).mul_const s
    exact (hf j hj (τ * s)).comp τ h1
  induction N with
  | zero =>
    have := h0 0 (by omega)
    simpa using this
  | succ N ih =>
    simp only [Finset.sum_range_succ _ (N + 1)]
    have h2 : HasDerivAt (fun τ : ℝ => (s * (1 - τ)) ^ (N + 1))
        (((N + 1 : ℕ) : ℝ) * (s * (1 - τ)) ^ N * (s * (0 - 1))) τ :=
      (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).const_mul s).pow (N + 1)
    refine ((ih (fun j hj => hf j (by omega)) fun j hj => h0 j (by omega)).add
      (((h0 (N + 1) (by omega)).mul h2).div_const _)).congr_deriv ?_
    have h3 : ((N.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    have h4 : ((N : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Taylor's formula with a simple bound for the remainder -/
theorem tay {f : ℕ → ℝ → ℝ} {N : ℕ} (hf : ∀ j < N + 1, ∀ s, HasDerivAt (f j) (f (j + 1) s) s)
    {K δ : ℝ} (hK : ∀ s, |s| ≤ δ → |f (N + 1) s| ≤ K) {s : ℝ} (hs : |s| ≤ δ) :
    |f 0 s - ∑ j ∈ Finset.range (N + 1), f j 0 * s ^ j / j.factorial| ≤ K * |s| ^ (N + 1) / N.factorial := by
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (E := ℝ)
    (f := fun τ => ∑ j ∈ Finset.range (N + 1), f j (τ * s) * (s * (1 - τ)) ^ j / j.factorial)
    (C := K * |s| ^ (N + 1) / N.factorial) (fun τ _ => (tay_deriv s N hf τ).hasDerivWithinAt)
    fun τ hτ => by
      have h2 : |τ * s| ≤ δ := by
        rw [abs_mul, abs_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (abs_nonneg s) hτ.2.le).trans hs
      have h3 : |s * (1 - τ)| ≤ |s| := by
        rw [abs_mul, abs_of_nonneg (by linarith [hτ.2] : 0 ≤ 1 - τ)]
        exact mul_le_of_le_one_right (abs_nonneg s) (by linarith [hτ.1])
      have h4 := hK _ h2
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, Nat.abs_cast, pow_succ']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc |f (N + 1) (τ * s)| * |s| * |s * (1 - τ)| ^ N ≤ K * |s| * |s| ^ N := by
            have := (abs_nonneg _).trans h4
            gcongr
        _ = K * (|s| * |s| ^ N) := by ring
  have h5 : ∑ j ∈ Finset.range (N + 1), f j (1 * s) * (s * (1 - 1)) ^ j / j.factorial = f 0 s := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by simp]
    simp
  simp only [h5, zero_mul, sub_zero, mul_one, Real.norm_eq_abs] at h1
  exact h1

end

end BeatLieb.V2
