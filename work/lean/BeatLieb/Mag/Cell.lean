module

public import BeatLieb.V2.OneS
public import BeatLieb.Mag.Fs

/-!
# The inequality of one variable with an exponential target

`f_σ(μ) = exp (σ (1 - 1/μ)) ≤ H(μ)` is proved on small intervals with Taylor's formula in `s = log (μ/m)`.
With `y = σ/m` and `e ≥ f_σ(m)` one has `f_σ(m e^s) ≤ e exp (y - y e^(-s))`, and the derivatives of the
right side are `e T_j(Y) exp (y - Y)` with `Y = y e^(-s)` and polynomials `T_j`. For small `μ` the target is
replaced by a constant. The file does not depend on the dimension: `H` is given by rational data (`Tdat`).
-/

@[expose] public section

namespace BeatLieb.Mag

open Real Filter Topology Set
open BeatLieb.V2 (pv ad dv pv_ad pv_neg pv_dv pvQ av hsm pvQ_cast av_nonneg av_le lgLU lgLU_sound hsm_le
  quad_nonneg tay)

/-! ### The computations -/

/-- the test at one centre `m` for a function of `s = log (μ/m)`: `c0` is a lower bound for the value at `m`,
`g j` the `j`-th Taylor coefficient, `K` the bound for the remainder of degree `n + 4` -/
def cell (n : ℕ) (c0 K l m d : ℚ) (g : ℕ → ℚ) : Bool :=
  decide (0 < l) && decide (0 < m) && decide (0 < d) && decide (d < 1) && decide (m ≤ l * (1 + d)) &&
  if m ≤ l then
    decide (0 ≤ c0) && decide (d * hsm g d (n + 2) 2 + K / d ≤ g 1)
  else
    let b := c0 - d ^ 3 * hsm g d (n + 1) 3 - K
    decide (0 ≤ b) && (decide (0 ≤ g 2) && decide (g 1 * g 1 ≤ 4 * g 2 * b)
      || decide (|g 1| * d + |g 2| * d ^ 2 ≤ b))

/-- `T_(j+1) = Y (T_j - T_j')` -/
def tl : ℕ → List ℤ
  | 0 => [1]
  | j + 1 => 0 :: ad (tl j) ((dv (tl j)).map fun a => -a)

/-- a test for `exp x ≤ e` -/
def exle (x e : ℚ) : Bool :=
  decide (0 < e) && if 1 ≤ e then decide (x ≤ (lgLU (e - 1)).1) else decide (x ≤ -(lgLU (1 / e - 1)).2)

/-- upper bound for `exp x`, `0 ≤ x < 4` -/
def exU (x : ℚ) : ℚ := (1 / (1 - x / 4)) ^ 4

/-- One centre. `(true, m, d, e)`: the exponential is part of the Taylor polynomial, `e ≥ f_σ(m)`.
`(false, m, d, e)`: the target is replaced by `e ≥ f_σ(m (1 + d))`. -/
def cex (σ : ℚ) (n : ℕ) (c0 B : ℚ) (g : ℕ → ℚ) (l : ℚ) : Bool × ℚ × ℚ × ℚ → Bool
  | (true, m, d, e) => exle (σ - σ / m) e && decide (σ / m * d < 4) &&
      cell n (c0 - e) ((B + e * (av (tl (n + 4)) (σ / m / (1 - d)) * exU (σ / m * d))) * d ^ (n + 4)
        / (n + 3).factorial) l m d fun j => g j - e * pvQ (tl j) (σ / m) / j.factorial
  | (false, m, d, e) => exle (σ - σ / (m * (1 + d))) e &&
      cell n (c0 - e) (B * d ^ (n + 4) / (n + 3).factorial) l m d g

/-- a chain of centres covers `(l, h]` -/
def cox (σ : ℚ) (n : ℕ) (c0 : ℚ → ℚ) (B : ℚ → ℚ → ℚ) (g : ℚ → ℕ → ℚ) :
    ℚ → List (Bool × ℚ × ℚ × ℚ) → ℚ → Bool
  | l, [], h => decide (h ≤ l)
  | l, x :: cs, h => cex σ n (c0 x.2.1) (B x.2.1 x.2.2.1) (g x.2.1) l x &&
      cox σ n c0 B g (x.2.1 * (1 + x.2.2.1)) cs h

/-- the test for the lower end: `μ^k S ≤ H'` on `(0, r]`, `e^σ ≤ e` -/
def lox (σ e : ℚ) (k : ℕ) (S r : ℚ) : Bool :=
  exle σ e && decide (0 < r) && decide (e * (2 * k).factorial * k * r ^ k ≤ S * σ ^ (2 * k))

/-- the test for the upper end: `μ U ≤ H'` on `[r, ∞)`, `e^σ ≤ e` -/
def upx (σ e U r : ℚ) : Bool := exle σ e && decide (0 < r) && decide (σ * e ≤ U * (r * r))

/-! ### Soundness -/

noncomputable section

theorem cell_pos {n : ℕ} {c0 K l m d : ℚ} {g : ℕ → ℚ} (h : cell n c0 K l m d g = true) :
    0 < l ∧ 0 < m ∧ 0 < d ∧ d < 1 := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem cell_sound {n : ℕ} {c0 B l m d : ℚ} {g : ℕ → ℚ}
    (h : cell n c0 (B * d ^ (n + 4) / (n + 3).factorial) l m d g = true)
    {f : ℕ → ℝ → ℝ} (hf : ∀ j < n + 4, ∀ s, HasDerivAt (f j) (f (j + 1) s) s)
    (hc0 : (c0 : ℝ) ≤ f 0 0) (hg : ∀ j, j ≠ 0 → (g j : ℝ) = f j 0 / j.factorial)
    (hB : ∀ s : ℝ, |s| ≤ d → |f (n + 4) s| ≤ B) {μ : ℝ} (h1 : (l : ℝ) ≤ μ) (h2 : μ ≤ m * (1 + d)) :
    0 ≤ f 0 (log (μ / m)) := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hm⟩, hd⟩, hd1⟩, hml⟩, h⟩ := h
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hml' : (m : ℝ) ≤ l * (1 + d) := by exact_mod_cast hml
  have hμ : 0 < μ := hl'.trans_le h1
  set s := log (μ / m) with hs
  have hsd : |s| ≤ d := by
    have h3 : 1 + (d : ℝ) ≤ exp d := by have := add_one_le_exp (d : ℝ); linarith
    rw [abs_le]
    constructor
    · rw [neg_le, hs, ← log_inv, log_le_iff_le_exp (by positivity), inv_div]
      refine le_trans ?_ h3
      rw [div_le_iff₀ hμ]
      calc (m : ℝ) ≤ l * (1 + d) := hml'
        _ ≤ (1 + d) * μ := by rw [mul_comm]; gcongr
    · rw [hs, log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ h3
      rw [div_le_iff₀ hm']; linarith
  have hT := tay (N := n + 3) (f := f) (K := B) (δ := d) (fun j hj s => hf j (by omega) s) hB hsd
  have hB0 : (0 : ℝ) ≤ B := (abs_nonneg _).trans (hB s hsd)
  have hg' : ∀ j, j ≠ 0 → f j 0 * s ^ j / j.factorial = g j * s ^ j := fun j hj => by
    rw [hg j hj]; ring
  have hF : (0 : ℝ) < ((n + 3).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  split_ifs at h with hcase
  · -- one-sided
    obtain ⟨h3, h4⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
    have h3' : (0 : ℝ) ≤ c0 := by exact_mod_cast h3
    have h4' := (Rat.cast_le (K := ℝ)).mpr h4
    have hs0 : 0 ≤ s := by
      rw [hs]; refine log_nonneg ((one_le_div hm').mpr ?_)
      exact le_trans (by exact_mod_cast hcase) h1
    have hsd' : s ≤ d := (le_abs_self s).trans hsd
    have h5 : ∑ j ∈ Finset.range (n + 3 + 1), f j 0 * s ^ j / j.factorial
        = f 0 0 + g 1 * s + s ^ 2 * ∑ i ∈ Finset.range (n + 2), (g (2 + i) : ℝ) * s ^ i := by
      rw [show n + 3 + 1 = 2 + (n + 2) by ring, Finset.sum_range_add, Finset.sum_range_succ,
        Finset.sum_range_one, hg' 1 one_ne_zero, Finset.mul_sum]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun i _ => by rw [hg' _ (by omega)]; ring
    have h6 := hsm_le g hsd (n + 2) 2
    have h7 := (abs_le.mp h6).1
    rw [h5, abs_of_nonneg hs0] at hT
    have h8 := (abs_le.mp hT).1
    have h9 : B * s ^ (n + 3 + 1) / ((n + 3).factorial : ℕ)
        ≤ s * (B * d ^ (n + 4) / ((n + 3).factorial : ℕ) / d) := by
      have e1 : s * (B * (d : ℝ) ^ (n + 4) / ((n + 3).factorial : ℕ) / d)
          = B * (s * d ^ (n + 3)) / ((n + 3).factorial : ℕ) := by
        rw [pow_succ (d : ℝ) (n + 3)]; field_simp
      rw [e1, pow_succ' s (n + 3)]
      gcongr
    have h6' : (0 : ℝ) ≤ hsm g d (n + 2) 2 := (abs_nonneg _).trans h6
    have h10 : -(s * (d * hsm g d (n + 2) 2))
        ≤ s ^ 2 * ∑ i ∈ Finset.range (n + 2), (g (2 + i) : ℝ) * s ^ i := by
      have h11 := mul_le_mul_of_nonneg_left h7 (sq_nonneg s)
      have h12 : s ^ 2 * (hsm g d (n + 2) 2 : ℝ) ≤ s * (d * hsm g d (n + 2) 2) := by
        rw [pow_two, mul_assoc]; gcongr
      linarith
    have h13 := mul_le_mul_of_nonneg_left h4' hs0
    push_cast at h13
    nlinarith
  · -- two-sided
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, h⟩ := h
    set b : ℚ := c0 - d ^ 3 * hsm g d (n + 1) 3 - B * d ^ (n + 4) / (n + 3).factorial with hbd
    have h5 : ∑ j ∈ Finset.range (n + 3 + 1), f j 0 * s ^ j / j.factorial
        = f 0 0 + g 1 * s + g 2 * s ^ 2
          + s ^ 3 * ∑ i ∈ Finset.range (n + 1), (g (3 + i) : ℝ) * s ^ i := by
      rw [show n + 3 + 1 = 3 + (n + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, hg' 1 one_ne_zero, hg' 2 two_ne_zero,
        Finset.mul_sum]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun i _ => by rw [hg' _ (by omega)]; ring
    have h6 := hsm_le g hsd (n + 1) 3
    have h7 : |s ^ 3 * ∑ i ∈ Finset.range (n + 1), (g (3 + i) : ℝ) * s ^ i|
        ≤ d ^ 3 * hsm g d (n + 1) 3 := by
      rw [abs_mul, abs_pow]
      gcongr
    have h8 : B * |s| ^ (n + 3 + 1) / ((n + 3).factorial : ℕ)
        ≤ B * d ^ (n + 4) / ((n + 3).factorial : ℕ) := by
      gcongr
    rw [h5] at hT
    have h9 := (abs_le.mp (hT.trans h8)).1
    have h10 := (abs_le.mp h7).1
    have hbr : (b : ℝ) = c0 - d ^ 3 * hsm g d (n + 1) 3
        - B * d ^ (n + 4) / ((n + 3).factorial : ℕ) := by rw [hbd]; push_cast; rfl
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have h11 : 0 ≤ (b : ℝ) + g 1 * s + g 2 * s ^ 2 := by
      rcases h with ⟨h12, h13⟩ | h12
      · exact quad_nonneg hb' (by exact_mod_cast h12) (by exact_mod_cast h13)
      · have h12' : |(g 1 : ℝ)| * d + |(g 2 : ℝ)| * d ^ 2 ≤ b := by exact_mod_cast h12
        have h13 : |(g 1 : ℝ) * s + g 2 * s ^ 2| ≤ |(g 1 : ℝ)| * d + |(g 2 : ℝ)| * d ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_pow]
          gcongr
        have := (abs_le.mp (h13.trans h12')).1
        linarith
    linarith

/-! ### The exponential -/

theorem exle_sound {x e : ℚ} (h : exle x e = true) : exp (x : ℝ) ≤ e := by
  simp only [exle, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, h⟩ := h
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [← le_log_iff_exp_le he']
  split_ifs at h with h1
  · have h2 := (lgLU_sound (x := e - 1) (by linarith)).1
    have h3 : (x : ℝ) ≤ ((lgLU (e - 1)).1 : ℚ) := by exact_mod_cast (of_decide_eq_true h)
    have h4 : 1 + ((e - 1 : ℚ) : ℝ) = e := by push_cast; ring
    rw [h4] at h2
    exact h3.trans h2
  · have h5 : 0 ≤ 1 / e - 1 := by
      rw [sub_nonneg, le_div_iff₀ he]; linarith
    have h2 := (lgLU_sound h5).2
    have h3 : (x : ℝ) ≤ -((lgLU (1 / e - 1)).2 : ℚ) := by exact_mod_cast (of_decide_eq_true h)
    have h4 : 1 + ((1 / e - 1 : ℚ) : ℝ) = (e : ℝ)⁻¹ := by push_cast; ring
    rw [h4, log_inv] at h2
    linarith

theorem exU_le {x : ℝ} {q : ℚ} (h0 : x ≤ q) (h4 : q < 4) : exp x ≤ exU q := by
  have h4' : (q : ℝ) < 4 := by exact_mod_cast h4
  have h1 : exp ((q : ℝ) / 4) ≤ 1 / (1 - q / 4) := by
    have h2 := add_one_le_exp (-((q : ℝ) / 4))
    rw [le_div_iff₀ (by linarith)]
    calc exp ((q : ℝ) / 4) * (1 - q / 4) ≤ exp ((q : ℝ) / 4) * exp (-((q : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc exp x ≤ exp q := exp_le_exp.2 h0
    _ = exp ((q : ℝ) / 4) ^ 4 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    _ ≤ (1 / (1 - (q : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (exp_pos _).le h1 4
    _ = _ := by rw [exU]; push_cast; ring

/-- `e T_j(Y) exp (y - Y)` with `Y = y e^(-s)` -/
def xe (e y : ℝ) (j : ℕ) (s : ℝ) : ℝ := e * (pv (tl j) (y * exp (-s)) * exp (y - y * exp (-s)))

theorem xe_deriv (e y : ℝ) (j : ℕ) (s : ℝ) : HasDerivAt (xe e y j) (xe e y (j + 1) s) s := by
  have h1 : HasDerivAt (fun s => y * exp (-s)) (-(y * exp (-s))) s := by
    have := ((hasDerivAt_neg s).exp).const_mul y
    exact this.congr_deriv (by ring)
  have h2 := (pv_dv (tl j) (y * exp (-s))).comp s h1
  have h3 := (h1.const_sub y).exp
  refine ((h2.mul h3).const_mul e).congr_deriv ?_
  rw [xe, tl, pv, pv_ad, pv_neg]
  simp only [Function.comp_apply]
  push_cast
  ring

theorem xe_zero (e y : ℝ) (j : ℕ) : xe e y j 0 = e * pv (tl j) y := by
  rw [xe, neg_zero, exp_zero, mul_one, sub_self, exp_zero, mul_one]

theorem xe_bdd {e y d : ℚ} (he : 0 ≤ e) (hy : 0 ≤ y) (hd1 : d < 1) (h4 : y * d < 4) (j : ℕ)
    {s : ℝ} (hs : |s| ≤ d) : |xe e y j s| ≤ (e * (av (tl j) (y / (1 - d)) * exU (y * d)) : ℚ) := by
  have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have hd' : (0 : ℝ) < 1 - d := by
    have : (d : ℝ) < 1 := by exact_mod_cast hd1
    linarith
  have h0 : exp (-s) ≤ 1 / (1 - (d : ℝ)) := by
    have h1 : exp (-s) ≤ exp d := exp_le_exp.mpr ((neg_le_abs s).trans hs)
    have h2 : 1 - (d : ℝ) ≤ exp (-d) := by have := add_one_le_exp (-(d : ℝ)); linarith
    refine h1.trans ?_
    rw [one_div, ← inv_inv (exp (d : ℝ)), ← exp_neg]
    exact inv_anti₀ hd' h2
  have h1 : |y * exp (-s)| ≤ ((y / (1 - d) : ℚ) : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg hy' (exp_pos _).le)]
    push_cast
    calc (y : ℝ) * exp (-s) ≤ y * (1 / (1 - (d : ℝ))) := mul_le_mul_of_nonneg_left h0 hy'
      _ = _ := by ring
  have h2 := av_le (tl j) h1
  have h3 : y - y * exp (-s) ≤ ((y * d : ℚ) : ℝ) := by
    have h5 := add_one_le_exp (-s)
    have h6 : 1 - exp (-s) ≤ d := by linarith [(le_abs_self s).trans hs]
    have h7 := mul_le_mul_of_nonneg_left h6 hy'
    push_cast
    linarith
  have h4' := exU_le h3 h4
  rw [xe, abs_mul, abs_mul, abs_of_nonneg he', abs_of_pos (exp_pos _)]
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h4' (exp_pos _).le ((abs_nonneg _).trans h2)) he'

theorem fs_pos {σ μ : ℝ} (hμ : 0 < μ) : fs σ μ = exp (σ * (1 - 1 / μ)) := by rw [fs, ite_eq_left hμ]

theorem fs_mono {σ : ℝ} (hσ : 0 ≤ σ) {μ ν : ℝ} (hμ : 0 < μ) (h : μ ≤ ν) : fs σ μ ≤ fs σ ν := by
  rw [fs_pos hμ, fs_pos (hμ.trans_le h)]
  refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hσ)
  have := one_div_le_one_div_of_le hμ h
  linarith

/-! ### The chain -/

/-- the rational data `c0, B, g` describe the function `H 0` and its derivatives `H j` in `log μ` -/
structure Tdat (n : ℕ) (H : ℕ → ℝ → ℝ) (c0 : ℚ → ℚ) (B : ℚ → ℚ → ℚ) (g : ℚ → ℕ → ℚ) : Prop where
  der : ∀ {m : ℝ}, 0 ≤ m → ∀ {j : ℕ}, j < n + 4 → ∀ s : ℝ,
    HasDerivAt (fun s => H j (m * exp s)) (H (j + 1) (m * exp s)) s
  low : ∀ {m : ℚ}, 0 < m → (c0 m : ℝ) ≤ H 0 m
  cf : ∀ (m : ℚ) {j : ℕ}, j ≠ 0 → (g m j : ℝ) = H j m / j.factorial
  rem : ∀ {m d : ℚ}, 0 < m → d < 1 → ∀ {s : ℝ}, |s| ≤ d → |H (n + 4) (m * exp s)| ≤ B m d

variable {σ : ℚ} {n : ℕ} {H : ℕ → ℝ → ℝ} {c0 : ℚ → ℚ} {B : ℚ → ℚ → ℚ} {g : ℚ → ℕ → ℚ}

theorem cex_sound (hσ : 0 < σ) (D : Tdat n H c0 B g) {l : ℚ} {x : Bool × ℚ × ℚ × ℚ}
    (h : cex σ n (c0 x.2.1) (B x.2.1 x.2.2.1) (g x.2.1) l x = true) {μ : ℝ} (h1 : (l : ℝ) ≤ μ)
    (h2 : μ ≤ x.2.1 * (1 + x.2.2.1)) : fs σ μ ≤ H 0 μ := by
  obtain ⟨b, m, d, e⟩ := x
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  cases b
  · -- the target is replaced by a constant
    simp only [cex, Bool.and_eq_true] at h
    obtain ⟨h3, h4⟩ := h
    have h5 := exle_sound h3
    obtain ⟨hl, hm, hd, hd1⟩ := cell_pos h4
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hμ : 0 < μ := hl'.trans_le h1
    simp only at h2
    have h6 := cell_sound (f := fun j s => H j (m * exp s) - if j = 0 then (e : ℝ) else 0) h4
      (fun j hj s => by
        have h7 := D.der hm'.le hj s
        simp only [Nat.succ_ne_zero, ite_false, sub_zero]
        exact h7.sub_const _)
      (by simpa using D.low hm)
      (fun j hj => by simp [hj, D.cf m hj])
      (fun s hs => by simpa using D.rem hm hd1 hs) h1 h2
    have h7 : m * exp (log (μ / m)) = μ := by rw [exp_log (by positivity)]; field_simp
    simp only [h7, ite_true] at h6
    have h8 : fs σ μ ≤ e := by
      refine (fs_mono hσ'.le hμ h2).trans ?_
      rw [fs_pos (hμ.trans_le h2)]
      refine le_trans (le_of_eq ?_) h5
      congr 1; push_cast; ring
    linarith
  · -- the exponential is part of the Taylor polynomial
    simp only [cex, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h3, hyd⟩, h4⟩ := h
    have h5 := exle_sound h3
    obtain ⟨hl, hm, hd, hd1⟩ := cell_pos h4
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hμ : 0 < μ := hl'.trans_le h1
    have he : 0 ≤ e := by
      have := (exp_pos _).le.trans h5
      exact_mod_cast this
    have hy : 0 ≤ σ / m := div_nonneg hσ.le hm.le
    simp only at h2
    have h6 := cell_sound (f := fun j s => H j (m * exp s) - xe e (σ / m : ℚ) j s) h4
      (fun j hj s => (D.der hm'.le hj s).sub (xe_deriv _ _ j s))
      (by
        have := D.low hm
        simp only [exp_zero, mul_one, xe_zero, tl, pv]
        push_cast
        linarith)
      (fun j hj => by
        have := D.cf m hj
        simp only [exp_zero, mul_one, xe_zero]
        push_cast
        rw [this, pvQ_cast]
        push_cast
        ring)
      (fun s hs => by
        have h7 := D.rem hm hd1 hs
        have h8 := xe_bdd he hy hd1 hyd (n + 4) hs
        refine (abs_sub _ _).trans ?_
        push_cast at h8 ⊢
        linarith) h1 h2
    have h7 : m * exp (log (μ / m)) = μ := by rw [exp_log (by positivity)]; field_simp
    have h8 : exp (-log (μ / m)) = m / μ := by rw [← log_inv, inv_div, exp_log (by positivity)]
    simp only [h7, xe, h8, tl, pv] at h6
    have h9 : ((σ / m : ℚ) : ℝ) * (m / μ) = σ / μ := by push_cast; field_simp
    rw [h9] at h6
    push_cast at h6 h5
    have h10 : fs σ μ ≤ e * exp (σ / m - σ / μ) := by
      rw [fs_pos hμ]
      calc exp (σ * (1 - 1 / μ)) = exp ((σ : ℝ) - σ / m) * exp ((σ : ℝ) / m - σ / μ) := by
            rw [← exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    linarith

theorem cox_sound (hσ : 0 < σ) (D : Tdat n H c0 B g) {cs : List (Bool × ℚ × ℚ × ℚ)} {l h : ℚ}
    (hc : cox σ n c0 B g l cs h = true) {μ : ℝ} (h1 : (l : ℝ) < μ) (h2 : μ ≤ h) : fs σ μ ≤ H 0 μ := by
  induction cs generalizing l with
  | nil =>
    simp only [cox, decide_eq_true_eq] at hc
    have : (h : ℝ) ≤ l := by exact_mod_cast hc
    linarith
  | cons x cs ih =>
    simp only [cox, Bool.and_eq_true] at hc
    rcases le_or_gt μ (x.2.1 * (1 + x.2.2.1)) with h3 | h3
    · exact cex_sound hσ D hc.1 h1.le h3
    · exact ih hc.2 (by push_cast; exact h3)

/-! ### The two ends -/

theorem mono_ends (D : Tdat n H c0 B g) {G G' : ℝ → ℝ} {μ ν : ℝ} (hμ : 0 < μ) (hμν : μ ≤ ν)
    (hG : ∀ s, 0 ≤ s → HasDerivAt (fun s => G (μ * exp s)) (G' (μ * exp s)) s)
    (h : ∀ x, μ ≤ x → x ≤ ν → G' x ≤ H 1 x) : H 0 μ - G μ ≤ H 0 ν - G ν := by
  have hν := hμ.trans_le hμν
  have h1 : ∀ s, 0 ≤ s → HasDerivAt (fun s => H 0 (μ * exp s) - G (μ * exp s))
      (H 1 (μ * exp s) - G' (μ * exp s)) s := fun s hs => (D.der hμ.le (by omega) s).sub (hG s hs)
  have hl : 0 ≤ log (ν / μ) := log_nonneg ((one_le_div hμ).mpr hμν)
  have h2 : MonotoneOn (fun s => H 0 (μ * exp s) - G (μ * exp s)) (Icc 0 (log (ν / μ))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (h1 s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (h1 s (interior_subset hs).1).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(h1 s hs.1.le).deriv, sub_nonneg]
    refine h _ ?_ ?_
    · have := one_le_exp hs.1.le
      nlinarith
    · have h3 := (exp_le_exp.mpr hs.2.le).trans_eq (exp_log (by positivity))
      calc μ * exp s ≤ μ * (ν / μ) := by gcongr
        _ = ν := by field_simp
  have h3 := h2 ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
  simp only [exp_zero, mul_one, exp_log (div_pos hν hμ)] at h3
  rwa [mul_div_cancel₀ _ hμ.ne'] at h3

/-- the lower end -/
theorem lox_sound (hσ : 0 < σ) (D : Tdat n H c0 B g) (h0 : Tendsto (H 0) (𝓝[>] 0) (𝓝 0)) {e S r : ℚ}
    {k : ℕ} (hk : 0 < k) (h : lox σ e k S r = true)
    (h1 : ∀ μ : ℝ, 0 ≤ μ → μ ≤ r → μ ^ k * S ≤ H 1 μ) {μ : ℝ} (hμ : 0 < μ) (hr : μ ≤ r) :
    fs σ μ ≤ H 0 μ := by
  simp only [lox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hr0⟩, h3⟩ := h
  have h2' := exle_sound h2
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- `μ^k S/k ≤ H μ`
  have h4 : μ ^ k * (S / k) ≤ H 0 μ := by
    have h5 : Tendsto (fun x : ℝ => H 0 x - x ^ k * (S / k)) (𝓝[>] 0) (𝓝 (0 - 0 ^ k * (S / k))) := by
      refine h0.sub (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      exact (((continuous_pow k).mul continuous_const).tendsto (0 : ℝ))
    rw [zero_pow hk.ne', zero_mul, sub_zero] at h5
    have h6 : (0 : ℝ) ≤ H 0 μ - μ ^ k * (S / k) := by
      refine le_of_tendsto h5 ?_
      filter_upwards [Ioc_mem_nhdsGT hμ] with x hx
      refine mono_ends D (G := fun x => x ^ k * (S / k)) (G' := fun x => x ^ k * S) hx.1 hx.2
        (fun s _ => ?_) fun y hy1 hy2 => h1 y (hx.1.le.trans hy1) (hy2.trans hr)
      have h7 : HasDerivAt (fun s => x * exp s) (x * exp s) s := (Real.hasDerivAt_exp s).const_mul x
      refine ((h7.pow k).mul_const ((S : ℝ) / k)).congr_deriv ?_
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ (x * exp s) i]
      field_simp
    linarith
  refine le_trans ?_ h4
  -- `e^(-y) ≤ (2k)! / y^(2k)`
  have h8 := pow_div_factorial_le_exp ((σ : ℝ) / μ) (by positivity) (2 * k)
  have h9 : (0 : ℝ) < ((2 * k).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have h10 : fs σ μ = exp σ * (exp (σ / μ))⁻¹ := by
    rw [fs_pos hμ, ← exp_neg, ← exp_add]; congr 1; ring
  have h11 : (exp ((σ : ℝ) / μ))⁻¹ ≤ (2 * k).factorial * μ ^ (2 * k) / σ ^ (2 * k) := by
    refine (inv_anti₀ (by positivity) h8).trans (le_of_eq ?_)
    rw [div_pow]; field_simp
  have h12 : (e * (2 * k).factorial * k * r ^ k : ℝ) ≤ S * σ ^ (2 * k) := by exact_mod_cast h3
  have he : (0 : ℝ) ≤ e := (exp_pos _).le.trans h2'
  have h13 : μ ^ k ≤ (r : ℝ) ^ k := pow_le_pow_left₀ hμ.le hr k
  calc fs σ μ ≤ e * ((2 * k).factorial * μ ^ (2 * k) / σ ^ (2 * k)) := by
        rw [h10]; exact mul_le_mul h2' h11 (by positivity) he
    _ = μ ^ k * ((e * (2 * k).factorial * k * μ ^ k) / (σ ^ (2 * k) * k)) := by
        rw [two_mul k, pow_add μ k k]; field_simp
    _ ≤ μ ^ k * ((S * σ ^ (2 * k)) / (σ ^ (2 * k) * k)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_trans ?_ h12) (by positivity))
          (by positivity)
        exact mul_le_mul_of_nonneg_left h13 (by positivity)
    _ = _ := by field_simp

/-- the upper end -/
theorem upx_sound (hσ : 0 < σ) (D : Tdat n H c0 B g) {e U r : ℚ} (h : upx σ e U r = true)
    (h1 : ∀ μ : ℝ, r ≤ μ → μ * U ≤ H 1 μ) (hr1 : fs σ r ≤ H 0 r) {μ : ℝ} (hr : r ≤ μ) :
    fs σ μ ≤ H 0 μ := by
  simp only [upx, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hr0⟩, h3⟩ := h
  have h2' := exle_sound h2
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have h3' : (σ : ℝ) * e ≤ U * (r * r) := by exact_mod_cast h3
  have he : (0 : ℝ) ≤ e := (exp_pos _).le.trans h2'
  have hU : (0 : ℝ) ≤ U := by
    by_contra h4
    have h5 : (U : ℝ) * (r * r) < 0 := mul_neg_of_neg_of_pos (not_le.1 h4) (by positivity)
    linarith [mul_nonneg hσ'.le he]
  have h4 := mono_ends D (G := fs σ) (G' := fun x => σ / x * fs σ x) hr0' hr (fun s _ => ?_)
    fun x hx1 hx2 => ?_
  · linarith
  · have h5 : ∀ s : ℝ, fs σ (r * exp s) = exp ((σ : ℝ) * (1 - (r : ℝ)⁻¹ * exp (-s))) := fun s => by
      rw [fs_pos (by positivity)]; congr 3
      rw [exp_neg]; field_simp
    simp only [h5]
    have h6 : HasDerivAt (fun s : ℝ => (σ : ℝ) * (1 - (r : ℝ)⁻¹ * exp (-s)))
        (σ / (r * exp s)) s := by
      have h7 := (((hasDerivAt_neg s).exp.const_mul (r : ℝ)⁻¹).const_sub 1).const_mul (σ : ℝ)
      refine h7.congr_deriv ?_
      rw [exp_neg]; field_simp
    refine h6.exp.congr_deriv ?_
    ring
  · have hx : 0 < x := hr0'.trans_le hx1
    refine le_trans ?_ (h1 x hx1)
    have h5 : fs σ x ≤ e := by
      rw [fs_pos hx]
      refine (exp_le_exp.2 ?_).trans h2'
      have := one_div_pos.2 hx
      nlinarith
    calc (σ : ℝ) / x * fs σ x ≤ σ / x * e := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = σ * e / x := by ring
      _ ≤ x * U := by
          rw [div_le_iff₀ hx]
          have h6 : (r : ℝ) * r ≤ x * x := mul_le_mul hx1 hx1 hr0'.le hx.le
          have h7 := mul_le_mul_of_nonneg_left h6 hU
          linarith

end

end BeatLieb.Mag
