module

public import BeatLieb.V2.OneC

/-!
# Soundness of the checker for the inequality of one variable
-/

@[expose] public section

namespace BeatLieb.V2

open Real Filter Topology Set

noncomputable section

variable {X : List (At × ℚ)} {n : ℕ}

theorem sum_abs_le {β : Type*} {l : List β} {f g : β → ℝ} (h : ∀ x ∈ l, |f x| ≤ g x) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx])))

theorem sum_le' {β : Type*} {l : List β} {f g : β → ℝ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem okC_ok {N : ℕ} {x : At × ℚ} (h : okC N x = true) : x.1.ok N = true := by
  simp only [okC, Bool.and_eq_true] at h
  exact h.1.1

theorem cf_eq (Y : List At) (m : ℚ) {j : ℕ} (hj : j ≠ 0) :
    ((cf Y m j : ℚ) : ℝ) = Hj Y j m / j.factorial := by
  rw [cf, Hj, Rat.cast_div, sum_cast, Rat.cast_natCast]
  congr 2
  exact List.map_congr_left fun x _ => x.v_eq hj m

theorem lo_sum_le (hX : ∀ x ∈ X, okC (n + 4) x = true) {m : ℚ} (hm : 0 < m) :
    ((((X.map Prod.fst).map fun x => x.lo m).sum : ℚ) : ℝ) ≤ Hj (X.map Prod.fst) 0 m := by
  rw [sum_cast, Hj]
  refine sum_le' fun x hx => x.lo_le ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := At.ok_pos (okC_ok (hX y hy))
  have h1 : 0 < y.1.a := by exact_mod_cast this
  positivity

theorem rem_le (hX : ∀ x ∈ X, okC (n + 4) x = true) {m d : ℚ} (hm : 0 < m) (hd : d < 1) {s : ℝ}
    (hs : |s| ≤ d) : |Hj (X.map Prod.fst) (n + 4) (m * exp s)|
      ≤ (((X.map fun x => x.1.r x.2 (m / (1 - d))).sum : ℚ) : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < 1 - d := by have : (d : ℝ) < 1 := by exact_mod_cast hd
                                   linarith
  rw [sum_cast, Hj, List.map_map]
  refine sum_abs_le fun x hx => At.r_le (hX x hx) (by omega) (by positivity) ?_
  push_cast
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hm'.le
  have h1 : exp s ≤ exp d := exp_le_exp.mpr ((le_abs_self s).trans hs)
  have h2 : 1 - (d : ℝ) ≤ exp (-d) := by have := add_one_le_exp (-(d : ℝ)); linarith
  refine h1.trans ?_
  rw [← inv_inv (exp (d : ℝ)), ← exp_neg]
  exact inv_anti₀ hd' h2

theorem quad_nonneg {b g₁ g₂ s : ℝ} (hb : 0 ≤ b) (h2 : 0 ≤ g₂) (h : g₁ * g₁ ≤ 4 * g₂ * b) :
    0 ≤ b + g₁ * s + g₂ * s ^ 2 := by
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3] at h ⊢
    have : g₁ = 0 := by
      have : g₁ * g₁ ≤ 0 := by linarith
      exact mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg _))
    rw [this]; linarith
  · have h4 : 0 ≤ 4 * g₂ * (b + g₁ * s + g₂ * s ^ 2) := by
      nlinarith [sq_nonneg (g₁ + 2 * g₂ * s)]
    exact nonneg_of_mul_nonneg_right h4 (by positivity)

theorem cet_sound (hX : ∀ x ∈ X, okC (n + 4) x = true) {need l m d : ℚ}
    (h : cet X n need l m d = true) {μ : ℝ} (h1 : (l : ℝ) ≤ μ) (h2 : μ ≤ m * (1 + d)) :
    (need : ℝ) ≤ Hj (X.map Prod.fst) 0 μ := by
  simp only [cet, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hm⟩, hd⟩, hd1⟩, hml⟩, h⟩ := h
  set Y := X.map Prod.fst with hY
  set g := cf Y m with hg
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hml' : (m : ℝ) ≤ l * (1 + d) := by exact_mod_cast hml
  have hμ : 0 < μ := hl'.trans_le h1
  -- the logarithmic variable
  set s := log (μ / m) with hs
  have hes : exp s = μ / m := exp_log (by positivity)
  have hms : m * exp s = μ := by rw [hes]; field_simp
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
  -- Taylor
  set K : ℚ := (X.map fun x => x.1.r x.2 (m / (1 - d))).sum with hK
  have hT := tay (N := n + 3) (f := fun j s => Hj Y j (m * exp s)) (K := K) (δ := d)
    (fun j hj s => Hj_deriv (N := n + 4) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact okC_ok (hX y hy)) hm'.le (by omega) s) (fun s hs => rem_le hX hm hd1 hs) hsd
  simp only [exp_zero, mul_one, hms] at hT
  have hK0 : (0 : ℝ) ≤ K := (abs_nonneg _).trans (rem_le hX hm hd1 hsd)
  have hc0 := lo_sum_le hX hm
  have hg' : ∀ j, j ≠ 0 → Hj Y j m * s ^ j / j.factorial = g j * s ^ j := fun j hj => by
    rw [hg, cf_eq Y m hj]; ring
  have hf : (0 : ℝ) < ((n + 3).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  split_ifs at h with hcase
  · -- one-sided
    obtain ⟨h3, h4⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
    have h3' : (need : ℝ) ≤ _ := (Rat.cast_le (K := ℝ)).mpr h3
    have h4' := (Rat.cast_le (K := ℝ)).mpr h4
    have hs0 : 0 ≤ s := by
      rw [hs]; refine log_nonneg ((one_le_div hm').mpr ?_)
      exact le_trans (by exact_mod_cast hcase) h1
    have hsd' : s ≤ d := (le_abs_self s).trans hsd
    have h5 : ∑ j ∈ Finset.range (n + 3 + 1), Hj Y j m * s ^ j / j.factorial
        = Hj Y 0 m + g 1 * s + s ^ 2 * ∑ i ∈ Finset.range (n + 2), (g (2 + i) : ℝ) * s ^ i := by
      rw [show n + 3 + 1 = 2 + (n + 2) by ring, Finset.sum_range_add, Finset.sum_range_succ,
        Finset.sum_range_one, hg' 1 one_ne_zero, Finset.mul_sum]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun i _ => by rw [hg' _ (by omega)]; ring
    have h6 := hsm_le g hsd (n + 2) 2
    have h6' : (0 : ℝ) ≤ hsm g d (n + 2) 2 := (abs_nonneg _).trans h6
    have h7 := (abs_le.mp h6).1
    rw [h5, abs_of_nonneg hs0] at hT
    have h8 := (abs_le.mp hT).1
    have h9 : K * s ^ (n + 3 + 1) / ((n + 3).factorial : ℕ)
        ≤ s * (K * d ^ (n + 4) / ((n + 3).factorial : ℕ) / d) := by
      have e1 : s * (K * (d : ℝ) ^ (n + 4) / ((n + 3).factorial : ℕ) / d)
          = K * (s * d ^ (n + 3)) / ((n + 3).factorial : ℕ) := by
        rw [pow_succ (d : ℝ) (n + 3)]; field_simp
      rw [e1, pow_succ' s (n + 3)]
      gcongr
    have h10 : -(s * (d * hsm g d (n + 2) 2))
        ≤ s ^ 2 * ∑ i ∈ Finset.range (n + 2), (g (2 + i) : ℝ) * s ^ i := by
      have h11 := mul_le_mul_of_nonneg_left h7 (sq_nonneg s)
      have h12 : s ^ 2 * (hsm g d (n + 2) 2 : ℝ) ≤ s * (d * hsm g d (n + 2) 2) := by
        rw [pow_two, mul_assoc]; gcongr
      linarith
    have h13 := mul_le_mul_of_nonneg_left h4' hs0
    simp only [rmd, ← hK, show n + 4 - 1 = n + 3 by omega] at h13
    push_cast at h13 h3'
    push_cast at hc0
    nlinarith
  · -- two-sided
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, h⟩ := h
    set b : ℚ := (Y.map fun x => x.lo m).sum - need - d ^ 3 * hsm g d (n + 1) 3 - rmd X (n + 4) m d
      with hbd
    have h5 : ∑ j ∈ Finset.range (n + 3 + 1), Hj Y j m * s ^ j / j.factorial
        = Hj Y 0 m + g 1 * s + g 2 * s ^ 2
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
    have h8 : K * |s| ^ (n + 3 + 1) / ((n + 3).factorial : ℕ) ≤ (rmd X (n + 4) m d : ℚ) := by
      simp only [rmd, ← hK, show n + 4 - 1 = n + 3 by omega]
      push_cast
      gcongr
    rw [h5] at hT
    have h9 := (abs_le.mp (hT.trans h8)).1
    have h10 := (abs_le.mp h7).1
    have hbr : (b : ℝ) = (((Y.map fun x => x.lo m).sum : ℚ) : ℝ) - need
        - d ^ 3 * hsm g d (n + 1) 3 - (rmd X (n + 4) m d : ℚ) := by rw [hbd]; push_cast; rfl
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

theorem cov_sound (hX : ∀ x ∈ X, okC (n + 4) x = true) {need : ℚ} {cs : List (ℚ × ℚ)} {l h : ℚ}
    (hc : cov X n need l cs h = true) {μ : ℝ} (h1 : (l : ℝ) < μ) (h2 : μ ≤ h) :
    (need : ℝ) ≤ Hj (X.map Prod.fst) 0 μ := by
  induction cs generalizing l with
  | nil =>
    simp only [cov, decide_eq_true_eq] at hc
    have : (h : ℝ) ≤ l := by exact_mod_cast hc
    linarith
  | cons c cs ih =>
    obtain ⟨m, d⟩ := c
    simp only [cov, Bool.and_eq_true] at hc
    rcases le_or_gt μ (m * (1 + d)) with h3 | h3
    · exact cet_sound hX hc.1 h1.le h3
    · exact ih hc.2 (by push_cast; exact h3)

end

end BeatLieb.V2
