module

public import BeatLieb.D4.MulOp
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Weights and kernel classes in momentum space

`J` is a set of parameters. The weight is `λ i p = ℓ i + ‖p‖` with `ℓ ≥ 1`. All bounds are uniform in
`i ∈ J`.

* `OD s D`: `‖D i p‖ ≤ C λ(p)^s`
* `OK s k`: `‖k i p q‖ ≤ C_N (1+‖p-q‖)^(-N) λ(q)^s` for every `N`
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory

noncomputable section

/-- a weight `ℓ ≥ 1` on the parameter set -/
structure Wt (J : Type) where
  l : J → ℝ
  one_le : ∀ i, 1 ≤ l i

/-- `(1+‖x‖)^(-5)` -/
def br (x : E4) : ℝ := ((1 + ‖x‖) ^ 5)⁻¹

theorem br_nonneg (x : E4) : 0 ≤ br x := by unfold br; positivity

theorem br_le_one (x : E4) : br x ≤ 1 := by
  unfold br
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  linarith [norm_nonneg x]

theorem br_neg (x : E4) : br (-x) = br x := by unfold br; rw [norm_neg]

theorem br_sub_comm (x y : E4) : br (x - y) = br (y - x) := by rw [← br_neg, neg_sub]

theorem continuous_br : Continuous br := by
  unfold br
  exact Continuous.inv₀ (by fun_prop) fun x => by positivity

theorem integrable_br : Integrable br (volume : Measure E4) := by
  have h := integrable_one_add_norm (E := E4) (μ := volume) (r := 5) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have h1 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  simp only [br]
  rw [Real.rpow_neg h1]
  congr 1
  exact_mod_cast Real.rpow_natCast (1 + ‖x‖) 5

/-- `∫ (1+‖x‖)^(-5) dx` -/
def I5 : ℝ := ∫ x, br x

theorem I5_nonneg : 0 ≤ I5 := integral_nonneg br_nonneg

theorem integrable_br_sub (q : E4) : Integrable (fun r => br (r - q)) (volume : Measure E4) :=
  integrable_br.comp_sub_right q

theorem integral_br_sub (q : E4) : ∫ r, br (r - q) = I5 := integral_sub_right_eq_self br q

/-- `(r,s) ↦ br(r-s) br(s-q)` is integrable -/
theorem integrable_br_br (q : E4) :
    Integrable (fun z : E4 × E4 => br (z.1 - z.2) * br (z.2 - q)) (volume.prod volume) := by
  have h := (integrable_br_sub q).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) integrable_br
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  ring

namespace Wt

variable {J : Type} (w : Wt J)

/-- `λ i p = ℓ i + ‖p‖` -/
def lam (i : J) (p : E4) : ℝ := w.l i + ‖p‖

theorem one_le_lam (i : J) (p : E4) : 1 ≤ w.lam i p := by
  have := w.one_le i; have := norm_nonneg p; unfold lam; linarith

theorem lam_pos (i : J) (p : E4) : 0 < w.lam i p := one_pos.trans_le (w.one_le_lam i p)

theorem l_pos (i : J) : 0 < w.l i := one_pos.trans_le (w.one_le i)

theorem l_le_lam (i : J) (p : E4) : w.l i ≤ w.lam i p := by
  have := norm_nonneg p; unfold lam; linarith

theorem norm_le_lam (i : J) (p : E4) : ‖p‖ ≤ w.lam i p := by
  have := (w.l_pos i).le; unfold lam; linarith

/-- Peetre's inequality -/
theorem lam_le (i : J) (p q : E4) : w.lam i p ≤ w.lam i q * (1 + ‖p - q‖) := by
  have h1 : ‖p‖ ≤ ‖q‖ + ‖p - q‖ := by
    calc ‖p‖ = ‖q + (p - q)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have h2 := w.one_le_lam i q
  have h3 := norm_nonneg (p - q)
  have h4 : w.lam i p ≤ w.lam i q + ‖p - q‖ := by unfold lam; linarith
  nlinarith

theorem zpow_pos (s : ℤ) (i : J) (p : E4) : 0 < w.lam i p ^ s := _root_.zpow_pos (w.lam_pos i p) s

theorem zpow_mono {s t : ℤ} (h : s ≤ t) (i : J) (p : E4) : w.lam i p ^ s ≤ w.lam i p ^ t :=
  zpow_le_zpow_right₀ (w.one_le_lam i p) h

/-- Peetre's inequality for integer powers -/
theorem zpow_le (s : ℤ) (i : J) (p q : E4) :
    w.lam i p ^ s ≤ w.lam i q ^ s * (1 + ‖p - q‖) ^ s.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, Int.natAbs_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (w.lam_pos i p).le (w.lam_le i p q) n
  · rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hp := w.lam_pos i p
    have hq := w.lam_pos i q
    have hc : 0 < 1 + ‖p - q‖ := by positivity
    have h1 : w.lam i q ^ n ≤ w.lam i p ^ n * (1 + ‖p - q‖) ^ n := by
      rw [← mul_pow, norm_sub_rev]
      exact pow_le_pow_left₀ hq.le (w.lam_le i q p) n
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact h1

variable {w}

/-- `‖D i p‖ ≤ C λ(p)^s` -/
def OD (w : Wt J) (s : ℤ) (D : J → E4 → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i p, ‖D i p‖ ≤ C * w.lam i p ^ s

/-- `(1+‖p-q‖)^N ‖k i p q‖ ≤ C_N λ(q)^s` for every `N` -/
def OK (w : Wt J) (s : ℤ) (k : J → E4 → E4 → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i p q, (1 + ‖p - q‖) ^ N * ‖k i p q‖ ≤ C * w.lam i q ^ s

theorem OD.mono {s t : ℤ} {D : J → E4 → ℂ} (h : w.OD s D) (hst : s ≤ t) : w.OD t D := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun i p => (h i p).trans (mul_le_mul_of_nonneg_left (w.zpow_mono hst i p) hC)⟩

theorem OK.mono {s t : ℤ} {k : J → E4 → E4 → ℂ} (h : w.OK s k) (hst : s ≤ t) : w.OK t k := by
  intro N
  obtain ⟨C, hC, h⟩ := h N
  exact ⟨C, hC, fun i p q => (h i p q).trans (mul_le_mul_of_nonneg_left (w.zpow_mono hst i q) hC)⟩

theorem OD.add {s : ℤ} {D E : J → E4 → ℂ} (h : w.OD s D) (h' : w.OD s E) :
    w.OD s fun i p => D i p + E i p := by
  obtain ⟨C, hC, h⟩ := h; obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', add_nonneg hC hC', fun i p => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h i p) (h' i p)

theorem OK.add {s : ℤ} {k k' : J → E4 → E4 → ℂ} (h : w.OK s k) (h' : w.OK s k') :
    w.OK s fun i p q => k i p q + k' i p q := by
  intro N
  obtain ⟨C, hC, h⟩ := h N; obtain ⟨C', hC', h'⟩ := h' N
  refine ⟨C + C', add_nonneg hC hC', fun i p q => ?_⟩
  calc _ ≤ (1 + ‖p - q‖) ^ N * (‖k i p q‖ + ‖k' i p q‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 + ‖p - q‖) ^ N * ‖k i p q‖ + (1 + ‖p - q‖) ^ N * ‖k' i p q‖ := by ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add (h i p q) (h' i p q)

theorem OD.zero (s : ℤ) : w.OD s fun _ _ => 0 := ⟨0, le_rfl, fun i p => by simp⟩
theorem OK.zero (s : ℤ) : w.OK s fun _ _ _ => 0 := fun _ => ⟨0, le_rfl, fun i p q => by simp⟩

theorem OD.mul {s t : ℤ} {D E : J → E4 → ℂ} (h : w.OD s D) (h' : w.OD t E) :
    w.OD (s + t) fun i p => D i p * E i p := by
  obtain ⟨C, hC, h⟩ := h; obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C * C', mul_nonneg hC hC', fun i p => ?_⟩
  rw [norm_mul, zpow_add₀ (w.lam_pos i p).ne']
  calc _ ≤ (C * w.lam i p ^ s) * (C' * w.lam i p ^ t) :=
        mul_le_mul (h i p) (h' i p) (norm_nonneg _) (mul_nonneg hC (w.zpow_pos s i p).le)
    _ = _ := by ring

theorem OK.mulD {s t : ℤ} {k : J → E4 → E4 → ℂ} {D : J → E4 → ℂ} (h : w.OK s k) (h' : w.OD t D) :
    w.OK (s + t) fun i p q => k i p q * D i q := by
  intro N
  obtain ⟨C, hC, h⟩ := h N; obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C * C', mul_nonneg hC hC', fun i p q => ?_⟩
  rw [norm_mul, zpow_add₀ (w.lam_pos i q).ne', ← mul_assoc]
  calc _ ≤ (C * w.lam i q ^ s) * (C' * w.lam i q ^ t) :=
        mul_le_mul (h i p q) (h' i q) (norm_nonneg _) (mul_nonneg hC (w.zpow_pos s i q).le)
    _ = _ := by ring

theorem OK.Dmul {s t : ℤ} {k : J → E4 → E4 → ℂ} {D : J → E4 → ℂ} (h' : w.OD t D) (h : w.OK s k) :
    w.OK (t + s) fun i p q => D i p * k i p q := by
  intro N
  obtain ⟨C, hC, h⟩ := h (N + t.natAbs); obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C' * C, mul_nonneg hC' hC, fun i p q => ?_⟩
  rw [norm_mul, zpow_add₀ (w.lam_pos i q).ne']
  have h1 : ‖D i p‖ ≤ C' * (w.lam i q ^ t * (1 + ‖p - q‖) ^ t.natAbs) :=
    (h' i p).trans (mul_le_mul_of_nonneg_left (w.zpow_le t i p q) hC')
  calc _ ≤ (1 + ‖p - q‖) ^ N * (C' * (w.lam i q ^ t * (1 + ‖p - q‖) ^ t.natAbs) * ‖k i p q‖) := by
        gcongr
    _ = C' * w.lam i q ^ t * ((1 + ‖p - q‖) ^ (N + t.natAbs) * ‖k i p q‖) := by rw [pow_add]; ring
    _ ≤ C' * w.lam i q ^ t * (C * w.lam i q ^ s) :=
        mul_le_mul_of_nonneg_left (h i p q) (mul_nonneg hC' (w.zpow_pos t i q).le)
    _ = _ := by ring

/-- the pointwise bound behind the composition of kernels -/
theorem OK.dom {s t : ℤ} {k k' : J → E4 → E4 → ℂ} (h : w.OK s k) (h' : w.OK t k') (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p q r, (1 + ‖p - q‖) ^ N * ‖k i p r * k' i r q‖
      ≤ C * w.lam i q ^ (s + t) * br (r - q) := by
  obtain ⟨C, hC, h⟩ := h N; obtain ⟨C', hC', h'⟩ := h' (N + s.natAbs + 5)
  refine ⟨C * C', mul_nonneg hC hC', fun i p q r => ?_⟩
  have h1 : 1 + ‖p - q‖ ≤ (1 + ‖p - r‖) * (1 + ‖r - q‖) := by
    have h2 : ‖p - q‖ ≤ ‖p - r‖ + ‖r - q‖ := by
      calc ‖p - q‖ = ‖(p - r) + (r - q)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_nonneg (p - r), norm_nonneg (r - q),
      mul_nonneg (norm_nonneg (p - r)) (norm_nonneg (r - q))]
  have h3 : (1 + ‖p - q‖) ^ N ≤ (1 + ‖p - r‖) ^ N * (1 + ‖r - q‖) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 N
  have h4 : (1 + ‖p - r‖) ^ N * ‖k i p r‖
      ≤ C * (w.lam i q ^ s * (1 + ‖r - q‖) ^ s.natAbs) :=
    (h i p r).trans (mul_le_mul_of_nonneg_left (w.zpow_le s i r q) hC)
  have h5 := h' i r q
  have hpos : 0 < (1 + ‖r - q‖) ^ 5 := by positivity
  rw [br, ← div_eq_mul_inv, le_div_iff₀ hpos, norm_mul, zpow_add₀ (w.lam_pos i q).ne']
  calc (1 + ‖p - q‖) ^ N * (‖k i p r‖ * ‖k' i r q‖) * (1 + ‖r - q‖) ^ 5
      ≤ (1 + ‖p - r‖) ^ N * (1 + ‖r - q‖) ^ N * (‖k i p r‖ * ‖k' i r q‖) * (1 + ‖r - q‖) ^ 5 := by
        gcongr
    _ = ((1 + ‖p - r‖) ^ N * ‖k i p r‖) * ((1 + ‖r - q‖) ^ N * ‖k' i r q‖ * (1 + ‖r - q‖) ^ 5) := by
        ring
    _ ≤ (C * (w.lam i q ^ s * (1 + ‖r - q‖) ^ s.natAbs))
          * ((1 + ‖r - q‖) ^ N * ‖k' i r q‖ * (1 + ‖r - q‖) ^ 5) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = C * w.lam i q ^ s * ((1 + ‖r - q‖) ^ (N + s.natAbs + 5) * ‖k' i r q‖) := by
        rw [pow_add, pow_add]; ring
    _ ≤ C * w.lam i q ^ s * (C' * w.lam i q ^ t) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hC (w.zpow_pos s i q).le)
    _ = _ := by ring

/-- composition of kernels -/
def kmul (k k' : J → E4 → E4 → ℂ) (i : J) (p q : E4) : ℂ := ∫ r, k i p r * k' i r q

theorem OK.kmul {s t : ℤ} {k k' : J → E4 → E4 → ℂ} (h : w.OK s k) (h' : w.OK t k') :
    w.OK (s + t) (kmul k k') := by
  intro N
  obtain ⟨C, hC, hb⟩ := h.dom h' N
  refine ⟨C * I5, mul_nonneg hC I5_nonneg, fun i p q => ?_⟩
  have hpos : 0 < (1 + ‖p - q‖) ^ N := by positivity
  have h1 : ‖∫ r, k i p r * k' i r q‖
      ≤ ∫ r, ((1 + ‖p - q‖) ^ N)⁻¹ * (C * w.lam i q ^ (s + t)) * br (r - q) := by
    refine norm_integral_le_of_norm_le ((integrable_br_sub q).const_mul _)
      (Filter.Eventually.of_forall fun r => ?_)
    rw [mul_assoc, le_inv_mul_iff₀ hpos]
    exact hb i p q r
  rw [integral_const_mul, integral_br_sub] at h1
  calc (1 + ‖p - q‖) ^ N * ‖D4.Wt.kmul k k' i p q‖
      ≤ (1 + ‖p - q‖) ^ N * (((1 + ‖p - q‖) ^ N)⁻¹ * (C * w.lam i q ^ (s + t)) * I5) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = _ := by field_simp

end Wt

end

end BeatLieb.D4
