module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The limit of the powers

`((1+a)μ/(1+aμ))^(2m) → exp (s (1 - 1/μ))` for `a = 2m/s`, `m = 2^j → ∞`, with the bound `e^s (4μ/s)⁴`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real

noncomputable section

/-- `f_s(μ) = exp (s (1 - 1/μ))` for `μ > 0`, and `f_s(μ) = 0` for `μ ≤ 0` -/
def fs (s μ : ℝ) : ℝ := if 0 < μ then exp (s * (1 - 1 / μ)) else 0

theorem fs_nonneg (s μ : ℝ) : 0 ≤ fs s μ := by
  rw [fs]; split_ifs
  · exact (exp_pos _).le
  · exact le_rfl

/-- `a = 2m/s` -/
def aj (s : ℝ) (j : ℕ) : ℝ := 2 * 2 ^ j / s

/-- `((1+a)μ/(1+aμ))^(2m)` -/
def gj (s : ℝ) (j : ℕ) (μ : ℝ) : ℝ := ((1 + aj s j) * μ / (1 + aj s j * μ)) ^ (2 * 2 ^ j)

theorem aj_pos {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 < aj s j := by rw [aj]; positivity

theorem gj_nonneg {s : ℝ} (hs : 0 < s) (j : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ gj s j μ := by
  have := aj_pos hs j
  rw [gj]; positivity

theorem pow_div_le {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) : (y / (1 + y)) ^ k ≤ y / k := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, zero_div, zero_pow hk.ne', zero_div]
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h1 : 1 + (k : ℝ) * y⁻¹ ≤ (1 + y⁻¹) ^ k :=
      one_add_mul_le_pow (by have := inv_pos.2 h; linarith) k
    have h2 : y / (1 + y) = (1 + y⁻¹)⁻¹ := by field_simp; ring
    rw [h2, inv_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    calc (k : ℝ) / y = k * y⁻¹ := div_eq_mul_inv _ _
      _ ≤ _ := by linarith

/-- the bound -/
theorem gj_le {s : ℝ} (hs : 0 < s) (j : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    gj s (j + 1) μ ≤ exp s * (4 / s) ^ 4 * μ ^ 4 := by
  set a := aj s (j + 1) with ha
  have ha0 : 0 < a := aj_pos hs _
  have h1 : (1 + a) * μ / (1 + a * μ) = (1 + a⁻¹) * (a * μ / (1 + a * μ)) := by field_simp; ring
  have h2 : (1 + a⁻¹) ^ (2 * 2 ^ (j + 1)) ≤ exp s := by
    have h3 : 1 + a⁻¹ ≤ exp a⁻¹ := by linarith [add_one_le_exp a⁻¹]
    refine (pow_le_pow_left₀ (by positivity) h3 _).trans (le_of_eq ?_)
    rw [← exp_natCast_mul]
    congr 1
    rw [ha, aj]; push_cast; field_simp
  have h4 : (a * μ / (1 + a * μ)) ^ (2 * 2 ^ (j + 1)) ≤ (4 / s) ^ 4 * μ ^ 4 := by
    have h5 : 2 * 2 ^ (j + 1) = 2 ^ j * 4 := by ring
    rw [h5, pow_mul]
    have h6 := pow_div_le (y := a * μ) (by positivity) (k := 2 ^ j) (by positivity)
    have h7 : a * μ / ((2 ^ j : ℕ) : ℝ) = 4 / s * μ := by
      rw [ha, aj]; push_cast; field_simp; ring
    rw [h7] at h6
    calc _ ≤ (4 / s * μ) ^ 4 := pow_le_pow_left₀ (by positivity) h6 4
      _ = _ := mul_pow _ _ _
  rw [gj, ← ha, h1, mul_pow, mul_assoc]
  exact mul_le_mul h2 h4 (by positivity) (exp_pos _).le

/-- the limit -/
theorem gj_lim {s : ℝ} (hs : 0 < s) {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun j => gj s j μ) atTop (𝓝 (fs s μ)) := by
  rcases hμ.eq_or_lt with h | h
  · have h1 : ∀ j, gj s j μ = 0 := fun j => by
      rw [gj, ← h, mul_zero, zero_div, zero_pow (by positivity)]
    rw [fs, ite_eq_right (by rw [← h]; exact lt_irrefl _)]
    exact tendsto_const_nhds.congr fun j => (h1 j).symm
  · rw [fs, ite_eq_left h]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((μ - 1) / (1 + n / s * μ))) atTop
        (𝓝 (s * (1 - 1 / μ))) := by
      have h2 : Tendsto (fun n : ℕ => (μ - 1) / ((n : ℝ)⁻¹ + μ / s)) atTop
          (𝓝 ((μ - 1) / (0 + μ / s))) :=
        tendsto_const_nhds.div (tendsto_inv_atTop_nhds_zero_nat.add_const _) (by positivity)
      have h3 : (μ - 1) / (0 + μ / s) = s * (1 - 1 / μ) := by field_simp; ring
      rw [h3] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      field_simp
    have h4 := (Real.tendsto_one_add_pow_exp_of_tendsto h1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two |>.comp (tendsto_add_atTop_nat 1))
    refine h4.congr fun j => ?_
    have h5 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [Function.comp_apply, Function.comp_apply, h5, gj]
    congr 1
    have h6 : ((2 * 2 ^ j : ℕ) : ℝ) / s = aj s j := by rw [aj]; push_cast; ring
    rw [h6]
    have := aj_pos hs j
    field_simp
    ring

/-- **the limit of the sums** -/
theorem sum_fs {s : ℝ} (hs : 0 < s) {ι : Type*} {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (h4 : Summable fun i => μ i ^ 4) :
    Summable (fun i => fs s (μ i)) ∧
      Tendsto (fun j => ∑' i, gj s (j + 1) (μ i)) atTop (𝓝 (∑' i, fs s (μ i))) := by
  have h1 : Summable fun i => exp s * (4 / s) ^ 4 * μ i ^ 4 := h4.mul_left _
  have h2 : ∀ i, Tendsto (fun j => gj s (j + 1) (μ i)) atTop (𝓝 (fs s (μ i))) := fun i =>
    (gj_lim hs (hμ i)).comp (tendsto_add_atTop_nat 1)
  refine ⟨Summable.of_nonneg_of_le (fun i => fs_nonneg _ _) (fun i => ?_) h1, ?_⟩
  · exact le_of_tendsto' (h2 i) fun j => gj_le hs j (hμ i)
  · refine tendsto_tsum_of_dominated_convergence h1 h2 (Eventually.of_forall fun j i => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gj_nonneg hs _ (hμ i))]
    exact gj_le hs j (hμ i)

end

end BeatLieb.Mag
