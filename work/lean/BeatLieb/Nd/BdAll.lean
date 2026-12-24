module

public import BeatLieb.Nd.LW
public import BeatLieb.Nd.Smooth3
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The bound with constant `β L_cl(d)` for matrix-valued potentials in all dimensions `d ≥ 3`
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real

noncomputable section

theorem four_pi_pos : (0 : ℝ) < 4 * π := by positivity

theorem Lcl_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (d : ℕ) : 0 ≤ Lcl γ d := by
  rw [Lcl]
  have h1 : 0 < Gamma (γ + 1) := Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Gamma (γ + 1 + d / 2) := Gamma_pos_of_pos (by positivity)
  positivity

theorem Gamma_five_half : Gamma (5 / 2) = 3 / 4 * √π := by
  have h1 : Gamma (5 / 2) = 3 / 2 * Gamma (3 / 2) := by
    rw [← Gamma_add_one (by norm_num)]; norm_num
  have h2 : Gamma (3 / 2) = 1 / 2 * Gamma (1 / 2) := by
    rw [← Gamma_add_one (by norm_num)]; norm_num
  rw [h1, h2, Gamma_one_half_eq]; ring

/-- `L_cl(3) = 1/(6π²)` -/
theorem Lcl_three : Lcl 0 3 = 1 / (6 * π ^ 2) := by
  have h1 : (4 * π) ^ ((3 : ℕ) / 2 : ℝ) = 8 * π * √π := by
    have e1 : ((3 : ℕ) / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [e1, rpow_add four_pi_pos, rpow_one, ← sqrt_eq_rpow, sqrt_mul (by norm_num)]
    have e2 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [e2]; ring
  have h2 : (0 : ℝ) + 1 + (3 : ℕ) / 2 = 5 / 2 := by norm_num
  rw [Lcl, h1, h2, Gamma_five_half, zero_add, Gamma_one]
  have h3 : 8 * π * √π * (3 / 4 * √π) = 6 * π ^ 2 := by
    calc _ = 6 * π * (√π * √π) := by ring
      _ = 6 * π ^ 2 := by rw [mul_self_sqrt pi_pos.le]; ring
  rw [h3]

/-- `L_cl(3) L_cl(3/2,k) = L_cl(3+k)` -/
theorem Lcl_mul (k : ℕ) : Lcl 0 3 * Lcl (3 / 2) k = Lcl 0 (3 + k) := by
  have h1 : (4 * π) ^ (((3 + k : ℕ) : ℝ) / 2) = (4 * π) ^ ((3 : ℕ) / 2 : ℝ) * (4 * π) ^ (k / 2 : ℝ) := by
    rw [← rpow_add four_pi_pos]; congr 1; push_cast; ring
  have h2 : (0 : ℝ) + 1 + (3 : ℕ) / 2 = 5 / 2 := by norm_num
  have h3 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
  have h4 : (0 : ℝ) + 1 + ((3 + k : ℕ) : ℝ) / 2 = 5 / 2 + k / 2 := by push_cast; ring
  have h5 : Gamma (5 / 2) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have h6 : Gamma (5 / 2 + k / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h7 : (4 * π) ^ ((3 : ℕ) / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos four_pi_pos _).ne'
  have h8 : (4 * π) ^ (k / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos four_pi_pos _).ne'
  rw [Lcl, Lcl, Lcl, h1, h2, h3, h4]
  field_simp

/-- `β L_cl(3) = 1.0551/(4π)` -/
theorem beta_Lcl : 31653 * π / 20000 * Lcl 0 3 = 1.0551 / (4 * π) := by
  rw [Lcl_three]
  field_simp
  norm_num

/-- **All dimensions `d ≥ 3`, matrix-valued potentials.** -/
theorem bdG_all {d : ℕ} (hd : 3 ≤ d) (h : 4 ≤ d → LaptevWeidl (d - 3)) :
    BdG d (31653 * π / 20000 * Lcl 0 d) := by
  have h3 : BdG 3 (31653 * π / 20000 * Lcl 0 3) := by
    rw [beta_Lcl]
    exact bdG_of_bdS (by norm_num) (by positivity) bdS3
  rcases Nat.eq_or_lt_of_le hd with h1 | h1
  · subst h1; exact h3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have h2 := h h1
    rw [Nat.add_sub_cancel_left] at h2
    have hκ : 0 ≤ 31653 * π / 20000 * Lcl 0 3 := mul_nonneg (by positivity) (Lcl_nonneg le_rfl 3)
    have h4 : BdS (3 + k) (31653 * π / 20000 * Lcl 0 3 * Lcl (3 / 2) k) := lift hκ h3 (lwi h2)
    rw [mul_assoc, Lcl_mul] at h4
    have h5 : 0 ≤ 31653 * π / 20000 * Lcl 0 (3 + k) :=
      mul_nonneg (by positivity) (Lcl_nonneg le_rfl _)
    exact bdG_of_bdS (by omega) h5 h4

end

end BeatLieb.V2.Nd
