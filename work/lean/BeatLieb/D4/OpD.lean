module

public import BeatLieb.OpData

/-!
# The resolvent, built from the free operators, without Hilbert–Schmidt conditions

`OpD` lists the operators `G₀(E) = (-Δ+E)⁻¹`, `∂ⱼG₀(E)` and the multiplication by `φ` with the rules that
are needed for the resolvent `G(α,E) = (-Δ + αφ² + E)⁻¹`. In four dimensions `φ G₀(E)` is not a
Hilbert–Schmidt operator, so the structure `OpData` of the first paper cannot be used. The proofs are
the same.
-/

@[expose] public section

namespace BeatLieb.D4

open scoped ComplexConjugate
open Filter Topology

noncomputable section

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure OpD where
  /-- `(-Δ + E)⁻¹` -/
  G0 : ℝ → H →L[ℂ] H
  /-- `∂ⱼ (-Δ + E)⁻¹` -/
  D0 : Fin 4 → ℝ → H →L[ℂ] H
  /-- multiplication by `φ`, where `V = φ²` -/
  φ : H →L[ℂ] H
  star_G0 : ∀ {E}, 0 < E → star (G0 E) = G0 E
  star_D0 : ∀ j {E}, 0 < E → star (D0 j E) = -D0 j E
  star_φ : star φ = φ
  /-- `∑ ∂ⱼ² = Δ = E - (-Δ+E)` -/
  sum_D0 : ∀ {E}, 0 < E → ∑ j, D0 j E * D0 j E = (E : ℂ) • (G0 E * G0 E) - G0 E
  /-- resolvent equation of the free operators -/
  res_G0 : ∀ {E E'}, 0 < E → 0 < E' → G0 E - G0 E' = ((E' - E : ℝ) : ℂ) • (G0 E * G0 E')

namespace OpD

variable {H} (O : OpD H)

/-- `V = φ²` -/
def V : H →L[ℂ] H := O.φ * O.φ

theorem star_V : star O.V = O.V := by rw [V, star_mul, O.star_φ]

theorem re_inner_G0 {E : ℝ} (hE : 0 < E) (x : H) :
    E * ‖O.G0 E x‖ ^ 2 ≤ (inner ℂ x (O.G0 E x)).re := by
  have h1 : O.G0 E = (E : ℂ) • (star (O.G0 E) * O.G0 E) + ∑ j, star (O.D0 j E) * O.D0 j E := by
    have := O.sum_D0 hE
    simp only [O.star_G0 hE, O.star_D0 _ hE, neg_mul, Finset.sum_neg_distrib, this]
    abel
  have key : ∀ A : H →L[ℂ] H, (inner ℂ x ((star A * A) x)).re = ‖A x‖ ^ 2 := fun A => by
    have : (star A * A) x = (star A) (A x) := rfl
    rw [this, inner_star_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : (inner ℂ x (O.G0 E x)).re
      = E * ‖O.G0 E x‖ ^ 2 + ∑ j, ‖O.D0 j E x‖ ^ 2 := by
    conv_lhs => rw [h1]
    rw [add_ap, smul_ap, inner_add_right,
      inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, key, sum_ap, inner_sum, Complex.re_sum]
    simp only [key]
  rw [h2]
  have : 0 ≤ ∑ j, ‖O.D0 j E x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem re_inner_G0_nonneg {E : ℝ} (hE : 0 < E) (x : H) : 0 ≤ (inner ℂ x (O.G0 E x)).re :=
  le_trans (by positivity) (O.re_inner_G0 hE x)

/-- the Birman–Schwinger operator `φ (T+E)⁻¹ φ` -/
def Q (E : ℝ) : H →L[ℂ] H := O.φ * O.G0 E * O.φ

theorem re_inner_Q {E : ℝ} (hE : 0 < E) (x : H) : 0 ≤ (inner ℂ x (O.Q E x)).re := by
  have : O.Q E x = O.φ (O.G0 E (O.φ x)) := rfl
  rw [this, ← inner_star_left, O.star_φ]
  exact O.re_inner_G0_nonneg hE _

theorem isUnit_one_add {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    IsUnit (1 + (α : ℂ) • O.Q E) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := 1) one_pos fun x => ?_
  have h1 : (inner ℂ x ((1 + (α : ℂ) • O.Q E) x)).re = ‖x‖ ^ 2 + α * (inner ℂ x (O.Q E x)).re := by
    rw [add_ap, smul_ap, one_ap, inner_add_right,
      inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 := mul_nonneg hα (O.re_inner_Q hE x)
  rw [norm_inner_symm]
  calc ‖x‖ ^ 2 * ((1 : NNReal) : ℝ) = ‖x‖ ^ 2 := by simp
    _ ≤ (inner ℂ x ((1 + (α : ℂ) • O.Q E) x)).re := by rw [h1]; linarith
    _ ≤ _ := Complex.re_le_norm _

/-- `(1 + αQ)⁻¹` -/
def S (α E : ℝ) : H →L[ℂ] H := Ring.inverse (1 + (α : ℂ) • O.Q E)

theorem S_right {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    O.S α E + (α : ℂ) • (O.Q E * O.S α E) = 1 := by
  have h := Ring.mul_inverse_cancel _ (O.isUnit_one_add hα hE)
  rwa [add_mul, one_mul, smul_mul_assoc] at h

theorem S_left {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    O.S α E + (α : ℂ) • (O.S α E * O.Q E) = 1 := by
  have h := Ring.inverse_mul_cancel _ (O.isUnit_one_add hα hE)
  rwa [mul_add, mul_one, mul_smul_comm] at h

/-- the full resolvent `(T + αV + E)⁻¹` -/
def G (α E : ℝ) : H →L[ℂ] H := O.G0 E - (α : ℂ) • (O.G0 E * O.φ * O.S α E * O.φ * O.G0 E)

theorem G_zero (E : ℝ) : O.G 0 E = O.G0 E := by simp [G]

/-- `G = G₀ - α G₀ V G` -/
theorem G_eq {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    O.G α E = O.G0 E - (α : ℂ) • (O.G0 E * O.V * O.G α E) := by
  have h : O.S α E = 1 - (α : ℂ) • (O.Q E * O.S α E) := by rw [← O.S_right hα hE]; abel
  have h2 : O.G0 E * O.V * O.G α E = O.G0 E * O.φ * O.S α E * O.φ * O.G0 E := by
    conv_rhs => rw [h]
    simp only [G, V, Q, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_one]
  rw [h2, G]

/-- `G = G₀ - α G V G₀` -/
theorem G_eq' {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    O.G α E = O.G0 E - (α : ℂ) • (O.G α E * O.V * O.G0 E) := by
  have h : O.S α E = 1 - (α : ℂ) • (O.S α E * O.Q E) := by rw [← O.S_left hα hE]; abel
  have h2 : O.G α E * O.V * O.G0 E = O.G0 E * O.φ * O.S α E * O.φ * O.G0 E := by
    conv_rhs => rw [h]
    simp only [G, V, Q, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_one]
  rw [h2, G]

/-- `Γ = 1 - α V G` -/
def Gam (α E : ℝ) : H →L[ℂ] H := 1 - (α : ℂ) • (O.V * O.G α E)
/-- `Γ' = 1 - α G V` -/
def Gam' (α E : ℝ) : H →L[ℂ] H := 1 - (α : ℂ) • (O.G α E * O.V)

section
variable {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
include hα hE

theorem G0_Gam : O.G0 E * O.Gam α E = O.G α E := by
  conv_rhs => rw [O.G_eq hα hE]
  simp only [Gam, mul_sub, mul_one, mul_smul_comm, mul_assoc]

theorem Gam'_G0 : O.Gam' α E * O.G0 E = O.G α E := by
  conv_rhs => rw [O.G_eq' hα hE]
  simp only [Gam', sub_mul, one_mul, smul_mul_assoc]

theorem star_G : star (O.G α E) = O.G α E := by
  have hS : star (O.S α E) = O.S α E := by
    have hQ : star (O.Q E) = O.Q E := by
      simp only [Q, star_mul, O.star_φ, O.star_G0 hE, mul_assoc]
    rw [S, ← Ring.inverse_star, star_add, star_one, star_smul, hQ]
    simp
  simp only [G, star_sub, star_smul, star_mul, O.star_φ, O.star_G0 hE, hS, mul_assoc]
  simp

theorem star_Gam : star (O.Gam α E) = O.Gam' α E := by
  simp only [Gam, Gam', star_sub, star_one, star_smul, star_mul, O.star_V, O.star_G hα hE]
  simp

/-- `G ≥ E G²` -/
theorem re_inner_G (x : H) : E * ‖O.G α E x‖ ^ 2 ≤ (inner ℂ x (O.G α E x)).re := by
  have h1 : O.G α E = star (O.Gam α E) * O.G0 E * O.Gam α E
      + (α : ℂ) • (star (O.φ * O.G α E) * (O.φ * O.G α E)) := by
    rw [O.star_Gam hα hE, mul_assoc, O.G0_Gam hα hE, star_mul, O.star_φ, O.star_G hα hE]
    simp only [Gam', V, sub_mul, one_mul, smul_mul_assoc, mul_assoc]
    abel
  have h2 : (inner ℂ x (O.G α E x)).re = (inner ℂ (O.Gam α E x) (O.G0 E (O.Gam α E x))).re
      + α * ‖(O.φ * O.G α E) x‖ ^ 2 := by
    conv_lhs => rw [h1]
    rw [add_ap, smul_ap, inner_add_right, inner_smul_right, Complex.add_re,
      Complex.re_ofReal_mul, mul_ap (star (O.φ * O.G α E)), inner_star_right,
      inner_self_eq_norm_sq_to_K, mul_assoc, mul_ap (star (O.Gam α E)), inner_star_right, mul_ap]
    norm_cast
  have h3 := O.re_inner_G0 hE (O.Gam α E x)
  rw [← mul_ap, O.G0_Gam hα hE] at h3
  rw [h2, ← mul_ap, O.G0_Gam hα hE]
  have : 0 ≤ α * ‖(O.φ * O.G α E) x‖ ^ 2 := by positivity
  linarith

theorem re_inner_G_nonneg (x : H) : 0 ≤ (inner ℂ x (O.G α E x)).re :=
  le_trans (by positivity) (O.re_inner_G hα hE x)

theorem norm_G_le : ‖O.G α E‖ ≤ 1 / E := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 := O.re_inner_G hα hE x
  have h2 : (inner ℂ x (O.G α E x)).re ≤ ‖x‖ * ‖O.G α E x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (O.G α E x)) with h | h
  · rw [← h]; positivity
  · have h3 : E * ‖O.G α E x‖ ≤ ‖x‖ := by
      have : E * ‖O.G α E x‖ * ‖O.G α E x‖ ≤ ‖x‖ * ‖O.G α E x‖ := by nlinarith
      exact le_of_mul_le_mul_right this h
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hE]; linarith

end


theorem resolvent {α α' E E' : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α') (hE : 0 < E) (hE' : 0 < E') :
    O.G α' E' - O.G α E = -(((α' - α : ℝ) : ℂ) • (O.G α' E' * O.V * O.G α E)
      + ((E' - E : ℝ) : ℂ) • (O.G α' E' * O.G α E)) := by
  have h1 : O.G α' E' * O.Gam α E - O.Gam' α' E' * O.G α E
      = ((E - E' : ℝ) : ℂ) • (O.G α' E' * O.G α E) := by
    conv_lhs => rw [← O.G0_Gam hα hE, ← O.Gam'_G0 hα' hE']
    conv_rhs => rw [← O.G0_Gam hα hE, ← O.Gam'_G0 hα' hE']
    have h := congrArg (fun X => O.Gam' α' E' * X * O.Gam α E) (O.res_G0 hE' hE)
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] at h ⊢
    exact h
  simp only [Gam, Gam', mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc] at h1
  have h2 : O.G α' E' - O.G α E = (O.G α' E' - (α : ℂ) • (O.G α' E' * O.V * O.G α E)
      - (O.G α E - (α' : ℂ) • (O.G α' E' * O.V * O.G α E)))
      + ((α : ℂ) - (α' : ℂ)) • (O.G α' E' * O.V * O.G α E) := by module
  rw [h2, h1]
  push_cast
  module

end OpD

end

end BeatLieb.D4
