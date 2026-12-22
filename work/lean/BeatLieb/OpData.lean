module

public import BeatLieb.Lemma3
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# The resolvent, built from the free operators

`OpData` lists the operators `G₀(E) = (T+E)⁻¹`, `∂ⱼG₀(E)`, the multiplications by `φ` (with `V = φ²`),
`∂ⱼV`, `∂ᵢ∂ⱼV`, and the modulations `e^{ihxⱼ}`, together with the rules they obey. In
`Concrete.lean` these rules are proved for the operators on `L²(ℝ³)`.

From them the full resolvent `G(α,E) = (T + αV + E)⁻¹` is constructed and all relations of
`ResAlg` are proved.
-/

@[expose] public section

namespace BeatLieb

open scoped ComplexConjugate
open Filter Topology

noncomputable section

universe u

section apply
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem add_ap (A B : H →L[ℂ] H) (x : H) : (A + B) x = A x + B x := rfl
theorem sub_ap (A B : H →L[ℂ] H) (x : H) : (A - B) x = A x - B x := rfl
theorem smul_ap (c : ℂ) (A : H →L[ℂ] H) (x : H) : (c • A) x = c • A x := rfl
theorem mul_ap (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl
theorem one_ap (x : H) : (1 : H →L[ℂ] H) x = x := rfl
theorem sum_ap {ι : Type*} (s : Finset ι) (A : ι → H →L[ℂ] H) (x : H) :
    (∑ i ∈ s, A i) x = ∑ i ∈ s, A i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_ap, ih]
end apply

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure OpData where
  /-- `(T + E)⁻¹` -/
  G0 : ℝ → H →L[ℂ] H
  /-- `∂ⱼ (T + E)⁻¹` -/
  D0 : Fin 3 → ℝ → H →L[ℂ] H
  /-- multiplication by `φ`, where `V = φ²` -/
  φ : H →L[ℂ] H
  /-- multiplication by `∂ⱼV` -/
  V1 : Fin 3 → H →L[ℂ] H
  /-- multiplication by `∂ⱼ∂ᵢV` -/
  V2 : Fin 3 → Fin 3 → H →L[ℂ] H
  star_G0 : ∀ {E}, 0 < E → star (G0 E) = G0 E
  star_D0 : ∀ j {E}, 0 < E → star (D0 j E) = -D0 j E
  star_φ : star φ = φ
  star_V1 : ∀ j, star (V1 j) = V1 j
  V2_symm : ∀ i j, V2 i j = V2 j i
  comm_G0_D0 : ∀ j {E}, 0 < E → G0 E * D0 j E = D0 j E * G0 E
  comm_D0 : ∀ i j {E}, 0 < E → D0 i E * D0 j E = D0 j E * D0 i E
  /-- `∑ ∂ⱼ² = -T = E - (T+E)` -/
  sum_D0 : ∀ {E}, 0 < E → ∑ j, D0 j E * D0 j E = (E : ℂ) • (G0 E * G0 E) - G0 E
  /-- resolvent equations of the free operators -/
  res_G0 : ∀ {E E'}, 0 < E → 0 < E' → G0 E - G0 E' = ((E' - E : ℝ) : ℂ) • (G0 E * G0 E')
  res_D0 : ∀ j {E E'}, 0 < E → 0 < E' → D0 j E - D0 j E' = ((E' - E : ℝ) : ℂ) • (D0 j E * G0 E')
  /-- `[∂ⱼ, V] = ∂ⱼV` -/
  prod_V : ∀ j {E}, 0 < E →
    D0 j E * (φ * φ) * G0 E - G0 E * (φ * φ) * D0 j E = G0 E * V1 j * G0 E
  prod_V1 : ∀ i j {E}, 0 < E →
    D0 j E * V1 i * G0 E - G0 E * V1 i * D0 j E = G0 E * V2 i j * G0 E
  hs_φ : ∀ {E}, 0 < E → IsHS (φ * G0 E)
  tc_V1 : ∀ j {E}, 0 < E → G0 E * V1 j * G0 E ∈ TC H
  /-- multiplication by `e^{ihxⱼ}` -/
  U : Fin 3 → ℝ → H →L[ℂ] H
  U_zero : ∀ j, U j 0 = 1
  U_star_mul : ∀ j h, star (U j h) * U j h = 1
  U_mul_star : ∀ j h, U j h * star (U j h) = 1
  U_φ : ∀ j h, U j h * φ = φ * U j h
  U_V1 : ∀ j h i, U j h * V1 i = V1 i * U j h
  /-- the bounded quotient `U G₀ U* / G₀` -/
  M : Fin 3 → ℝ → ℝ → H →L[ℂ] H
  U_G0 : ∀ j h {E}, 0 < E → U j h * G0 E * star (U j h) = M j E h * G0 E
  U_G0' : ∀ j h {E}, 0 < E → U j h * G0 E * star (U j h) = G0 E * M j E h
  M_zero : ∀ j {E}, 0 < E → M j E 0 = 1
  /-- `[xⱼ, G₀] = -2∂ⱼG₀²` -/
  deriv_M : ∀ j {E}, 0 < E → HasDerivAt (M j E) (-(2 * Complex.I) • D0 j E) 0
  /-- `[xⱼ, ∂ₖG₀] = -2∂ⱼ∂ₖG₀² - δⱼₖG₀` -/
  deriv_D0 : ∀ j k {E}, 0 < E → HasDerivAt (fun h => U j h * D0 k E * star (U j h))
    (-(2 * Complex.I) • (D0 j E * D0 k E) - if j = k then Complex.I • G0 E else 0) 0

namespace OpData

variable {H} (O : OpData H)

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

/-- `∂ⱼG` -/
def L (α E : ℝ) (j : Fin 3) : H →L[ℂ] H := O.D0 j E * O.Gam α E
/-- `G∂ⱼ` -/
def R (α E : ℝ) (j : Fin 3) : H →L[ℂ] H := O.Gam' α E * O.D0 j E

section
variable {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
include hα hE

/-- the product rule `G[∂ⱼ,W]G = G W' G`, transported from `G₀` to `G` -/
theorem prod_rule {W W' : H →L[ℂ] H} {j : Fin 3}
    (h : O.D0 j E * W * O.G0 E - O.G0 E * W * O.D0 j E = O.G0 E * W' * O.G0 E) :
    O.R α E j * W * O.G α E - O.G α E * W * O.L α E j = O.G α E * W' * O.G α E := by
  have h1 := congrArg (fun X => O.Gam' α E * X * O.Gam α E) h
  simp only [mul_sub, sub_mul] at h1
  rw [R, L]
  calc _ = O.Gam' α E * (O.D0 j E * W * O.G0 E) * O.Gam α E
        - O.Gam' α E * (O.G0 E * W * O.D0 j E) * O.Gam α E := by
        conv_lhs => rw [← O.G0_Gam hα hE]
        conv_lhs =>
          enter [2]
          rw [O.G0_Gam hα hE, ← O.Gam'_G0 hα hE]
        simp only [mul_assoc]
    _ = _ := h1
    _ = _ := by
        conv_rhs => enter [2]; rw [← O.G0_Gam hα hE]
        conv_rhs => enter [1]; rw [← O.Gam'_G0 hα hE]
        simp only [mul_assoc]

/-- all relations needed for Steps 18 and 19 hold for the resolvent -/
def resAlg : ResAlg H where
  G := O.G α E
  L := O.L α E
  R := O.R α E
  v1 := fun j => (α : ℂ) • O.V1 j
  star_G := O.star_G hα hE
  star_L := fun j => by
    rw [L, star_mul, O.star_Gam hα hE, O.star_D0 _ hE, mul_neg, R]
  star_v1 := fun j => by rw [star_smul, O.star_V1]; simp
  L_sub_R := fun j => by
    have h := O.prod_rule hα hE (O.prod_V j hE)
    rw [mul_smul_comm, smul_mul_assoc, ← h]
    simp only [L, R, Gam, Gam', V, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc, mul_assoc]
    module
  R_L := fun i j => by
    simp only [L, R, mul_assoc]
    rw [← mul_assoc (O.D0 i E), O.comm_D0 i j hE, mul_assoc]
  R_G := fun j => by
    conv_lhs => rw [← O.G0_Gam hα hE]
    conv_rhs => rw [← O.Gam'_G0 hα hE]
    simp only [L, R, mul_assoc]
    rw [← mul_assoc (O.D0 j E), ← O.comm_G0_D0 j hE, mul_assoc]
  curl := fun i j => by
    have hC : ∀ j, O.L α E j = O.R α E j - (α : ℂ) • (O.G α E * O.V1 j * O.G α E) := fun j => by
      have h := O.prod_rule hα hE (O.prod_V j hE)
      rw [← h]
      simp only [L, R, Gam, Gam', V, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
        smul_mul_assoc, mul_assoc]
      module
    have key : ∀ i j, O.L α E j * O.V1 i * O.G α E - O.G α E * O.V1 i * O.R α E j
        = O.G α E * O.V2 i j * O.G α E
          - (α : ℂ) • (O.G α E * O.V1 j * O.G α E * O.V1 i * O.G α E)
          - (α : ℂ) • (O.G α E * O.V1 i * O.G α E * O.V1 j * O.G α E) := fun i j => by
      have h1 : O.R α E j = O.L α E j + (α : ℂ) • (O.G α E * O.V1 j * O.G α E) := by
        rw [hC j]; abel
      have h2 := O.prod_rule hα hE (O.prod_V1 i j hE)
      rw [← h2]
      conv_lhs => enter [1]; rw [hC j]
      conv_lhs => enter [2]; rw [h1]
      simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    have h1 := key i j
    have h2 := key j i
    rw [O.V2_symm j i] at h2
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [← smul_sub, ← smul_sub, h1, h2]
    congr 1
    abel
  tc := fun j => by
    have h : O.G α E * ((α : ℂ) • O.V1 j) * O.G α E
        = (α : ℂ) • (O.Gam' α E * (O.G0 E * O.V1 j * O.G0 E) * O.Gam α E) := by
      conv_lhs => enter [2]; rw [← O.G0_Gam hα hE]
      conv_lhs => enter [1]; rw [← O.Gam'_G0 hα hE]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [h]
    exact Submodule.smul_mem _ _ (TC_mul_right _ (TC_mul_left _ (O.tc_V1 j hE)))

end

/-! ## The resolvent equation and derivatives in the coupling and the energy -/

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

end OpData

end

end BeatLieb
