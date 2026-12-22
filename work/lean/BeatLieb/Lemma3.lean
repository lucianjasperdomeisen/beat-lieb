module

public import BeatLieb.Trace
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# The algebra of Lemma 3 (Steps 18 and 19 of `proof.tex`)

At fixed coupling and energy let `G = (T + v)⁻¹`, `L j = ∂ⱼG`, `R j = G∂ⱼ`, and let `v1 j` be the
multiplication by `∂ⱼv`. Only bounded operators occur: `C j = ∂ⱼG - G∂ⱼ = -G v1ⱼ G`,
`K i j` stands for `Cᵢ∂ⱼ` and `K' i j` for `∂ⱼCᵢ`.
-/

@[expose] public section

namespace BeatLieb

open scoped ComplexConjugate

noncomputable section

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operators at one point `(coupling, energy)`, with the relations between them. -/
structure ResAlg where
  G : H →L[ℂ] H
  L : Fin 3 → H →L[ℂ] H
  R : Fin 3 → H →L[ℂ] H
  v1 : Fin 3 → H →L[ℂ] H
  star_G : star G = G
  star_L : ∀ j, star (L j) = -R j
  star_v1 : ∀ j, star (v1 j) = v1 j
  L_sub_R : ∀ j, L j - R j = -(G * v1 j * G)
  R_L : ∀ i j, R i * L j = R j * L i
  R_G : ∀ j, R j * G = G * L j
  curl : ∀ i j, L j * v1 i * G - G * v1 i * R j = L i * v1 j * G - G * v1 j * R i
  tc : ∀ j, G * v1 j * G ∈ TC H

namespace ResAlg

variable {H} (A : ResAlg H)

/-- `Cⱼ = [∂ⱼ, G]` -/
def C (j : Fin 3) : H →L[ℂ] H := -(A.G * A.v1 j * A.G)
/-- `Cᵢ∂ⱼ` -/
def K (i j : Fin 3) : H →L[ℂ] H := -(A.G * A.v1 i * A.R j)
/-- `∂ⱼCᵢ` -/
def K' (i j : Fin 3) : H →L[ℂ] H := -(A.L j * A.v1 i * A.G)
/-- `Hᵢⱼ = ∂ᵢCⱼ - ∂ⱼCᵢ` -/
def Hc (i j : Fin 3) : H →L[ℂ] H := A.K' j i - A.K' i j
/-- `[xⱼ, Cᵢ]` -/
def dC (i j : Fin 3) : H →L[ℂ] H := -(2 : ℂ) • (A.C i * A.L j + A.R j * A.C i)
/-- `[xⱼ, ∂ₖCᵢ]` -/
def dK' (i k j : Fin 3) : H →L[ℂ] H :=
  -(if j = k then A.C i else 0) - (2 : ℂ) • (A.K' i k * A.L j + A.L k * A.K' i j)

theorem star_R (j) : star (A.R j) = -A.L j := by
  have h := congrArg star (A.star_L j)
  rw [star_star, star_neg] at h
  rw [h, neg_neg]

theorem star_C (j) : star (A.C j) = A.C j := by
  simp only [C, star_neg, star_mul, A.star_G, A.star_v1, mul_assoc]

theorem star_K (i j) : star (A.K i j) = -A.K' i j := by
  simp only [K, K', star_neg, star_mul, A.star_G, A.star_v1, A.star_R, mul_assoc, neg_mul]

theorem star_K' (i j) : star (A.K' i j) = -A.K i j := by
  simp only [K, K', star_neg, star_mul, A.star_G, A.star_v1, A.star_L, mul_assoc, mul_neg]

theorem C_mem (j) : A.C j ∈ TC H := neg_mem (A.tc j)

theorem L_eq (j) : A.L j = A.R j + A.C j := by
  rw [C, ← A.L_sub_R]; abel

theorem K_G (i j) : A.K i j * A.G = A.C i * A.L j := by
  simp only [K, C, neg_mul, mul_assoc, A.R_G]

theorem G_K' (i j) : A.G * A.K' i j = A.R j * A.C i := by
  simp only [K', C, mul_neg, ← mul_assoc, A.R_G]

theorem K_C (i j k) : A.K i j * A.C k = A.C i * A.K' k j := by
  simp only [K, K', C, neg_mul, mul_neg, neg_neg, mul_assoc]
  rw [← mul_assoc (A.R j) A.G, A.R_G]; simp only [mul_assoc]

theorem K_L (i j k) : A.K i j * A.L k = A.K i k * A.L j := by
  simp only [K, neg_mul, mul_assoc, A.R_L j k]

/-- the second form of `Hᵢⱼ`: `Cⱼ∂ᵢ - Cᵢ∂ⱼ` -/
theorem Hc_eq (i j) : A.Hc i j = A.K j i - A.K i j := by
  have aux : ∀ a b c d : H →L[ℂ] H, a - b = c - d → -c - -a = -d - -b := by
    intro a b c d h
    have h2 : a = c - d + b := by rw [← h]; abel
    rw [h2]; abel
  exact aux _ _ _ _ (A.curl i j)

theorem star_Hc (i j) : star (A.Hc i j) = -A.Hc i j := by
  rw [Hc, star_sub, star_K', star_K', ← Hc, Hc_eq]; abel

/-- `[xⱼ, Hᵢⱼ]` -/
def dH (i j : Fin 3) : H →L[ℂ] H := A.dK' j i j - A.dK' i j j

/-! ### The traces of Step 19 (real parts) -/

def a (i j : Fin 3) : ℝ := (Tr (A.C i * A.K i j * A.L j)).re
def u (i j : Fin 3) : ℝ := (Tr (A.C i * A.K i j * A.R j)).re
def w (i j : Fin 3) : ℝ := (Tr (A.C j * A.K i i * A.L j)).re
def v (i j : Fin 3) : ℝ := (Tr (A.C j * A.K i j * A.R i)).re
def t (i j : Fin 3) : ℝ := (Tr (A.C j * A.C j * A.K i i)).re
def s (i j : Fin 3) : ℝ := (Tr (A.K i i * A.G * A.K' j j)).re
def f (i : Fin 3) : ℝ := (Tr (A.C i * A.C i)).re

theorem re_Tr_star {W : H →L[ℂ] H} (hW : W ∈ TC H) : (Tr (star W)).re = (Tr W).re := by
  rw [Tr_star hW, Complex.conj_re]

/-- a factor `Cᵢ` in front may be moved to the end -/
theorem cyc (i) (X : H →L[ℂ] H) : Tr (A.C i * X) = Tr (X * A.C i) := Tr_comm (A.C_mem i) X

theorem u_eq (i j) : A.u i j = A.a i j + A.t j i := by
  have h1 : A.C i * A.K i j * A.R j = A.C i * A.K i j * A.L j - A.C i * (A.C i * A.K' j j) := by
    rw [← A.K_C i j j, A.L_eq]; noncomm_ring
  have h2 : (Tr (A.C i * (A.C i * A.K' j j))).re = -A.t j i := by
    rw [← re_Tr_star (TC_mul_right _ (A.C_mem i))]
    simp only [star_mul, star_C, star_K', neg_mul, map_neg, Complex.neg_re, mul_assoc]
    rw [t, ← mul_assoc (A.K j j), ← A.cyc, ← mul_assoc (A.C i) (A.K j j), ← A.cyc, mul_assoc]
  rw [u, h1, map_sub, Complex.sub_re, h2, a]; ring

theorem w_eq (i j) : A.w i j = A.s i j + A.t i j := by
  have h1 : A.C j * A.K i i * A.L j = A.C j * (A.K i i * A.R j) + A.C j * (A.K i i * A.C j) := by
    rw [A.L_eq]; noncomm_ring
  have h2 : Tr (A.C j * (A.K i i * A.R j)) = Tr (A.K i i * A.G * A.K' j j) := by
    rw [A.cyc, mul_assoc, ← A.G_K', mul_assoc]
  have h3 : Tr (A.C j * (A.K i i * A.C j)) = Tr (A.C j * A.C j * A.K i i) := by
    rw [← mul_assoc, ← A.cyc, mul_assoc]
  rw [w, h1, map_add, h2, h3, Complex.add_re, s, t]

theorem v_eq (i j) : A.v i j = A.w i j := by
  have h1 : A.C j * A.K i j * A.R i = A.C j * A.K i i * A.L j - A.C j * (A.C i * A.K' i j) := by
    rw [mul_assoc (A.C j) (A.K i i), ← A.K_L i j i, ← A.K_C i j i, A.L_eq i]; noncomm_ring
  have h2 : (Tr (A.C j * (A.C i * A.K' i j))).re = 0 := by
    have h3 := re_Tr_star (TC_mul_right (A.C i * A.K' i j) (A.C_mem j))
    simp only [star_mul, star_C, star_K', neg_mul, map_neg, Complex.neg_re] at h3
    rw [A.K_C i j i, ← A.cyc] at h3
    linarith
  rw [v, h1, map_sub, Complex.sub_re, h2, w, sub_zero]

theorem re_C_L_K' (i j) : (Tr (A.C i * A.L j * A.K' i j)).re = A.u i j := by
  rw [← A.K_G, mul_assoc, A.G_K', ← mul_assoc, ← A.cyc, ← mul_assoc, u]

theorem re_C_L_K'_swap (i j) : (Tr (A.C i * A.L j * A.K' j i)).re = A.v i j := by
  rw [← A.K_G, mul_assoc, A.G_K', ← mul_assoc, ← A.cyc, ← mul_assoc, v]

/-- first part of the vanishing trace of Step 19 -/
theorem re_first (i j) : (Tr (A.dC i j * A.Hc i j)).re = -4 * (A.v i j - A.u i j) := by
  have h1 : (Tr (A.R j * A.C i * A.Hc i j)).re = (Tr (A.C i * A.L j * A.Hc i j)).re := by
    rw [← re_Tr_star (TC_mul_right _ (TC_mul_left _ (A.C_mem i)))]
    simp only [star_mul, star_C, star_R, star_Hc, neg_mul, mul_neg, neg_neg]
    rw [Tr_comm (TC_mul_right (A.L j) (A.C_mem i)) (A.Hc i j)]
  have h2 : (Tr (A.C i * A.L j * A.Hc i j)).re = A.v i j - A.u i j := by
    rw [Hc, mul_sub, map_sub, Complex.sub_re, re_C_L_K', re_C_L_K'_swap]
  have h3 : A.dC i j * A.Hc i j
      = -((2 : ℂ) • (A.C i * A.L j * A.Hc i j) + (2 : ℂ) • (A.R j * A.C i * A.Hc i j)) := by
    rw [dC]; simp only [neg_mul, smul_mul_assoc, add_mul, smul_add, neg_smul, neg_add]
  rw [h3, map_neg, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, h1, h2]
  ring

/-- second part of the vanishing trace of Step 19 -/
theorem re_second (i j) : (Tr (A.C i * A.dH i j)).re
    = (A.f i - if i = j then A.f i else 0) - 2 * (A.w j i - A.a i j) - 2 * A.s i j + 2 * A.u i j := by
  have h1 : A.C i * A.dH i j = A.C i * A.C i - (if i = j then A.C i * A.C i else 0)
      - (2 : ℂ) • (A.C i * A.K j j * A.L i - A.C i * A.K i j * A.L j)
      - (2 : ℂ) • (A.K i i * A.G * A.K' j j) + (2 : ℂ) • (A.C i * A.L j * A.K' i j) := by
    rw [mul_assoc (A.C i) (A.K j j), ← A.K_L j i j, A.K_G i i, ← mul_assoc, ← sub_mul, ← mul_sub,
      ← A.Hc_eq, dH, dK', dK', Hc]
    by_cases h : i = j
    · subst h
      simp only [ite_true, mul_add, mul_sub, mul_neg, mul_smul_comm, sub_mul, mul_assoc]
      module
    · simp only [h, Ne.symm h, ite_false, ite_true, mul_zero, mul_add, mul_sub, mul_neg,
        mul_smul_comm, sub_mul, mul_assoc]
      module
  have h2 : (Tr (if i = j then A.C i * A.C i else 0)).re = if i = j then A.f i else 0 := by
    split_ifs <;> simp [f]
  rw [h1]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, h2, re_C_L_K']
  rw [f, w, a, s]

/-- **Step 19**: if the traces `tr [xⱼ, Cᵢ Hᵢⱼ]` vanish, then `a = s - f/4`. -/
theorem main_identity (h : ∀ i j, (Tr (A.dC i j * A.Hc i j + A.C i * A.dH i j)).re = 0) :
    ∑ i, ∑ j, A.a i j = ∑ i, ∑ j, A.s i j - 1 / 4 * ∑ i, A.f i := by
  have e : ∀ i j, 8 * A.a i j - 6 * A.s i j - 2 * A.s j i - 4 * A.t i j + 4 * A.t j i
      + (A.f i - if i = j then A.f i else 0) = 0 := by
    intro i j
    have := h i j
    rw [map_add, Complex.add_re, re_first, re_second, v_eq, u_eq, w_eq, w_eq] at this
    linarith
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp only [Fin.sum_univ_three]
  simp at e00 e01 e02 e10 e11 e12 e20 e21 e22
  linarith

/-- the square: `-s = Tr (X G X*) ≥ 0` with `X = ∑ Cᵢ∂ᵢ` -/
theorem s_nonpos (hG : ∀ x, 0 ≤ (inner ℂ x (A.G x)).re) : ∑ i, ∑ j, A.s i j ≤ 0 := by
  set X : H →L[ℂ] H := ∑ i, A.K i i with hX
  have h1 : ∑ i, ∑ j, A.s i j = -(Tr (X * A.G * star X)).re := by
    rw [hX, star_sum]
    simp only [star_K, Finset.sum_neg_distrib, mul_neg, map_neg, Complex.neg_re, neg_neg,
      Finset.sum_mul, Finset.mul_sum, map_sum, Complex.re_sum, s]
    exact Finset.sum_comm
  have h2 : X * A.G ∈ TC H := by
    rw [hX, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [A.K_G]; exact TC_mul_right _ (A.C_mem i)
  have h3 := Tr_re_nonneg (TC_mul_right (star X) h2) fun x => by
    have : (X * A.G * star X) x = X (A.G ((star X) x)) := rfl
    rw [this, ← inner_star_left]; exact hG _
  linarith

end ResAlg

end

end BeatLieb
