module

public import BeatLieb.OpLemma3
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The operator `N = G - G₀ + αG₀VG₀` and `D = Tr N`
-/

@[expose] public section

namespace BeatLieb

open Filter Topology
open Complex (I)

noncomputable section

universe u

namespace OpData

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H)

theorem Gam_zero (E : ℝ) : O.Gam 0 E = 1 := by simp [Gam]
theorem Gam'_zero (E : ℝ) : O.Gam' 0 E = 1 := by simp [Gam']
theorem L_zero (E : ℝ) (j) : O.L 0 E j = O.D0 j E := by rw [L, Gam_zero, mul_one]
theorem R_zero (E : ℝ) (j) : O.R 0 E j = O.D0 j E := by rw [R, Gam'_zero, one_mul]

/-- `G - G₀ + αG₀VG₀` -/
def N (α E : ℝ) : H →L[ℂ] H := O.G α E - O.G0 E + (α : ℂ) • (O.G0 E * O.V * O.G0 E)

/-- `D(α,E) = Tr (G - G₀ + αG₀VG₀)` -/
def D (α E : ℝ) : ℝ := (Tr (O.N α E)).re

theorem N_zero (E : ℝ) : O.N 0 E = 0 := by simp [N, G_zero]
theorem D_zero (E : ℝ) : O.D 0 E = 0 := by simp [D, N_zero]

section
variable {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
include hα hE

theorem G0_sub_G : O.G0 E - O.G α E = (α : ℂ) • (O.G α E * O.V * O.G0 E) := by
  conv_lhs => rw [O.G_eq' hα hE]
  abel

theorem N_eq : O.N α E
    = (((α : ℂ) ^ 2) • (O.G0 E * O.V * O.Gam' α E)) * (O.G0 E * O.V * O.G0 E) := by
  have h1 : O.N α E = (α : ℂ) • (O.G0 E * O.V * (O.G0 E - O.G α E)) := by
    rw [N]; conv_lhs => rw [O.G_eq hα hE]
    simp only [mul_sub]; module
  rw [h1, O.G0_sub_G hα hE]
  conv_lhs => rw [← O.Gam'_G0 hα hE]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  module

theorem N_mem : O.N α E ∈ TC H := by
  rw [O.N_eq hα hE]; exact TC_mul_left _ (O.tc_V hE)

end

/-- `N` is a differentiable curve of trace class operators. -/
theorem trDiff_N {a e : ℝ → ℝ} {a' e' t₀ : ℝ} (c : Curve a e a' e' t₀) :
    TrDiff (fun t => O.N (a t) (e t))
      (-((a' : ℂ) • (O.G (a t₀) (e t₀) * O.V * O.G (a t₀) (e t₀))
          + (e' : ℂ) • (O.G (a t₀) (e t₀) * O.G (a t₀) (e t₀)))
        + (e' : ℂ) • (O.G0 (e t₀) * O.G0 (e t₀))
        + ((a' : ℂ) • (O.G0 (e t₀) * O.V * O.G0 (e t₀))
          - ((a t₀ : ℂ) * e') • (O.G0 (e t₀) * O.G0 (e t₀) * O.V * O.G0 (e t₀)
            + O.G0 (e t₀) * O.V * (O.G0 (e t₀) * O.G0 (e t₀))))) t₀ := by
  have hG := O.hasDerivAt_G c
  have hG0 := O.hasDerivAt_G c.zero
  have hac := c.da.ofReal_comp
  have hW := O.trDiff_GWG c.zero O.tc_V
  simp only [G_zero, Complex.ofReal_zero, zero_smul, zero_add] at hG0 hW
  have hl := (hac.smul (hG.mul_const O.V)).const_sub (1 : H →L[ℂ] H)
  have h1 := hW.mul_left ((hac.pow 2).smul ((hG0.mul_const O.V).mul hl))
  have hd := (hG.sub hG0).add (hac.smul ((hG0.mul_const O.V).mul hG0))
  refine (h1.congr_ev ?_).congr_deriv (hd.congr_deriv ?_)
  · filter_upwards [c.a0, c.e_ev] with t h2 h3
    have e0 := c.e0
    rw [O.N_eq h2 (by linarith : 0 < e t)]
    rfl
  · simp only [Pi.mul_apply, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    module

end OpData

end

end BeatLieb
