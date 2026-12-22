module

public import BeatLieb.Green
public import BeatLieb.Smooth
public import BeatLieb.OpData

/-!
# The operators on `L²(ℝ³)` satisfy all the rules used in the abstract part
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real
open scoped ComplexConjugate

noncomputable section

/-- a real test function `φ ∈ C_c^∞(ℝ³; ℝ)` -/
structure RT (φ : E3 → ℂ) : Prop where
  sc : SC φ
  real : ∀ x, conj (φ x) = φ x

/-- the potential `V = φ²` -/
def VV (φ : E3 → ℂ) (x : E3) : ℂ := φ x * φ x

namespace RT
variable {φ : E3 → ℂ} (h : RT φ)
include h

theorem scV : SC (VV φ) := h.sc.mul h.sc

theorem realV (x : E3) : conj (VV φ x) = VV φ x := by rw [VV, map_mul, h.real]

theorem mulOp_VV : mulOp φ * mulOp φ = mulOp (VV φ) := mulOp_mul h.sc.bc h.sc.bc

theorem star_real {f : E3 → ℂ} (hf : BC f) (hr : ∀ x, conj (f x) = f x) :
    star (mulOp f) = mulOp f := by
  rw [star_mulOp hf]; congr 1; funext x; exact hr x

/-- `G₀ (∂ⱼV) G₀` is trace class: `∂ⱼV = (∂ⱼφ)φ + φ(∂ⱼφ)` -/
theorem tc_V1 (j : Fin 3) {E : ℝ} (hE : 0 < E) :
    G0op E * mulOp (pd j (VV φ)) * G0op E ∈ TC L2 := by
  have h1 := h.sc.pd j
  have e1 : mulOp (pd j (VV φ)) = mulOp (pd j φ) * mulOp φ + mulOp φ * mulOp (pd j φ) := by
    rw [mulOp_mul h1.bc h.sc.bc, mulOp_mul h.sc.bc h1.bc, mulOp_add (h1.bc.mul h.sc.bc)
      (h.sc.bc.mul h1.bc)]
    congr 1; funext x; exact h.sc.pd_mul h.sc j x
  have a1 := isHS_phi_G0 hE h.sc.bc (h.sc.memLp 2)
  have a2 := isHS_phi_G0 hE h1.bc (h1.memLp 2)
  have s1 : star (mulOp φ * G0op E) = G0op E * mulOp φ := by
    rw [star_mul, star_G0op hE, star_real h h.sc.bc h.real]
  have s2 : star (mulOp (pd j φ) * G0op E) = G0op E * mulOp (pd j φ) := by
    rw [star_mul, star_G0op hE, star_real h h1.bc (SC.conj_pd h.real j)]
  have e2 : G0op E * mulOp (pd j (VV φ)) * G0op E
      = star (mulOp (pd j φ) * G0op E) * (mulOp φ * G0op E)
        + star (mulOp φ * G0op E) * (mulOp (pd j φ) * G0op E) := by
    rw [e1, s1, s2]; simp only [mul_add, add_mul, mul_assoc]
  rw [e2]
  exact add_mem (mul_mem_TC a2.star a1) (mul_mem_TC a1.star a2)

/-- **The concrete operators**: `G₀ = (-Δ+E)⁻¹` and multiplication by `φ` on `L²(ℝ³)`. -/
def op : OpData L2 where
  G0 := G0op
  D0 := D0op
  φ := mulOp φ
  V1 j := mulOp (pd j (VV φ))
  V2 i j := mulOp (pd j (pd i (VV φ)))
  star_G0 := star_G0op
  star_D0 j _ hE := star_D0op hE j
  star_φ := star_real h h.sc.bc h.real
  star_V1 j := star_real h (h.scV.pd j).bc (SC.conj_pd h.realV j)
  V2_symm i j := by congr 1; funext x; exact h.scV.pd_comm j i x
  comm_G0_D0 j _ hE := comm_G0op_D0op hE j
  comm_D0 i j _ hE := comm_D0op hE i j
  sum_D0 := sum_D0op
  res_G0 := res_G0op
  res_D0 j _ _ hE hE' := res_D0op hE hE' j
  prod_V j _ hE := by
    rw [h.mulOp_VV]; exact prod_rule0 hE (h.scV.derivPair j)
  prod_V1 i j _ hE := prod_rule0 hE ((h.scV.pd i).derivPair j)
  hs_φ hE := isHS_phi_G0 hE h.sc.bc (h.sc.memLp 2)
  tc_V1 j _ hE := h.tc_V1 j hE
  U := Uop
  U_zero := Uop_zero
  U_star_mul j h := star_mul_chi _
  U_mul_star j h := mul_star_chi _
  U_φ j t := mulOp_comm (BC_chi _) h.sc.bc
  U_V1 j t i := mulOp_comm (BC_chi _) (h.scV.pd i).bc
  M := Mop
  U_G0 j t _ hE := Uop_G0op hE j t
  U_G0' j t _ hE := Uop_G0op' hE j t
  M_zero j _ hE := Mop_zero hE j
  deriv_M j _ hE := deriv_Mop hE j
  deriv_D0 j k _ hE := deriv_conj_D0 hE j k

end RT

end

end BeatLieb
