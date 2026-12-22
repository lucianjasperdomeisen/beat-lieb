module

public import BeatLieb.Position
public import BeatLieb.Concrete

/-!
# The kernel `γ_x` of `(-Δ+αV+e)⁻¹` compared with the free one at the frozen energy `e+αV(x)`
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

namespace OpData
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H) {α e : ℝ}

/-- pure algebra: `(1-αGV)(u + αv G₀u) = u - αG(Vu - vu)` -/
theorem gamma_alg (hα : 0 ≤ α) (he : 0 < e) (u : H) (v : ℂ) :
    (u + ((α : ℂ) * v) • O.G0 e u)
        - (α : ℂ) • O.G α e (O.V (u + ((α : ℂ) * v) • O.G0 e u))
      = u - (α : ℂ) • O.G α e (O.V u - v • u) := by
  have h : O.G α e u = O.G0 e u - (α : ℂ) • O.G α e (O.V (O.G0 e u)) := by
    conv_lhs => rw [O.G_eq' hα he]
    rfl
  simp only [map_add, map_sub, map_smul]
  have h2 : O.G0 e u = O.G α e u + (α : ℂ) • O.G α e (O.V (O.G0 e u)) := by rw [h]; abel
  rw [h]
  module

/-- `G = G₀(1 - αVG)` -/
theorem G_eq_mul (hα : 0 ≤ α) (he : 0 < e) :
    O.G α e = O.G0 e * (1 - (α : ℂ) • (O.V * O.G α e)) := by
  conv_lhs => rw [O.G_eq hα he]
  simp only [mul_sub, mul_one, mul_smul_comm, mul_assoc]

theorem star_one_sub (hα : 0 ≤ α) (he : 0 < e) (x : H) :
    star (1 - (α : ℂ) • (O.V * O.G α e)) x = x - (α : ℂ) • O.G α e (O.V x) := by
  rw [star_sub, star_one, star_smul, star_mul, O.star_V, O.star_G hα he]
  simp
  
end OpData

section
variable {e m : ℝ} (he : 0 < e) (hm : 0 < m)
include he hm

/-- `g_{e,x} = g_{m,x} + (m-e) G₀(e) g_{m,x}` -/
theorem gr_resolvent (x : E3) :
    gr e x = gr m x + ((m - e : ℝ) : ℂ) • G0op e (gr m x) := by
  have h1 : gk e = gk m + ((m - e : ℝ) : ℂ) • mulOp (gs e) (gk m) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (gk m) (((m - e : ℝ) : ℂ) • mulOp (gs e) (gk m)),
      Lp.coeFn_smul ((m - e : ℝ) : ℂ) (mulOp (gs e) (gk m)), coeFn_mulOp (BC_gs he) (gk m),
      coeFn_gk he, coeFn_gk hm] with ξ h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, smul_eq_mul, ← gs_sub he hm ξ]
    ring
  conv_lhs => rw [gr, h1, Ke_add, Ke_smul, ← fm_Ke (BC_gs he)]
  rfl

end

namespace RT
variable {φ : E3 → ℂ} (h : RT φ) {α e : ℝ}
include h

theorem VV_eq (x : E3) : VV φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : VV φ x = conj (φ x) * φ x := by rw [h.real, VV]
  rw [h1, Complex.conj_mul']; push_cast; rfl

theorem op_V : h.op.V = mulOp (VV φ) := h.mulOp_VV

/-- `V` is Lipschitz -/
theorem exists_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖VV φ y - VV φ x‖ ≤ K * ‖y - x‖ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) h.scV.supp h.scV.smooth
    (by simp)
  refine ⟨C, C.2, fun x y => ?_⟩
  have := hC.dist_le_mul y x
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- the kernel of `(-Δ+αV+e)⁻¹` at `x` -/
def gam (α e : ℝ) (x : E3) : L2 := gr e x - (α : ℂ) • h.op.G α e (h.op.V (gr e x))

theorem hs_φG_eq (hα : 0 ≤ α) (he : 0 < e) :
    hs (h.op.φ * h.op.G α e) = ∫⁻ x, ‖φ x‖ₑ ^ 2 * ‖h.gam α e x‖ₑ ^ 2 := by
  rw [h.op.G_eq_mul hα he]
  refine (hs_phi_G0 he h.sc.bc _).trans (lintegral_congr fun x => ?_)
  rw [h.op.star_one_sub hα he, gam]

theorem gam_eq (hα : 0 ≤ α) (he : 0 < e) (x : E3) :
    h.gam α e x = gr (e + α * ‖φ x‖ ^ 2) x - (α : ℂ) • h.op.G α e
      (h.op.V (gr (e + α * ‖φ x‖ ^ 2) x)
        - ((‖φ x‖ ^ 2 : ℝ) : ℂ) • gr (e + α * ‖φ x‖ ^ 2) x) := by
  have hm : 0 < e + α * ‖φ x‖ ^ 2 := by positivity
  have h1 := gr_resolvent he hm x
  have h2 : ((e + α * ‖φ x‖ ^ 2 - e : ℝ) : ℂ) = (α : ℂ) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h2] at h1
  rw [gam, h1]
  exact h.op.gamma_alg hα he _ _

/-- **Lower bound for the kernel**: up to `O(e^(-3/2))` it is at least as large as the free kernel at
the frozen energy `e + αV(x)`. -/
theorem norm_gam_ge {K : ℝ} (hK : 0 ≤ K) (hL : ∀ x y, ‖VV φ y - VV φ x‖ ≤ K * ‖y - x‖)
    (hα : 0 ≤ α) (he : 0 < e) (x : E3) :
    1 / (8 * π * √(e + α * ‖φ x‖ ^ 2)) * (1 - 2 * (α * (K * √3) / (e * √e)))
      ≤ ‖h.gam α e x‖ ^ 2 := by
  set m := e + α * ‖φ x‖ ^ 2 with hm'
  have hm : 0 < m := by positivity
  have hem : e ≤ m := le_add_of_nonneg_right (by positivity)
  set n := ‖gk m‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hse : 0 < √e := sqrt_pos.mpr he
  have hsm : √e ≤ √m := sqrt_le_sqrt hem
  rw [← norm_gk_sq hm, ← hn]
  set s := α * (K * √3) / (e * √e) with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : ‖h.op.V (gr m x) - ((‖φ x‖ ^ 2 : ℝ) : ℂ) • gr m x‖ ≤ K * √3 / √m * n := by
    rw [h.op_V, ← h.VV_eq]
    exact norm_lip_sub hm h.scV.bc hK x (hL x)
  have h2 : ‖(α : ℂ) • h.op.G α e (h.op.V (gr m x) - ((‖φ x‖ ^ 2 : ℝ) : ℂ) • gr m x)‖ ≤ s * n := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
    calc α * ‖h.op.G α e (h.op.V (gr m x) - ((‖φ x‖ ^ 2 : ℝ) : ℂ) • gr m x)‖
        ≤ α * (1 / e * (K * √3 / √e * n)) := by
          refine mul_le_mul_of_nonneg_left ?_ hα
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          refine mul_le_mul (h.op.norm_G_le hα he) (h1.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = s * n := by rw [hs]; field_simp
  have h3 : n - s * n ≤ ‖h.gam α e x‖ := by
    rw [h.gam_eq hα he]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_gr]
    linarith
  rcases le_or_gt s 1 with h4 | h4
  · have h5 : 0 ≤ n - s * n := by nlinarith
    have h6 := pow_le_pow_left₀ h5 h3 2
    refine le_trans ?_ h6
    nlinarith [mul_nonneg (sq_nonneg n) (sq_nonneg s)]
  · refine le_trans ?_ (sq_nonneg _)
    nlinarith [sq_nonneg n]

end RT

end

end BeatLieb
