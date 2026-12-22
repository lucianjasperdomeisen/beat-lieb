module

public import BeatLieb.Kernel
public import BeatLieb.Radial

/-!
# Green's function `g_{E,x}` of `-Δ+E` as an element of `L²`
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem norm_sq_L2 (f : L2) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := inner_L2 f f
  have h1 : ⟪f, f⟫ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : (fun x => conj (f x) * f x) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [Complex.conj_mul']; push_cast; rfl
  rw [h1, h2, integral_complex_ofReal] at h
  exact_mod_cast h

theorem lintegral_sq_lt_top {φ : E3 → ℂ} (h : MemLp φ 2 (volume : Measure E3)) :
    ∫⁻ x, ‖φ x‖ₑ ^ 2 ≠ ∞ := by
  have h1 : ∫⁻ x, ‖φ x‖ₑ ^ 2 = ‖h.toLp‖ₑ ^ 2 := by
    rw [eNorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
  rw [h1]
  exact ENNReal.pow_ne_top eNorm_ne_top

open Classical in
/-- `1/((2π|ξ|)²+E)` as an element of `L²` -/
def gk (E : ℝ) : L2 := if h : MemLp (gs E) 2 (volume : Measure E3) then h.toLp else 0

/-- Green's function `g_{E,x}` -/
def gr (E : ℝ) (x : E3) : L2 := Ke (gk E) x

section
variable {E : ℝ} (hE : 0 < E)
include hE

theorem coeFn_gk : gk E =ᵐ[volume] gs E := by
  rw [gk, dite_eq_left (memLp_gs hE)]; exact (memLp_gs hE).coeFn_toLp

theorem norm_gk_sq : ‖gk E‖ ^ 2 = 1 / (8 * π * √E) := by
  rw [norm_sq_L2, ← integral_gs_sq hE]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gk hE] with x hx
  rw [hx]

omit hE in
theorem norm_gr (x : E3) : ‖gr E x‖ = ‖gk E‖ := norm_Ke _ _

/-- `(G₀u)(x) = ⟪g_{E,x}, u⟫` -/
theorem G0op_rep (u : L2) : G0op E u =ᵐ[volume] fun x => ⟪gr E x, u⟫ :=
  kernel_rep (BC_gs hE) (temperate_gs hE)
    ((coeFn_gk hE).trans (Eventually.of_forall fun ξ => (gs_conj E ξ).symm)) u

theorem hs_phi_G0 {φ : E3 → ℂ} (hφ : BC φ) (B : L2 →L[ℂ] L2) :
    hs (mulOp φ * (G0op E * B)) = ∫⁻ x, ‖φ x‖ₑ ^ 2 * ‖star B (gr E x)‖ₑ ^ 2 := by
  refine hs_mulOp_kernel hφ fun u => (G0op_rep hE (B u)).trans (Eventually.of_forall fun x => ?_)
  exact (inner_star_left B _ u).symm

theorem hs_phi_G0' {φ : E3 → ℂ} (hφ : BC φ) :
    hs (mulOp φ * G0op E) = ‖gk E‖ₑ ^ 2 * ∫⁻ x, ‖φ x‖ₑ ^ 2 := by
  have h := hs_phi_G0 hE hφ 1
  rw [mul_one] at h
  rw [h, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  refine lintegral_congr fun x => ?_
  rw [star_one, mul_comm]
  congr 2
  change ‖gr E x‖ₑ = _
  rw [← ofReal_norm, norm_gr, ofReal_norm]

theorem isHS_phi_G0 {φ : E3 → ℂ} (hφ : BC φ) (h2 : MemLp φ 2 (volume : Measure E3)) :
    IsHS (mulOp φ * G0op E) := by
  rw [IsHS, hs_phi_G0' hE hφ]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (lintegral_sq_lt_top h2)

end

end

end BeatLieb
