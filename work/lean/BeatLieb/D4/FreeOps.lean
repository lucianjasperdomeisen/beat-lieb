module

public import BeatLieb.D4.Fourier
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The free resolvent `G₀(E) = (-Δ+E)⁻¹`, `∂ⱼG₀(E)`, and their laws
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory FourierTransform SchwartzMap Real
open scoped ComplexConjugate ENNReal LineDeriv
open Complex (I)

noncomputable section

/-- `(-Δ+E)⁻¹` -/
def G0op (E : ℝ) : L2 →L[ℂ] L2 := fm (gs E)
/-- `∂ⱼ(-Δ+E)⁻¹` -/
def D0op (j : Fin 4) (E : ℝ) : L2 →L[ℂ] L2 := fm (ds j E)

theorem gs_conj (E : ℝ) (ξ : E4) : conj (gs E ξ) = gs E ξ := by rw [gs, Complex.conj_ofReal]

section
variable {E E' : ℝ} (hE : 0 < E) (hE' : 0 < E')

include hE in
theorem gs_mul (ξ : E4) : gs E ξ * (((2 * π * ‖ξ‖) ^ 2 + E : ℝ) : ℂ) = 1 := by
  rw [gs, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

include hE in
theorem star_G0op : star (G0op E) = G0op E := by
  rw [G0op, star_fm (BC_gs hE)]
  simp only [gs_conj]

include hE in
theorem star_D0op (j : Fin 4) : star (D0op j E) = -D0op j E := by
  rw [D0op, star_fm (BC_ds hE j), ← neg_one_smul ℂ, fm_smul _ (BC_ds hE j)]
  congr 1; funext ξ
  simp only [ds, map_mul, gs_conj, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

include hE in
theorem comm_G0op_D0op (j : Fin 4) : G0op E * D0op j E = D0op j E * G0op E := by
  rw [G0op, D0op, fm_mul (BC_gs hE) (BC_ds hE j), fm_mul (BC_ds hE j) (BC_gs hE)]
  congr 1; funext ξ; ring

include hE in
theorem comm_D0op (i j : Fin 4) : D0op i E * D0op j E = D0op j E * D0op i E := by
  rw [D0op, D0op, fm_mul (BC_ds hE i) (BC_ds hE j), fm_mul (BC_ds hE j) (BC_ds hE i)]
  congr 1; funext ξ; ring

theorem norm_sq_E4 (ξ : E4) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

include hE in
theorem sum_D0op : ∑ j, D0op j E * D0op j E = (E : ℂ) • (G0op E * G0op E) - G0op E := by
  have h : ∀ j, BC fun ξ => ds j E ξ * ds j E ξ := fun j => (BC_ds hE j).mul (BC_ds hE j)
  have hg : BC fun ξ => gs E ξ * gs E ξ := (BC_gs hE).mul (BC_gs hE)
  simp only [D0op, G0op, fm_mul (BC_ds hE _) (BC_ds hE _), fm_mul (BC_gs hE) (BC_gs hE)]
  rw [Fin.sum_univ_four, fm_add (h 0) (h 1), fm_add ((h 0).add (h 1)) (h 2),
    fm_add (((h 0).add (h 1)).add (h 2)) (h 3), fm_smul _ hg,
    fm_sub (hg.smul _) (BC_gs hE)]
  congr 1; funext ξ
  have h1 := gs_mul hE ξ
  have h2 : (((2 * π * ‖ξ‖) ^ 2 + E : ℝ) : ℂ)
      = (2 * π) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 + (ξ 3 : ℂ) ^ 2) + E := by
    rw [mul_pow, norm_sq_E4]; push_cast; ring
  rw [h2] at h1
  simp only [ds]
  linear_combination (-gs E ξ) * h1 + ((2 * π) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2
    + (ξ 2 : ℂ) ^ 2 + (ξ 3 : ℂ) ^ 2) * gs E ξ * gs E ξ) * Complex.I_sq

include hE hE' in
theorem gs_sub (ξ : E4) : gs E ξ - gs E' ξ = ((E' - E : ℝ) : ℂ) * (gs E ξ * gs E' ξ) := by
  have h1 := gs_mul hE ξ
  have h2 := gs_mul hE' ξ
  push_cast at h1 h2 ⊢
  linear_combination (-gs E ξ) * h2 + gs E' ξ * h1

include hE hE' in
theorem res_G0op : G0op E - G0op E' = ((E' - E : ℝ) : ℂ) • (G0op E * G0op E') := by
  simp only [G0op, fm_mul (BC_gs hE) (BC_gs hE'), fm_smul _ ((BC_gs hE).mul (BC_gs hE')),
    fm_sub (BC_gs hE) (BC_gs hE')]
  congr 1; funext ξ; exact gs_sub hE hE' ξ

include hE hE' in
theorem res_D0op (j : Fin 4) :
    D0op j E - D0op j E' = ((E' - E : ℝ) : ℂ) • (D0op j E * G0op E') := by
  simp only [D0op, G0op, fm_mul (BC_ds hE j) (BC_gs hE'),
    fm_smul _ ((BC_ds hE j).mul (BC_gs hE')), fm_sub (BC_ds hE j) (BC_ds hE' j)]
  congr 1; funext ξ
  have h := gs_sub hE hE' ξ
  simp only [ds]
  linear_combination (2 * π * I * ξ j) * h

/-! ### Product rule -/

include hE in
/-- `∂ⱼG₀ψ = G₀∂ⱼψ` for Schwartz functions -/
theorem D0op_em (j : Fin 4) (ψ : 𝓢(E4, ℂ)) : D0op j E (em ψ) = G0op E (em (∂_{ej j} ψ)) := by
  change Fi (mulOp (ds j E) (Fo (em ψ))) = Fi (mulOp (gs E) (Fo (em (∂_{ej j} ψ))))
  congr 1
  rw [Fo_em, Fo_em, fourier_lineDerivOp_eq]
  have ht : (fun ξ : E4 => inner ℝ ξ (ej j)).HasTemperateGrowth := by fun_prop
  apply Lp.ext
  filter_upwards [coeFn_mulOp (BC_ds hE j) (em (𝓕 ψ)), coeFn_em (𝓕 ψ),
    coeFn_mulOp (BC_gs hE) (em ((2 * π * I) • smulLeftCLM ℂ (inner ℝ · (ej j)) (𝓕 ψ))),
    coeFn_em ((2 * π * I) • smulLeftCLM ℂ (inner ℝ · (ej j)) (𝓕 ψ))] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_apply, smulLeftCLM_apply_apply ht, inner_ej, ds,
    smul_eq_mul, Complex.real_smul]
  ring

/-- `G₀f` as a Schwartz function, for a Schwartz function `f` -/
def Gsch (E : ℝ) (f : 𝓢(E4, ℂ)) : 𝓢(E4, ℂ) := 𝓕⁻ (smulLeftCLM ℂ (gs E) (𝓕 f))

include hE in
theorem G0op_em (f : 𝓢(E4, ℂ)) : G0op E (em f) = em (Gsch E f) := by
  change Fi (mulOp (gs E) (Fo (em f))) = _
  rw [Fo_em, mulOp_em (BC_gs hE) (temperate_gs hE), Fi_em, Gsch]

include hE in
theorem D0op_em' (j : Fin 4) (f : 𝓢(E4, ℂ)) : D0op j E (em f) = em (∂_{ej j} (Gsch E f)) := by
  have h1 : Fo (em (∂_{ej j} (Gsch E f))) = mulOp (ds j E) (Fo (em f)) := by
    rw [Fo_em, Fo_em, fourier_lineDerivOp_eq, Gsch, fourier_fourierInv_eq]
    have ht : (fun ξ : E4 => inner ℝ ξ (ej j)).HasTemperateGrowth := by fun_prop
    apply Lp.ext
    filter_upwards [coeFn_mulOp (BC_ds hE j) (em (𝓕 f)), coeFn_em (𝓕 f),
      coeFn_em ((2 * π * I) • smulLeftCLM ℂ (inner ℝ · (ej j)) (smulLeftCLM ℂ (gs E) (𝓕 f)))]
      with ξ h1 h2 h3
    rw [h1, h2, h3, smul_apply, smulLeftCLM_apply_apply ht,
      smulLeftCLM_apply_apply (temperate_gs hE), inner_ej, ds, smul_eq_mul, Complex.real_smul,
      smul_eq_mul]
    ring
  change Fi (mulOp (ds j E) (Fo (em f))) = _
  rw [← h1, Fi_Fo_apply]

/-- a smooth bounded function with its `j`-th derivative -/
structure DerivPair (j : Fin 4) (W W' : E4 → ℂ) : Prop where
  bc : BC W
  bc' : BC W'
  tg : W.HasTemperateGrowth
  tg' : W'.HasTemperateGrowth
  der : ∀ x, fderiv ℝ W x (ej j) = W' x

theorem lineDeriv_mul {j : Fin 4} {W W' : E4 → ℂ} (h : DerivPair j W W') (F : 𝓢(E4, ℂ)) :
    ∂_{ej j} (smulLeftCLM ℂ W F) = smulLeftCLM ℂ W' F + smulLeftCLM ℂ W (∂_{ej j} F) := by
  ext x
  have hW : DifferentiableAt ℝ W x := h.tg.1.differentiable (by simp) x
  change _ = smulLeftCLM ℂ W' F x + smulLeftCLM ℂ W (∂_{ej j} F) x
  rw [lineDerivOp_apply_eq_fderiv, smulLeftCLM_apply h.tg, fderiv_fun_smul hW F.differentiableAt,
    smulLeftCLM_apply_apply h.tg', smulLeftCLM_apply_apply h.tg,
    lineDerivOp_apply_eq_fderiv, ← h.der x, add_comm]
  rfl

include hE in
/-- `[∂ⱼ, W] = ∂ⱼW` between two free resolvents -/
theorem prod_rule0 {j : Fin 4} {W W' : E4 → ℂ} (h : DerivPair j W W') :
    D0op j E * mulOp W * G0op E - G0op E * mulOp W * D0op j E
      = G0op E * mulOp W' * G0op E := by
  refine ext_em fun f => ?_
  change D0op j E (mulOp W (G0op E (em f))) - G0op E (mulOp W (D0op j E (em f)))
    = G0op E (mulOp W' (G0op E (em f)))
  rw [G0op_em hE, D0op_em' hE, mulOp_em h.bc h.tg, mulOp_em h.bc h.tg, mulOp_em h.bc' h.tg',
    D0op_em hE, lineDeriv_mul h, em_add, map_add, add_sub_cancel_right]

end

end

end BeatLieb.D4
