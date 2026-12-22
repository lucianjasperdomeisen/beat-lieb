module

public import BeatLieb.OpN

/-!
# Lemma 2 of `proof.tex`

`N = G - G₀ + αG₀VG₀`, `D = Tr N`. Along the ray `t ↦ (tα, tE)` one has `2tD' - D = f`.

The paper uses translations and dilations. Here the same identity comes from the invariance of
`Tr (∂ⱼG - ∂ⱼG₀ + α∂ⱼG₀VG₀)` under modulations, for `j = 1, 2, 3`.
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

/-! ### The modulation identity -/

section
variable (j : Fin 3) {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E)

/-- `Xⱼ = ∂ⱼG∂ⱼG - ∂ⱼ²G₀² + α∂ⱼ²G₀²VG₀ + α∂ⱼG₀V∂ⱼG₀²` -/
def X (α E : ℝ) : H →L[ℂ] H := O.L α E j * O.L α E j - O.D0 j E * O.D0 j E
  + (α : ℂ) • (O.D0 j E * O.D0 j E * O.V * O.G0 E)
  + (α : ℂ) • (O.D0 j E * O.V * (O.D0 j E * O.G0 E))

include hα hE

theorem trDiff_W : TrDiff
    (fun h => O.cj j h (O.L α E j - O.D0 j E + (α : ℂ) • (O.D0 j E * O.V * O.G0 E)))
    (-I • (O.N α E + (2 : ℂ) • O.X j α E)) 0 := by
  have hM := O.deriv_M j hE
  have hG := O.deriv_cj_G j hα hE
  have hL := O.deriv_cj_L j hα hE j
  have hD := O.deriv_cj_L j le_rfl hE j
  have hG0 := O.deriv_cj_G j le_rfl hE
  simp only [L_zero, R_zero, G_zero, ite_true] at hD hG0 hL
  have hl := ((hG.mul_const O.V).const_smul (α : ℂ)).const_sub (1 : H →L[ℂ] H)
  have h1 := ((TrDiff.const (O.tc_V hE) 0).mul_left
    ((((hD.mul_const O.V).mul hl).mul hM).const_smul ((α : ℂ) ^ 2))).mul_right hM
  have hd := (hL.sub hD).add (((hD.mul_const O.V).mul hG0).const_smul (α : ℂ))
  refine (h1.congr_fun fun h => ?_).congr_deriv ((hd.congr_of_eventuallyEq
    (Eventually.of_forall fun h => ?_)).congr_deriv ?_)
  · have e1 : O.L α E j - O.D0 j E + (α : ℂ) • (O.D0 j E * O.V * O.G0 E)
        = ((α : ℂ) ^ 2) • (O.D0 j E * O.V * O.Gam' α E * (O.G0 E * O.V * O.G0 E)) := by
      have h1 : O.L α E j - O.D0 j E + (α : ℂ) • (O.D0 j E * O.V * O.G0 E)
          = (α : ℂ) • (O.D0 j E * O.V * (O.G0 E - O.G α E)) := by
        rw [L, Gam]
        simp only [mul_sub, mul_one, mul_smul_comm, mul_assoc]; module
      rw [h1, O.G0_sub_G hα hE]
      conv_lhs => rw [← O.Gam'_G0 hα hE]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      module
    have e2 : O.cj j h (O.G0 E) = O.M j E h * O.G0 E := O.U_G0 j h hE
    have e3 : O.cj j h (O.G0 E) = O.G0 E * O.M j E h := O.U_G0' j h hE
    rw [e1]
    simp only [cj_smul, cj_mul, cj_V]
    rw [O.cj_Gam' j h hα hE]
    conv_lhs => enter [2, 2, 2]; rw [e3]
    rw [e2]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_mul_assoc, mul_assoc]
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply]
    simp only [cj, mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc]
    have e : ∀ A B C : H →L[ℂ] H, O.U j h * (A * B * C) * star (O.U j h)
        = O.cj j h A * O.cj j h B * O.cj j h C := fun A B C => by rw [← cj_mul, ← cj_mul]; rfl
    rw [e, cj_V]; rfl
  · simp only [cj_zero, X, N]
    simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_assoc]
    module

/-- `Tr Xⱼ = -½ Tr N` for each `j` -/
theorem X_mem : O.X j α E ∈ TC H := by
  have h := (O.trDiff_W j hα hE).mem'
  have h2 : O.X j α E = (I / 2) • (-I • (O.N α E + (2 : ℂ) • O.X j α E))
      - (1 / 2 : ℂ) • O.N α E := by
    have hI : (I / 2) * -I = 1 / 2 := by
      rw [mul_neg, div_mul_eq_mul_div, Complex.I_mul_I]; norm_num
    rw [smul_smul, hI]; module
  rw [h2]
  exact sub_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ (O.N_mem hα hE))

theorem Tr_X : Tr (O.X j α E) = -(1 / 2) * Tr (O.N α E) := by
  have h1 := (O.trDiff_W j hα hE).hasDerivAt_Tr
  have hW : O.L α E j - O.D0 j E + (α : ℂ) • (O.D0 j E * O.V * O.G0 E) ∈ TC H := by
    have := (O.trDiff_W j hα hE).mem.self_of_nhds
    simpa only [cj_zero] using this
  have h2 : (fun h => Tr (O.cj j h
      (O.L α E j - O.D0 j E + (α : ℂ) • (O.D0 j E * O.V * O.G0 E))))
      = fun _ => Tr (O.L α E j - O.D0 j E + (α : ℂ) • (O.D0 j E * O.V * O.G0 E)) := by
    funext h; exact O.Tr_cj j h hW
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  rw [map_smul, smul_eq_mul] at h3
  have h4 := (mul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [map_add, map_smul, smul_eq_mul] at h4
  linear_combination (1 / 2 : ℂ) * h4

/-- `Zⱼ = [∂ⱼ,G]∂ⱼG + αG₀V₁ⱼG₀∂ⱼG₀` -/
theorem re_Tr_Z : (Tr ((O.resAlg hα hE).C j * O.L α E j
    + (α : ℂ) • (O.G0 E * O.V1 j * O.G0 E * O.D0 j E))).re = 1 / 2 * (O.resAlg hα hE).f j := by
  set A := O.resAlg hα hE with hA
  have h1 : (Tr (A.C j * O.L α E j)).re = 1 / 2 * A.f j := by
    have e1 : (Tr (A.C j * A.L j)).re = -(Tr (A.C j * A.R j)).re := by
      rw [← ResAlg.re_Tr_star (TC_mul_right _ (A.C_mem j)), star_mul, A.star_C, A.star_L,
        neg_mul, map_neg, Complex.neg_re, ← A.cyc]
    have e2 : A.f j = (Tr (A.C j * A.L j)).re - (Tr (A.C j * A.R j)).re := by
      rw [ResAlg.f, ← Complex.sub_re, ← map_sub, ← mul_sub, A.L_eq j]
      congr 3; abel
    change (Tr (A.C j * A.L j)).re = _
    linarith
  have h2 : (Tr (O.G0 E * O.V1 j * O.G0 E * O.D0 j E)).re = 0 := by
    have hW := O.tc_V1 j hE
    have e1 : (Tr (O.G0 E * O.V1 j * O.G0 E * O.D0 j E)).re
        = -(Tr (O.G0 E * O.V1 j * O.G0 E * O.D0 j E)).re := by
      conv_lhs => rw [← ResAlg.re_Tr_star (TC_mul_right _ hW)]
      rw [Tr_comm hW]
      simp only [star_mul, O.star_G0 hE, O.star_V1, O.star_D0 _ hE, neg_mul, map_neg,
        Complex.neg_re, mul_assoc]
    linarith
  rw [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, h1, h2]
  ring

end

/-- **Lemma 2**: `2tD' - D = f` along the ray `t ↦ (tα, tE)`. -/
theorem lemma2 {α E l : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (hl : 0 < l) :
    HasDerivAt (fun t => O.D (t * α) (t * E))
      ((O.D (l * α) (l * E) + O.f (l * α) (l * E)) / (2 * l)) l := by
  have c := ray hα hE hl
  have hα' := mul_nonneg hl.le hα
  have hE' := mul_pos hl hE
  have h1 := (O.trDiff_N c).hasDerivAt_Tr
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt l h1
  refine h2.congr_deriv ?_
  set N' := -((α : ℂ) • (O.G (l * α) (l * E) * O.V * O.G (l * α) (l * E))
          + (E : ℂ) • (O.G (l * α) (l * E) * O.G (l * α) (l * E)))
        + (E : ℂ) • (O.G0 (l * E) * O.G0 (l * E))
        + ((α : ℂ) • (O.G0 (l * E) * O.V * O.G0 (l * E))
          - (((l * α : ℝ) : ℂ) * E) • (O.G0 (l * E) * O.G0 (l * E) * O.V * O.G0 (l * E)
            + O.G0 (l * E) * O.V * (O.G0 (l * E) * O.G0 (l * E)))) with hN'
  set A := O.resAlg hα' hE' with hA
  have key : (l : ℂ) • N' = -O.N (l * α) (l * E) - ∑ j, O.X j (l * α) (l * E)
      + ∑ j, (A.C j * O.L (l * α) (l * E) j + ((l * α : ℝ) : ℂ) •
        (O.G0 (l * E) * O.V1 j * O.G0 (l * E) * O.D0 j (l * E))) := by
    have hZ : ∀ j, A.C j * O.L (l * α) (l * E) j + ((l * α : ℝ) : ℂ) •
        (O.G0 (l * E) * O.V1 j * O.G0 (l * E) * O.D0 j (l * E))
        = O.X j (l * α) (l * E) - (O.R (l * α) (l * E) j * O.L (l * α) (l * E) j
          - O.D0 j (l * E) * O.D0 j (l * E)
          + ((l * α : ℝ) : ℂ) • (O.D0 j (l * E) * O.D0 j (l * E) * O.V * O.G0 (l * E))
          + ((l * α : ℝ) : ℂ) • (O.G0 (l * E) * O.V * (O.D0 j (l * E) * O.D0 j (l * E)))) :=
      fun j => by
        have e1 : A.C j = O.L (l * α) (l * E) j - O.R (l * α) (l * E) j := by
          have : O.L (l * α) (l * E) j = O.R (l * α) (l * E) j + A.C j := A.L_eq j
          rw [this]; abel
        rw [e1, X, ← O.prod_V j hE', ← O.comm_G0_D0 j hE']
        simp only [V, sub_mul, mul_assoc]
        module
    have h3 := O.sum_RL hα' hE'
    have h4 := O.sum_D0 hE'
    simp only [hZ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, h3, h4]
    rw [hN', N]
    push_cast
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  have h5 : (Tr N').re * l = (Tr ((l : ℂ) • N')).re := by
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
  change (Tr N').re = _
  rw [eq_div_iff (by positivity)]
  have h6 : (Tr ((l : ℂ) • N')).re = 1 / 2 * O.D (l * α) (l * E)
      + 1 / 2 * O.f (l * α) (l * E) := by
    have hz : (∑ j, Tr (A.C j * O.L (l * α) (l * E) j + ((l * α : ℝ) : ℂ) •
        (O.G0 (l * E) * O.V1 j * O.G0 (l * E) * O.D0 j (l * E)))).re
        = 1 / 2 * O.f (l * α) (l * E) := by
      rw [Complex.re_sum, O.f_eq hα' hE', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => O.re_Tr_Z j hα' hE'
    have hx : (∑ j, Tr (O.X j (l * α) (l * E))).re = -(3 / 2) * O.D (l * α) (l * E) := by
      simp only [O.Tr_X _ hα' hE', Finset.sum_const, Finset.card_univ, Fintype.card_fin, D]
      simp only [nsmul_eq_mul, Complex.mul_re]
      norm_num
      ring
    rw [key, map_add, map_sub, map_neg, map_sum, map_sum, Complex.add_re, Complex.sub_re,
      Complex.neg_re, hz, hx, ← D]
    ring
  linarith

end OpData

end

end BeatLieb
