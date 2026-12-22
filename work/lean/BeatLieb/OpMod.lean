module

public import BeatLieb.OpData
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Modulations and the vanishing traces (T3)

Conjugation with `U = e^{ihxⱼ}` does not change a trace. Its derivative at `h = 0` is `i[xⱼ, ·]`.
This gives `Tr [xⱼ, CᵢHᵢⱼ] = 0` (rule T3 of Step 17) without the unbounded operator `xⱼ`.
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

/-- conjugation with the modulation -/
def cj (j : Fin 3) (h : ℝ) (X : H →L[ℂ] H) : H →L[ℂ] H := O.U j h * X * star (O.U j h)

variable (j : Fin 3) (h : ℝ)

theorem cj_mul (X Y : H →L[ℂ] H) : O.cj j h (X * Y) = O.cj j h X * O.cj j h Y := by
  simp only [cj, mul_assoc]
  rw [← mul_assoc (star (O.U j h)) (O.U j h), O.U_star_mul, one_mul]

theorem cj_sub (X Y : H →L[ℂ] H) : O.cj j h (X - Y) = O.cj j h X - O.cj j h Y := by
  simp only [cj, mul_sub, sub_mul]

theorem cj_neg (X : H →L[ℂ] H) : O.cj j h (-X) = -O.cj j h X := by
  simp only [cj, mul_neg, neg_mul]

theorem cj_smul (c : ℂ) (X : H →L[ℂ] H) : O.cj j h (c • X) = c • O.cj j h X := by
  simp only [cj, mul_smul_comm, smul_mul_assoc]

theorem cj_one : O.cj j h 1 = 1 := by simp only [cj, mul_one, O.U_mul_star]

theorem cj_V : O.cj j h O.V = O.V := by
  rw [cj, V, ← mul_assoc (O.U j h), O.U_φ, mul_assoc O.φ, O.U_φ, ← mul_assoc, mul_assoc,
    O.U_mul_star, mul_one]

theorem cj_V1 (i : Fin 3) : O.cj j h (O.V1 i) = O.V1 i := by
  rw [cj, O.U_V1, mul_assoc, O.U_mul_star, mul_one]

theorem cj_zero (X : H →L[ℂ] H) : O.cj j 0 X = X := by
  simp only [cj, O.U_zero, star_one, one_mul, mul_one]

theorem norm_U_le : ‖O.U j h‖ ≤ 1 := by
  have h1 : ‖O.U j h‖ * ‖O.U j h‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, O.U_star_mul]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (O.U j h)]

theorem norm_cj_le (X : H →L[ℂ] H) : ‖O.cj j h X‖ ≤ ‖X‖ := by
  have h1 := O.norm_U_le j h
  have h2 : ‖star (O.U j h)‖ ≤ 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]; exact h1
  calc ‖O.cj j h X‖ ≤ ‖O.U j h * X‖ * ‖star (O.U j h)‖ := norm_mul_le _ _
    _ ≤ (‖O.U j h‖ * ‖X‖) * 1 := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖X‖) * 1 := by gcongr
    _ = ‖X‖ := by ring

theorem Tr_cj {W : H →L[ℂ] H} (hW : W ∈ TC H) : Tr (O.cj j h W) = Tr W := by
  rw [cj, Tr_comm (TC_mul_left _ hW), ← mul_assoc, O.U_star_mul, one_mul]

section
variable {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
include hα hE

theorem cj_Gam : O.cj j h (O.Gam α E) = 1 - (α : ℂ) • (O.V * O.cj j h (O.G α E)) := by
  rw [Gam, cj_sub, cj_one, cj_smul, cj_mul, cj_V]

theorem cj_Gam' : O.cj j h (O.Gam' α E) = 1 - (α : ℂ) • (O.cj j h (O.G α E) * O.V) := by
  rw [Gam', cj_sub, cj_one, cj_smul, cj_mul, cj_V]

theorem cj_G : O.cj j h (O.G α E)
    = O.G α E + O.cj j h (O.Gam' α E) * (O.M j E h - 1) * O.G α E := by
  have h1 : O.cj j h (O.Gam' α E) * (O.M j E h * O.G0 E) = O.cj j h (O.G α E) := by
    rw [← O.U_G0 j h hE, ← cj, ← cj_mul, O.Gam'_G0 hα hE]
  have h2 : O.cj j h (O.G α E) * O.Gam α E - O.cj j h (O.Gam' α E) * O.G α E
      = O.cj j h (O.G α E) - O.G α E := by
    rw [O.cj_Gam' j h hα hE, Gam]
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
  have h3 : O.cj j h (O.G α E) * O.Gam α E
      = O.cj j h (O.Gam' α E) * O.M j E h * O.G α E := by
    rw [← h1]
    conv_rhs => rw [← O.G0_Gam hα hE]
    simp only [mul_assoc]
  have h4 : O.cj j h (O.G α E) = O.G α E
      + (O.cj j h (O.G α E) * O.Gam α E - O.cj j h (O.Gam' α E) * O.G α E) := by rw [h2]; abel
  rw [h4, h3]
  simp only [mul_sub, sub_mul, mul_one]

theorem tendsto_cj_G : Tendsto (fun h => O.cj j h (O.G α E)) (𝓝 0) (𝓝 (O.G α E)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hM : Tendsto (fun h => ‖O.M j E h - 1‖) (𝓝 0) (𝓝 0) := by
    have := (O.deriv_M j hE).continuousAt.tendsto
    rw [O.M_zero j hE] at this
    exact tendsto_iff_norm_sub_tendsto_zero.mp this
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun h =>
    ‖O.Gam' α E‖ * ‖O.M j E h - 1‖ * ‖O.G α E‖) (fun h => ?_) ?_
  · conv_lhs => rw [O.cj_G j h hα hE, add_sub_cancel_left]
    refine (norm_mul_le _ _).trans ?_
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    exact O.norm_cj_le j h _
  · simpa using (hM.const_mul ‖O.Gam' α E‖).mul_const ‖O.G α E‖

theorem deriv_cj_G : HasDerivAt (fun h => O.cj j h (O.G α E))
    (-(2 * I) • (O.R α E j * O.G α E)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hM := (hasDerivAt_iff_tendsto_slope.mp (O.deriv_M j hE))
  have hg : Tendsto (fun h => O.cj j h (O.Gam' α E)) (𝓝[≠] 0) (𝓝 (O.Gam' α E)) := by
    have h1 := (O.tendsto_cj_G j hα hE).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h2 := ((h1.mul_const O.V).const_smul (α : ℂ)).const_sub (1 : H →L[ℂ] H)
    refine (h2.congr fun h => ?_)
    rw [O.cj_Gam' j h hα hE]
  have h3 := (hg.mul hM).mul_const (O.G α E)
  have h4 : O.Gam' α E * (-(2 * I) • O.D0 j E) * O.G α E
      = -(2 * I) • (O.R α E j * O.G α E) := by
    rw [R, mul_smul_comm, smul_mul_assoc]
  rw [h4] at h3
  refine h3.congr fun h => ?_
  simp only [slope, vsub_eq_sub, sub_zero, O.cj_zero, O.M_zero j hE]
  conv_rhs => rw [O.cj_G j h hα hE, add_sub_cancel_left]
  simp only [mul_smul_comm, smul_mul_assoc]

/-- `[xⱼ, ∂ₖG] = -2 ∂ₖG ∂ⱼG - δⱼₖ G` -/
theorem deriv_cj_L (k : Fin 3) : HasDerivAt (fun h => O.cj j h (O.L α E k))
    (-(2 * I) • (O.L α E k * O.L α E j) - if j = k then I • O.G α E else 0) 0 := by
  have h1 := O.deriv_D0 j k hE
  have h2 : HasDerivAt (fun h => O.cj j h (O.Gam α E))
      (-((α : ℂ) • (O.V * (-(2 * I) • (O.R α E j * O.G α E))))) 0 := by
    have := (((O.deriv_cj_G j hα hE).const_mul O.V).const_smul (α : ℂ)).const_sub
      (1 : H →L[ℂ] H)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
    exact O.cj_Gam j h hα hE
  have h3 := h1.mul h2
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)).congr_deriv ?_
  · exact O.cj_mul j h _ _
  · have e1 : O.D0 j E * O.D0 k E * O.Gam α E = O.D0 k E * O.L α E j := by
      rw [O.comm_D0 j k hE, L, mul_assoc]
    have e2 : O.L α E k * O.L α E j = O.D0 k E * O.L α E j
        - (α : ℂ) • (O.D0 k E * (O.V * (O.R α E j * O.G α E))) := by
      have : O.R α E j * O.G α E = O.G α E * O.L α E j := (O.resAlg hα hE).R_G j
      rw [this]
      conv_lhs => enter [1]; rw [L, Gam]
      simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
    have e3 : O.cj j 0 (O.Gam α E) = O.Gam α E := O.cj_zero j _
    have e4 : O.U j 0 * O.D0 k E * star (O.U j 0) = O.D0 k E := O.cj_zero j _
    rw [e3, e4, e2, sub_mul, smul_mul_assoc, e1]
    by_cases hjk : j = k
    · simp only [hjk, ite_true, smul_mul_assoc, O.G0_Gam hα hE, mul_neg, mul_smul_comm]
      module
    · simp only [hjk, ite_false, zero_mul, mul_neg, mul_smul_comm]
      module

/-- `[xⱼ, Cᵢ]`, formula (6.2) of the paper -/
theorem deriv_cj_C (i : Fin 3) : HasDerivAt (fun h => O.cj j h ((O.resAlg hα hE).C i))
    (I • (O.resAlg hα hE).dC i j) 0 := by
  set A := O.resAlg hα hE with hA
  have hG := O.deriv_cj_G j hα hE
  have h1 := ((hG.mul_const (A.v1 i)).mul hG).neg
  have h0 : ∀ h, O.cj j h (A.v1 i) = A.v1 i := fun h => by
    change O.cj j h ((α : ℂ) • O.V1 i) = (α : ℂ) • O.V1 i
    rw [cj_smul, cj_V1]
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)).congr_deriv ?_
  · change O.cj j h (-(A.G * A.v1 i * A.G)) = _
    rw [cj_neg, cj_mul, cj_mul, h0]; rfl
  · have e : O.R α E j * O.G α E = O.G α E * O.L α E j := A.R_G j
    rw [O.cj_zero]
    conv_lhs => enter [1, 2]; rw [e]
    change _ = I • (-(2 : ℂ) • (-(O.G α E * A.v1 i * O.G α E) * O.L α E j
      + O.R α E j * -(O.G α E * A.v1 i * O.G α E)))
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    module

/-- `[xⱼ, ∂ₖCᵢ]` -/
theorem deriv_cj_K' (i k : Fin 3) : HasDerivAt (fun h => O.cj j h ((O.resAlg hα hE).K' i k))
    (I • (O.resAlg hα hE).dK' i k j) 0 := by
  set A := O.resAlg hα hE with hA
  have hG := O.deriv_cj_G j hα hE
  have hL := O.deriv_cj_L j hα hE k
  have h1 := ((hL.mul_const (A.v1 i)).mul hG).neg
  have h0 : ∀ h, O.cj j h (A.v1 i) = A.v1 i := fun h => by
    change O.cj j h ((α : ℂ) • O.V1 i) = (α : ℂ) • O.V1 i
    rw [cj_smul, cj_V1]
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)).congr_deriv ?_
  · change O.cj j h (-(A.L k * A.v1 i * A.G)) = _
    rw [cj_neg, cj_mul, cj_mul, h0]; rfl
  · have e : O.R α E j * O.G α E = O.G α E * O.L α E j := A.R_G j
    rw [O.cj_zero, O.cj_zero]
    conv_lhs => enter [1, 2]; rw [e]
    change _ = I • (-(if j = k then -(O.G α E * A.v1 i * O.G α E) else 0)
      - (2 : ℂ) • (-(O.L α E k * A.v1 i * O.G α E) * O.L α E j
        + O.L α E k * -(O.L α E j * A.v1 i * O.G α E)))
    by_cases hjk : j = k
    · simp only [hjk, ite_true, mul_neg, neg_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_assoc]
      module
    · simp only [hjk, ite_false, mul_neg, neg_mul, sub_zero, mul_smul_comm, smul_mul_assoc,
        mul_assoc]
      module

/-- a trace class operator that is differentiable under modulation, in the strong sense of `TrDiff` -/
theorem trDiff_cj_C (i : Fin 3) : TrDiff (fun h => O.cj j h ((O.resAlg hα hE).C i))
    (I • (O.resAlg hα hE).dC i j) 0 := by
  have hM := O.deriv_M j hE
  have hG := O.deriv_cj_G j hα hE
  have hr := ((hG.const_mul O.V).const_smul (α : ℂ)).const_sub (1 : H →L[ℂ] H)
  have hl := ((hG.mul_const O.V).const_smul (α : ℂ)).const_sub (1 : H →L[ℂ] H)
  have h1 := ((TrDiff.const (O.tc_V1 i hE) 0).mul_left ((hl.mul hM).const_smul (-(α : ℂ)))).mul_right
    (hM.mul hr)
  refine (h1.congr_fun fun h => ?_).congr_deriv (O.deriv_cj_C j hα hE i)
  have e1 : (O.resAlg hα hE).C i
      = -(α : ℂ) • (O.Gam' α E * O.G0 E * O.V1 i * O.G0 E * O.Gam α E) := by
    change -(O.G α E * ((α : ℂ) • O.V1 i) * O.G α E) = _
    rw [O.Gam'_G0 hα hE, mul_assoc _ (O.G0 E), O.G0_Gam hα hE]
    simp only [mul_smul_comm, smul_mul_assoc, neg_smul]
  have e2 : O.cj j h (O.G0 E) = O.M j E h * O.G0 E := O.U_G0 j h hE
  have e3 : O.cj j h (O.G0 E) = O.G0 E * O.M j E h := O.U_G0' j h hE
  rw [e1]
  simp only [cj_smul, cj_mul, cj_V1]
  rw [O.cj_Gam j h hα hE, O.cj_Gam' j h hα hE]
  conv_lhs => enter [2, 1, 2]; rw [e3]
  rw [e2]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_mul_assoc, mul_assoc]

/-- **rule T3**: `Tr [xⱼ, CᵢHᵢⱼ] = 0` -/
theorem T3 (i : Fin 3) : Tr ((O.resAlg hα hE).dC i j * (O.resAlg hα hE).Hc i j
    + (O.resAlg hα hE).C i * (O.resAlg hα hE).dH i j) = 0 := by
  set A := O.resAlg hα hE with hA
  have hH : HasDerivAt (fun h => O.cj j h (A.Hc i j)) (I • A.dH i j) 0 := by
    refine (((O.deriv_cj_K' j hα hE j i).sub (O.deriv_cj_K' j hα hE i j)).congr_of_eventuallyEq
      (Eventually.of_forall fun h => ?_)).congr_deriv ?_
    · exact O.cj_sub j h _ _
    · rw [ResAlg.dH, smul_sub]
  have h1 := ((O.trDiff_cj_C j hα hE i).mul_right hH).hasDerivAt_Tr
  have h2 : (fun h => Tr (O.cj j h (A.C i) * O.cj j h (A.Hc i j)))
      = fun _ => Tr (A.C i * A.Hc i j) := by
    funext h
    rw [← cj_mul, O.Tr_cj j h (TC_mul_right _ (A.C_mem i))]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  rw [O.cj_zero, O.cj_zero, smul_mul_assoc, mul_smul_comm, ← smul_add, map_smul, smul_eq_mul] at h3
  exact (mul_eq_zero.mp h3).resolve_left Complex.I_ne_zero

/-- **Step 19** for the resolvent: `a = s - f/4`. -/
theorem step19 : ∑ i, ∑ j, (O.resAlg hα hE).a i j
    = ∑ i, ∑ j, (O.resAlg hα hE).s i j - 1 / 4 * ∑ i, (O.resAlg hα hE).f i :=
  (O.resAlg hα hE).main_identity fun i j => by rw [O.T3 j hα hE i, Complex.zero_re]

end

end OpData

end

end BeatLieb
