module

public import BeatLieb.OpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lemma 3 of `proof.tex` (Step 20)

Along the ray `t ↦ (tα, tE)` the function `t f(tα, tE)` has the derivative
`-4 ∑ Tr Cᵢ∂ᵢ G ∂ⱼCⱼ = 4 Tr (X G X*) ≥ 0`, `X = ∑ᵢ Cᵢ∂ᵢ`.
-/

@[expose] public section

namespace BeatLieb

open Filter Topology

noncomputable section

universe u

namespace OpData

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (O : OpData H)

/-- `∑ G∂ⱼ∂ⱼG = -G + G(αV+E)G` -/
theorem sum_RL {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    ∑ j, O.R α E j * O.L α E j = -O.G α E + ((α : ℂ) • (O.G α E * O.V * O.G α E)
      + (E : ℂ) • (O.G α E * O.G α E)) := by
  have h1 : ∑ j, O.R α E j * O.L α E j
      = O.Gam' α E * (∑ j, O.D0 j E * O.D0 j E) * O.Gam α E := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [R, L, mul_assoc]
  rw [h1, O.sum_D0 hE, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    O.Gam'_G0 hα hE, mul_assoc (O.G α E), O.G0_Gam hα hE]
  have h2 : O.G α E * O.Gam α E = O.G α E - (α : ℂ) • (O.G α E * O.V * O.G α E) := by
    simp only [Gam, mul_sub, mul_one, mul_smul_comm, mul_assoc]
  rw [h2]; abel

theorem _root_.BeatLieb.TrDiff.smul_fun {W : ℝ → H →L[ℂ] H} {W' : H →L[ℂ] H} {t₀ : ℝ}
    (hW : TrDiff W W' t₀) {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' t₀) :
    TrDiff (fun t => c t • W t) (c' • W t₀ + c t₀ • W') t₀ := by
  have h := hW.mul_left (hc.smul_const (1 : H →L[ℂ] H))
  simpa only [smul_mul_assoc, one_mul] using h

section
variable {α E l : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (hl : 0 < l)
include hα hE hl

/-- the derivative of `t ↦ Tr CᵢCᵢ` along the ray, summed over `i` -/
theorem hasDerivAt_f : HasDerivAt (fun t => O.f (t * α) (t * E))
    ((-2 * O.f (l * α) (l * E)
      - 4 * ∑ i, ∑ j, (O.resAlg (mul_nonneg hl.le hα) (mul_pos hl hE)).a i j) / l) l := by
  have c := ray hα hE hl
  have hα' := mul_nonneg hl.le hα
  have hE' := mul_pos hl hE
  set A := O.resAlg hα' hE' with hA
  set G := O.G (l * α) (l * E) with hG
  set dG := -((α : ℂ) • (G * O.V * G) + (E : ℂ) • (G * G)) with hdG
  have hs : HasDerivAt (fun t : ℝ => ((t * α : ℝ) : ℂ)) (α : ℂ) l := c.da.ofReal_comp
  have hW : ∀ i, TrDiff (fun t => ((t * α : ℝ) : ℂ) •
      (O.G (t * α) (t * E) * O.V1 i * O.G (t * α) (t * E)))
      ((α : ℂ) • (G * O.V1 i * G)
        + ((l * α : ℝ) : ℂ) • (dG * O.V1 i * G + G * O.V1 i * dG)) l := fun i =>
    (O.trDiff_GWG c (O.tc_V1 i)).smul_fun hs
  -- `l W' = Cᵢ + ∑ (Rⱼ ∂ⱼCᵢ + Cᵢ∂ⱼ Lⱼ)`
  have hldG : (l : ℂ) • dG = -(G + ∑ j, A.R j * A.L j) := by
    have h := O.sum_RL hα' hE'
    change (l : ℂ) • dG = -(G + ∑ j, O.R (l * α) (l * E) j * O.L (l * α) (l * E) j)
    rw [h, hdG]; push_cast; module
  have hlW : ∀ i, (l : ℂ) • ((α : ℂ) • (G * O.V1 i * G)
      + ((l * α : ℝ) : ℂ) • (dG * O.V1 i * G + G * O.V1 i * dG))
      = A.C i + ∑ j, (A.R j * A.K' i j + A.K i j * A.L j) := fun i => by
    have e1 : (l : ℂ) • ((α : ℂ) • (G * O.V1 i * G)
        + ((l * α : ℝ) : ℂ) • (dG * O.V1 i * G + G * O.V1 i * dG))
        = G * A.v1 i * G + (((l : ℂ) • dG) * A.v1 i * G + G * A.v1 i * ((l : ℂ) • dG)) := by
      change _ = G * (((l * α : ℝ) : ℂ) • O.V1 i) * G
        + (((l : ℂ) • dG) * (((l * α : ℝ) : ℂ) • O.V1 i) * G
          + G * (((l * α : ℝ) : ℂ) • O.V1 i) * ((l : ℂ) • dG))
      simp only [mul_smul_comm, smul_mul_assoc]
      push_cast
      module
    have e2 : ∑ j, (A.R j * A.K' i j + A.K i j * A.L j)
        = -((∑ j, A.R j * A.L j) * A.v1 i * G + G * A.v1 i * ∑ j, A.R j * A.L j) := by
      have e6 : ∀ j, A.R j * A.K' i j = -(A.R j * A.L j * A.v1 i * G) := fun j => by
        change A.R j * -(A.L j * A.v1 i * G) = _
        simp only [mul_neg, mul_assoc]
      have e7 : ∀ j, A.K i j * A.L j = -(G * A.v1 i * (A.R j * A.L j)) := fun j => by
        change -(G * A.v1 i * A.R j) * A.L j = _
        simp only [neg_mul, mul_assoc]
      simp only [e6, e7, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul,
        Finset.mul_sum, neg_add]
    rw [e1, hldG, e2]
    change _ = -(G * A.v1 i * G) + _
    simp only [neg_mul, mul_neg, add_mul, mul_add, neg_add]
    abel
  have hf : ∀ i, HasDerivAt (fun t => (Tr (((t * α : ℝ) : ℂ) •
      (O.G (t * α) (t * E) * O.V1 i * O.G (t * α) (t * E)) * ((t * α : ℝ) : ℂ) •
      (O.G (t * α) (t * E) * O.V1 i * O.G (t * α) (t * E)))).re)
      ((-2 * A.f i - 4 * ∑ j, A.a i j) / l) l := fun i => by
    have h1 := ((hW i).mul_right (hW i).der).hasDerivAt_Tr
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt l h1
    refine h2.congr_deriv ?_
    set W' := (α : ℂ) • (G * O.V1 i * G)
      + ((l * α : ℝ) : ℂ) • (dG * O.V1 i * G + G * O.V1 i * dG) with hW'
    have e0 : ((l * α : ℝ) : ℂ) • (G * O.V1 i * G) = -A.C i := by
      change _ = - -(G * (((l * α : ℝ) : ℂ) • O.V1 i) * G)
      simp only [neg_neg, mul_smul_comm, smul_mul_assoc]
    change (Tr (W' * ((l * α : ℝ) : ℂ) • (G * O.V1 i * G)
      + ((l * α : ℝ) : ℂ) • (G * O.V1 i * G) * W')).re = _
    rw [e0, map_add, mul_neg, neg_mul, map_neg, map_neg, ← A.cyc i W', eq_div_iff hl.ne']
    have e3 : (Tr (A.C i * W')).re * l = A.f i + 2 * ∑ j, A.a i j := by
      have e4 : (Tr (A.C i * W')).re * l = (Tr (A.C i * ((l : ℂ) • W'))).re := by
        rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
      have e5 : ∀ j, (Tr (A.C i * (A.R j * A.K' i j))).re = A.a i j := fun j => by
        rw [← ResAlg.re_Tr_star (TC_mul_right _ (A.C_mem i))]
        simp only [star_mul, A.star_C, A.star_R, A.star_K', neg_mul, mul_neg, neg_neg]
        rw [← A.cyc, ResAlg.a, mul_assoc]
      rw [e4, hlW, mul_add, map_add, Complex.add_re, Finset.mul_sum, map_sum, Complex.re_sum,
        ResAlg.f, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, map_add, Complex.add_re, e5, ← mul_assoc, ← ResAlg.a]; ring
    simp only [Complex.add_re, Complex.neg_re]
    linarith
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hf i
  refine h3.congr_deriv ?_
  rw [O.f_eq hα' hE', ← Finset.sum_div]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]

/-- **Lemma 3**: `d/dt (t f(tα, tE)) = -4s`, and this is nonnegative. -/
theorem lemma3 : ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t => t * O.f (t * α) (t * E)) d l := by
  have hα' := mul_nonneg hl.le hα
  have hE' := mul_pos hl hE
  refine ⟨-4 * ∑ i, ∑ j, (O.resAlg hα' hE').s i j, ?_, ?_⟩
  · have := (O.resAlg hα' hE').s_nonpos (O.re_inner_G_nonneg hα' hE')
    linarith
  · refine ((hasDerivAt_id l).mul (O.hasDerivAt_f hα hE hl)).congr_deriv ?_
    have h1 := O.step19 hα' hE'
    rw [← O.f_eq hα' hE'] at h1
    simp only [id, one_mul]
    field_simp
    linarith

end

/-- `t ↦ t f(tα, tE)` is nondecreasing on `(0,∞)`. -/
theorem monotone_ray {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    MonotoneOn (fun t => t * O.f (t * α) (t * E)) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro t ht
    obtain ⟨d, -, hd⟩ := O.lemma3 hα hE ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    obtain ⟨d, -, hd⟩ := O.lemma3 hα hE ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    obtain ⟨d, h0, hd⟩ := O.lemma3 hα hE ht
    rwa [hd.deriv]

theorem f_nonneg {α E : ℝ} (hα : 0 ≤ α) (hE : 0 < E) : 0 ≤ O.f α E := by
  rw [O.f_eq hα hE]
  refine Finset.sum_nonneg fun i _ => ?_
  refine Tr_re_nonneg (TC_mul_right _ ((O.resAlg hα hE).C_mem i)) fun x => ?_
  have h : ∀ y : H, (inner ℂ y y).re = ‖y‖ ^ 2 := fun y => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [mul_ap, ← inner_star_left, (O.resAlg hα hE).star_C, h]
  positivity

end OpData

end

end BeatLieb
