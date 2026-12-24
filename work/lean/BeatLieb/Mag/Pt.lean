module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Kato's inequality for smooth functions

`u` is a smooth function with compact support on `ℝ^d` with values in a complex inner product space `F`,
and `D_j u = ∂_j u - i A_j u` with symmetric `A_j(x)`. The *jet* of `u` is `(√E u, b u, D₁u, …, D_d u)`.
For a complex function `g` and `ε > 0` put

`q = √(|u|² + ε²)`, `w = q - ε - Re g`, `φ = p(w)`, `ψ = (φ/q) u`

with a smooth step function `p`. Then `E p(w) w ≤ Re⟨jet ψ, jet u⟩ - Re⟨jet₀ φ, jet₀ g⟩` at every point,
where `jet₀` is the jet without a field. No derivative of `A` and no weak derivative occurs.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real
open scoped ContDiff

noncomputable section

/-- `ℝ^d` -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- the partial derivative `∂_j u` -/
def pt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (j : Fin d) (u : Rd d → W) (x : Rd d) : W :=
  fderiv ℝ u x (EuclideanSpace.single j 1)

/-- smooth functions with compact support -/
structure Ts {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (u : Rd d → W) : Prop where
  sm : ContDiff ℝ ∞ u
  cs : HasCompactSupport u

theorem Ts.diff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : Rd d → W} (hu : Ts u) :
    Differentiable ℝ u := hu.sm.differentiable (by simp)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ### Algebra at a point -/

theorem kato_pt (U D : F) {q f : ℝ} (f' : ℝ) (hq : 0 < q) (hU : ‖U‖ ≤ q) (hf : 0 ≤ f) :
    f' * ((⟪U, D⟫).re / q) ≤
      (⟪((f / q : ℝ) : ℂ) • D + ((f' / q - f * ((⟪U, D⟫).re / q) / q ^ 2 : ℝ) : ℂ) • U, D⟫).re := by
  set r := (⟪U, D⟫).re with hr
  have h1 : r ^ 2 ≤ q ^ 2 * ‖D‖ ^ 2 := by
    have h2 : |r| ≤ q * ‖D‖ := (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm U D).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _)))
    calc r ^ 2 = |r| ^ 2 := (sq_abs _).symm
      _ ≤ (q * ‖D‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by ring
  have h3 : (⟪D, D⟫).re = ‖D‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h3, ← hr]
  have h4 : f / q * ‖D‖ ^ 2 + (f' / q - f * (r / q) / q ^ 2) * r - f' * (r / q)
      = f / q ^ 3 * (q ^ 2 * ‖D‖ ^ 2 - r ^ 2) := by field_simp; ring
  have h5 : 0 ≤ f / q ^ 3 * (q ^ 2 * ‖D‖ ^ 2 - r ^ 2) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem norm_pt (U D : F) {q f ε : ℝ} (f' : ℝ) (hε : 0 < ε) (hq : ε ≤ q) (hU : ‖U‖ ≤ q) (hf : 0 ≤ f)
    (hf1 : f ≤ 1) :
    ‖((f / q : ℝ) : ℂ) • D + ((f' / q - f * ((⟪U, D⟫).re / q) / q ^ 2 : ℝ) : ℂ) • U‖
      ≤ |f'| + 2 / ε * ‖D‖ := by
  have hq0 : 0 < q := hε.trans_le hq
  set r := (⟪U, D⟫).re with hr
  have h2 : |r| ≤ q * ‖D‖ := (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm U D).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _)))
  have h3 : f / q ≤ 1 / ε := div_le_div₀ zero_le_one hf1 hε hq
  have h4 : |f' / q - f * (r / q) / q ^ 2| * q ≤ |f'| + 1 / ε * ‖D‖ := by
    have h5 : |f' / q - f * (r / q) / q ^ 2| ≤ |f'| / q + f * |r| / q ^ 3 := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos hq0, abs_div, abs_mul, abs_div, abs_of_nonneg hf, abs_of_pos hq0,
        abs_of_pos (by positivity : 0 < q ^ 2)]
      field_simp
    calc _ ≤ (|f'| / q + f * |r| / q ^ 3) * q := mul_le_mul_of_nonneg_right h5 hq0.le
      _ = |f'| + f / q * (|r| / q) := by field_simp
      _ ≤ |f'| + 1 / ε * ‖D‖ := by
          refine add_le_add_right (mul_le_mul h3 ?_ (by positivity) (by positivity)) _
          rw [div_le_iff₀ hq0, mul_comm]; exact h2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ f / q)]
  have h6 : f / q * ‖D‖ ≤ 1 / ε * ‖D‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have h7 : |f' / q - f * (r / q) / q ^ 2| * ‖U‖ ≤ |f' / q - f * (r / q) / q ^ 2| * q :=
    mul_le_mul_of_nonneg_left hU (abs_nonneg _)
  have h8 : 2 / ε * ‖D‖ = 1 / ε * ‖D‖ + 1 / ε * ‖D‖ := by ring
  linarith

/-! ### The step function -/

/-- `p = 0` on `(-∞,0]`, `0 < p ≤ 1` on `(0,∞)`, `0 ≤ p' ≤ L` -/
theorem exists_L : ∃ L : ℝ, 0 ≤ L ∧ (∀ t, 0 ≤ deriv smoothTransition t ∧ deriv smoothTransition t ≤ L) ∧
    ∀ t, smoothTransition t ≤ L * |t| := by
  have h0 : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have h1 : ∀ t, 0 ≤ deriv smoothTransition t := fun t => smoothTransition.monotone.deriv_nonneg
  have h2 : ∀ t, deriv smoothTransition t ≤ |L| := fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (le_abs_self _).trans ((hL t ht).trans (le_abs_self _))
    · have h3 : deriv smoothTransition t = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · have h4 : smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds ht] with s hs using smoothTransition.zero_of_nonpos (le_of_lt hs)
          rw [h4.deriv_eq, deriv_const]
        · have h4 : smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds ht] with s hs using smoothTransition.one_of_one_le (le_of_lt hs)
          rw [h4.deriv_eq, deriv_const]
      rw [h3]; exact abs_nonneg _
  refine ⟨|L|, abs_nonneg _, fun t => ⟨h1 t, h2 t⟩, fun t => ?_⟩
  have h3 := Convex.norm_image_sub_le_of_norm_deriv_le (f := smoothTransition) (C := |L|)
    (s := Set.univ) (x := 0) (y := t) (fun x _ => h0 x)
    (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (h1 x)]; exact h2 x) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  rw [smoothTransition.zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  exact (le_abs_self _).trans h3

/-! ### The functions `q, w, φ, ψ` -/

/-- `q = √(|u|² + ε²)` -/
def qe (ε : ℝ) (u : Rd d → F) (x : Rd d) : ℝ := √(‖u x‖ ^ 2 + ε ^ 2)

/-- `w = q - ε - Re g` -/
def we (ε : ℝ) (u : Rd d → F) (g : Rd d → ℂ) (x : Rd d) : ℝ := qe ε u x - ε - (g x).re

/-- `φ = p(w)` -/
def fe (ε : ℝ) (u : Rd d → F) (g : Rd d → ℂ) (x : Rd d) : ℝ := smoothTransition (we ε u g x)

/-- `ψ = (φ/q) u` -/
def pe (ε : ℝ) (u : Rd d → F) (g : Rd d → ℂ) (x : Rd d) : F :=
  ((fe ε u g x / qe ε u x : ℝ) : ℂ) • u x

section
variable {ε : ℝ} (hε : 0 < ε) (u : Rd d → F) (g : Rd d → ℂ) (x : Rd d)

omit [InnerProductSpace ℂ F] in
theorem qe_ge : ε ≤ qe ε u x := by
  rw [qe]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖u x‖])

omit [InnerProductSpace ℂ F] in
theorem norm_le_qe : ‖u x‖ ≤ qe ε u x := by
  rw [qe]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

omit [InnerProductSpace ℂ F] in
include hε in
theorem qe_le : qe ε u x ≤ ‖u x‖ + ε := by
  rw [qe, sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (norm_nonneg (u x)) hε.le]

omit [InnerProductSpace ℂ F] in
include hε in
theorem qe_pos : 0 < qe ε u x := hε.trans_le (qe_ge u x)

omit [InnerProductSpace ℂ F] in
theorem qe_sq : qe ε u x ^ 2 = ‖u x‖ ^ 2 + ε ^ 2 := sq_sqrt (by positivity)

omit [InnerProductSpace ℂ F] in
include hε in
theorem we_abs : |we ε u g x| ≤ ‖u x‖ + ‖g x‖ := by
  have h1 := qe_ge (ε := ε) u x
  have h2 := qe_le hε u x
  have h3 := Complex.abs_re_le_norm (g x)
  rw [we]
  refine (abs_sub _ _).trans (add_le_add ?_ h3)
  rw [abs_of_nonneg (by linarith)]; linarith

variable {u g}

include hε in
theorem Ts.qe_sm (hu : Ts u) : ContDiff ℝ ∞ (qe ε u) := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  refine ContDiff.sqrt ((hu.sm.norm_sq ℝ).add contDiff_const) fun x => ?_
  positivity

include hε in
theorem Ts.we (hu : Ts u) (hg : Ts g) : Ts (we ε u g) := by
  refine ⟨((hu.qe_sm hε).sub contDiff_const).sub (Complex.reCLM.contDiff.comp hg.sm), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (hu.cs.isCompact.union hg.cs.isCompact)
    fun x hx => ?_
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h1 : u x = 0 := image_eq_zero_of_notMem_tsupport h.1
  have h2 : g x = 0 := image_eq_zero_of_notMem_tsupport h.2
  apply hx
  rw [Mag.we, qe, h1, h2, norm_zero, zero_pow two_ne_zero, zero_add, sqrt_sq hε.le]
  simp

include hε in
theorem Ts.fe (hu : Ts u) (hg : Ts g) : Ts (fe ε u g) :=
  ⟨smoothTransition.contDiff.comp (hu.we hε hg).sm,
    (hu.we hε hg).cs.comp_left smoothTransition.zero⟩

include hε in
theorem Ts.pe (hu : Ts u) (hg : Ts g) : Ts (pe ε u g) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x => Mag.fe ε u g x / qe ε u x :=
      (hu.fe hε hg).sm.div (hu.qe_sm hε) fun x => (qe_pos hε u x).ne'
    exact (Complex.ofRealCLM.contDiff.comp h1).smul hu.sm
  · exact hu.cs.smul_left

/-! ### Derivatives -/

include hε in
theorem pt_qe (hu : Ts u) (j : Fin d) (x : Rd d) :
    pt j (qe ε u) x = (⟪u x, pt j u x⟫).re / qe ε u x := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have h1 := ((hu.diff x).hasFDerivAt.norm_sq.add_const (ε ^ 2)).sqrt
    (by positivity : ‖u x‖ ^ 2 + ε ^ 2 ≠ 0)
  have h2 : pt j (qe ε u) x = (1 / (2 * √(‖u x‖ ^ 2 + ε ^ 2))) * (2 * (⟪u x, pt j u x⟫).re) := by
    have h3 : fderiv ℝ (qe ε u) x = _ := h1.fderiv
    rw [pt, h3]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rfl
  rw [h2, qe]
  have := qe_pos hε u x
  rw [qe] at this
  field_simp

theorem pt_re (hg : Ts g) (j : Fin d) (x : Rd d) : pt j (fun y => (g y).re) x = (pt j g x).re := by
  have h1 : HasFDerivAt (fun y => (g y).re) (Complex.reCLM ∘L fderiv ℝ g x) x :=
    Complex.reCLM.hasFDerivAt.comp x (hg.diff x).hasFDerivAt
  rw [pt, h1.fderiv]; rfl

theorem pt_ofReal {f : Rd d → ℝ} (hf : Ts f) (j : Fin d) (x : Rd d) :
    pt j (fun y => ((f y : ℝ) : ℂ)) x = ((pt j f x : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun y => ((f y : ℝ) : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ f x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hf.diff x).hasFDerivAt
  rw [pt, h1.fderiv]; rfl

include hε in
theorem pt_we (hu : Ts u) (hg : Ts g) (j : Fin d) (x : Rd d) :
    pt j (we ε u g) x = (⟪u x, pt j u x⟫).re / qe ε u x - (pt j g x).re := by
  have h1 : HasFDerivAt (qe ε u) (fderiv ℝ (qe ε u) x) x :=
    ((hu.qe_sm hε).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => (g y).re) (Complex.reCLM ∘L fderiv ℝ g x) x :=
    Complex.reCLM.hasFDerivAt.comp x (hg.diff x).hasFDerivAt
  have h3 : HasFDerivAt (we ε u g) (fderiv ℝ (qe ε u) x - Complex.reCLM ∘L fderiv ℝ g x) x :=
    (h1.sub_const ε).sub h2
  rw [← pt_qe hε hu j x, pt, h3.fderiv]; rfl

include hε in
theorem pt_fe (hu : Ts u) (hg : Ts g) (j : Fin d) (x : Rd d) :
    pt j (fe ε u g) x = deriv smoothTransition (we ε u g x) * pt j (we ε u g) x := by
  have h0 : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have h1 := (h0 (we ε u g x)).hasDerivAt.comp_hasFDerivAt x ((hu.we hε hg).diff x).hasFDerivAt
  have h2 : fderiv ℝ (fe ε u g) x = _ := h1.fderiv
  rw [pt, h2]; rfl

omit [InnerProductSpace ℂ F] in
theorem line_pt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Rd d → W} {x : Rd d}
    (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single j 1)) (pt j f x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

include hε in
theorem pt_pe (hu : Ts u) (hg : Ts g) (j : Fin d) (x : Rd d) :
    pt j (pe ε u g) x = ((fe ε u g x / qe ε u x : ℝ) : ℂ) • pt j u x
      + ((pt j (fe ε u g) x / qe ε u x
        - fe ε u g x * ((⟪u x, pt j u x⟫).re / qe ε u x) / qe ε u x ^ 2 : ℝ) : ℂ) • u x := by
  have hq := (qe_pos hε u x).ne'
  have h1 := line_pt ((hu.qe_sm hε).differentiable (by simp) x) j
  have h2 := line_pt ((hu.fe hε hg).diff x) j
  have h3 := (h2.div h1 (by simpa using hq)).smul (line_pt (hu.diff x) j)
  have h4 := line_pt ((hu.pe hε hg).diff x) j
  have h5 : (fun t : ℝ => pe ε u g (x + t • EuclideanSpace.single j 1))
      = ((fun t : ℝ => fe ε u g (x + t • EuclideanSpace.single j 1))
        / fun t : ℝ => qe ε u (x + t • EuclideanSpace.single j 1))
        • fun t : ℝ => u (x + t • EuclideanSpace.single j 1) := by
    funext t; rw [pe, Complex.coe_smul]; rfl
  rw [h5] at h4
  rw [h4.unique h3, ← pt_qe hε hu j x]
  simp only [Pi.div_apply, zero_smul, add_zero, Complex.coe_smul]
  congr 2
  field_simp

end

/-! ### The derivative with a field -/

/-- `D_j u = ∂_j u - i A_j u` -/
def Dm (A : Fin d → Rd d → F →L[ℂ] F) (j : Fin d) (u : Rd d → F) (x : Rd d) : F :=
  pt j u x - Complex.I • A j x (u x)

/-- `A_j(x)` is symmetric -/
def Sa (A : Fin d → Rd d → F →L[ℂ] F) : Prop := ∀ j x y z, ⟪A j x y, z⟫ = ⟪y, A j x z⟫

theorem re_Dm {A : Fin d → Rd d → F →L[ℂ] F} (hA : Sa A) (j : Fin d) (u : Rd d → F) (x : Rd d) :
    (⟪u x, Dm A j u x⟫).re = (⟪u x, pt j u x⟫).re := by
  have h1 : (⟪u x, A j x (u x)⟫).im = 0 := by
    have h2 := inner_conj_symm (𝕜 := ℂ) (u x) (A j x (u x))
    rw [hA] at h2
    exact Complex.conj_eq_iff_im.mp h2
  rw [Dm, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, h1]
  simp

section
variable {ε : ℝ} (hε : 0 < ε) {u : Rd d → F} {g : Rd d → ℂ} (hu : Ts u) (hg : Ts g)
  {A : Fin d → Rd d → F →L[ℂ] F}

include hε hu hg in
theorem Dm_pe (hA : Sa A) (j : Fin d) (x : Rd d) :
    Dm A j (pe ε u g) x = ((fe ε u g x / qe ε u x : ℝ) : ℂ) • Dm A j u x
      + ((pt j (fe ε u g) x / qe ε u x
        - fe ε u g x * ((⟪u x, Dm A j u x⟫).re / qe ε u x) / qe ε u x ^ 2 : ℝ) : ℂ) • u x := by
  rw [re_Dm hA, Dm, pt_pe hε hu hg, Dm, pe, map_smul, smul_sub, smul_comm Complex.I]
  abel

end

end

end BeatLieb.Mag
