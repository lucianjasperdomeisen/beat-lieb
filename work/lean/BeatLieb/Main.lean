module

public import BeatLieb.General
public import BeatLieb.Deduction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Theorem 1 of `proof.tex`
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory SchwartzMap Real Filter Set
open scoped ComplexConjugate ENNReal LineDeriv ContDiff Gradient
open Complex (I)

noncomputable section

/-! ### Real and complex test functions -/

theorem sum_sq_fderiv (p : E3 → ℝ) (x : E3) :
    ∑ j, (fderiv ℝ p x (ej j)) ^ 2 = ‖∇ p x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← inner_ej (∇ p x) j, ← toDual_gradient]
  rfl

theorem fderiv_combo {p q : E3 → ℝ} (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (x v : E3) : fderiv ℝ (fun y => (p y : ℂ) + (q y : ℂ) * I) x v
      = (fderiv ℝ p x v : ℂ) + (fderiv ℝ q x v : ℂ) * I := by
  have h1 : HasFDerivAt (fun y => (p y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ p x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hp x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => (q y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ q x) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hq x).hasFDerivAt
  have h3 : HasFDerivAt (fun y => (p y : ℂ) + (q y : ℂ) * I) _ x := h1.add (h2.mul_const I)
  rw [h3.fderiv]
  simp [mul_comm]

theorem norm_sq_combo (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

/-- a real test function -/
structure TR (p : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  supp : HasCompactSupport p

namespace TR
variable {p q : E3 → ℝ} (hp : TR p) (hq : TR q)
include hp

theorem diff : Differentiable ℝ p := hp.smooth.differentiable (by simp)

theorem int_fderiv (v : E3) : Integrable (fun x => (fderiv ℝ p x v) ^ 2) (volume : Measure E3) := by
  have h1 : Continuous fun x => fderiv ℝ p x v :=
    (hp.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : HasCompactSupport fun x => fderiv ℝ p x v := hp.supp.fderiv_apply (𝕜 := ℝ) v
  have h3 : HasCompactSupport fun x => (fderiv ℝ p x v) ^ 2 :=
    h2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h4 : Continuous fun x => (fderiv ℝ p x v) ^ 2 := h1.pow 2
  exact h4.integrable_of_hasCompactSupport h3

theorem int_grad : ∫ x, ‖∇ p x‖ ^ 2 = ∑ j, ∫ x, (fderiv ℝ p x (ej j)) ^ 2 := by
  rw [← integral_finsetSum _ fun j _ => hp.int_fderiv (ej j)]
  exact integral_congr_ae (Eventually.of_forall fun x => (sum_sq_fderiv p x).symm)

theorem int_weight {W : E3 → ℝ} (hW : LocallyIntegrable W volume) :
    Integrable (fun x => W x * p x ^ 2) (volume : Measure E3) := by
  have h3 : HasCompactSupport fun x => p x ^ 2 :=
    hp.supp.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h4 : Continuous fun x => p x ^ 2 := hp.smooth.continuous.pow 2
  exact hW.integrable_smul_right_of_hasCompactSupport h4 h3

include hq in
/-- `∑ⱼ‖∂ⱼ(p+iq)‖² = ∫|∇p|² + ∫|∇q|²` -/
theorem dir_combo {f : 𝓢(E3, ℂ)} (hf : ∀ x, f x = (p x : ℂ) + (q x : ℂ) * I) :
    ∑ j, ‖em (∂_{ej j} f)‖ ^ 2 = (∫ x, ‖∇ p x‖ ^ 2) + ∫ x, ‖∇ q x‖ ^ 2 := by
  rw [hp.int_grad, hq.int_grad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sq_L2, ← integral_add (hp.int_fderiv _) (hq.int_fderiv _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_em (∂_{ej j} f)] with x hx
  have h1 : (f : E3 → ℂ) = fun y => (p y : ℂ) + (q y : ℂ) * I := funext hf
  rw [hx, lineDerivOp_apply_eq_fderiv, h1, fderiv_combo hp.diff hq.diff, norm_sq_combo]

include hq in
theorem pot_combo {ψ : E3 → ℝ} (hψ : MemLp ψ 3 (volume : Measure E3))
    (hψ2 : LocallyIntegrable (fun x => ψ x ^ 2) volume)
    {f : 𝓢(E3, ℂ)} (hf : ∀ x, f x = (p x : ℂ) + (q x : ℂ) * I) :
    ‖Wlin hψ f‖ ^ 2 = (∫ x, ψ x ^ 2 * p x ^ 2) + ∫ x, ψ x ^ 2 * q x ^ 2 := by
  rw [norm_sq_L2, ← integral_add (hp.int_weight hψ2) (hq.int_weight hψ2)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_Wlin hψ f] with x hx
  rw [hx, hf, norm_mul, mul_pow, norm_sq_combo, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end TR

/-! ### The theorem for an arbitrary certificate -/

/-- Let `V₋ ∈ L¹_loc`, `∫V₊^(3/2) < ∞`. Every space `S` of real test functions on which
`∫|∇u|² < ∫Vu²` (`u ≠ 0`) is finite-dimensional, with `dim S ≤ B/(4π√M) ∫V₊^(3/2)`. -/
theorem clr_of_cert {K : Type} [Fintype K] (C : Cert K) {V : E3 → ℝ}
    (hV : LocallyIntegrable V volume)
    (hVp : Integrable (fun x => max (V x) 0 ^ (3 / 2 : ℝ)) (volume : Measure E3))
    (S : Submodule ℝ (E3 → ℝ)) (hS : ∀ u ∈ S, ContDiff ℝ ∞ u ∧ HasCompactSupport u)
    (hlt : ∀ u ∈ S, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2) :
    FiniteDimensional ℝ S ∧ (Module.finrank ℝ S : ℝ)
      ≤ C.B / (4 * π * √C.M) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) := by
  -- `ψ = √V₊ ∈ L³`
  let ψ : E3 → ℝ := fun x => √(max (V x) 0)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => sqrt_nonneg _
  have hψ2 : ∀ x, ψ x ^ 2 = max (V x) 0 := fun x => sq_sqrt (le_max_right _ _)
  have hVm : AEStronglyMeasurable V (volume : Measure E3) := hV.aestronglyMeasurable
  have hψm : AEStronglyMeasurable ψ (volume : Measure E3) :=
    continuous_sqrt.comp_aestronglyMeasurable (hVm.sup aestronglyMeasurable_const)
  have hψ3 : ∀ x, ‖ψ x‖ ^ 3 = max (V x) 0 ^ (3 / 2 : ℝ) := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 x), ← rpow_natCast]
    simp only [ψ]
    rw [sqrt_eq_rpow, ← rpow_mul (le_max_right _ _)]
    norm_num
  have hψ : MemLp ψ 3 (volume : Measure E3) := by
    rw [← integrable_norm_rpow_iff hψm (by norm_num) (by norm_num)]
    refine hVp.congr (Eventually.of_forall fun x => ?_)
    simp only [← hψ3 x, ← rpow_natCast]
    norm_num
  have hloc : LocallyIntegrable (fun x => ψ x ^ 2) (volume : Measure E3) := by
    refine hV.mono (hψm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [hψ2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  -- the inequality with `V₊`
  have hTR : ∀ u ∈ S, TR u := fun u hu => ⟨(hS u hu).1, (hS u hu).2⟩
  have hle : ∀ u ∈ S, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, ψ x ^ 2 * u x ^ 2 := fun u hu h0 => by
    refine (hlt u hu h0).trans_le (integral_mono ((hTR u hu).int_weight hV)
      ((hTR u hu).int_weight hloc) fun x => ?_)
    simp only [hψ2]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hle' : ∀ u ∈ S, ∫ x, ‖∇ u x‖ ^ 2 ≤ ∫ x, ψ x ^ 2 * u x ^ 2 := fun u hu => by
    by_cases h0 : u = 0
    · have h1 : ∇ (0 : E3 → ℝ) = 0 := by
        funext x; simp [gradient]
      rw [h0, h1]; simp
    · exact (hle u hu h0).le
  have hconst : 0 ≤ C.B / (4 * π * √C.M) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) :=
    mul_nonneg (div_nonneg C.hB.le (by positivity))
      (integral_nonneg fun x => rpow_nonneg (le_max_right _ _) _)
  -- linearly independent families
  have key : ∀ s : Finset S, (LinearIndependent ℝ fun i : s => (i : S)) →
      (s.card : ℝ) ≤ C.B / (4 * π * √C.M) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) := by
    intro s hs
    let e := s.equivFin.symm
    let v : Fin s.card → S := fun i => (e i : S)
    have hv : LinearIndependent ℝ v := hs.comp e e.injective
    have hcs : ∀ i, HasCompactSupport fun x => (((v i : E3 → ℝ) x : ℝ) : ℂ) := fun i =>
      (hTR _ (v i).2).supp.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    let w : Fin s.card → 𝓢(E3, ℂ) := fun i =>
      (hcs i).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hTR _ (v i).2).smooth)
    have h1 := count_L3 hψ C (Fintype.linearCombination ℂ w) (fun c hc => by
      let p : S := ∑ i, (c i).re • v i
      let q : S := ∑ i, (c i).im • v i
      have hf : ∀ x, Fintype.linearCombination ℂ w c x
          = (((p : E3 → ℝ) x : ℝ) : ℂ) + (((q : E3 → ℝ) x : ℝ) : ℂ) * I := fun x => by
        have e1 : Fintype.linearCombination ℂ w c x = ∑ i, c i * (((v i : E3 → ℝ) x : ℝ) : ℂ) := by
          rw [Fintype.linearCombination_apply]
          simp only [sum_apply]
          rfl
        have e2 : ∀ d : Fin s.card → ℝ, ((∑ i, d i • v i : S) : E3 → ℝ) x
            = ∑ i, d i * (v i : E3 → ℝ) x := fun d => by
          simp [Finset.sum_apply]
        rw [e1, e2, e2]
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        nth_rewrite 1 [← Complex.re_add_im (c i)]
        ring
      have hpq : (p : E3 → ℝ) ≠ 0 ∨ (q : E3 → ℝ) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hp0 : p = 0 := Subtype.ext hcon.1
        have hq0 : q = 0 := Subtype.ext hcon.2
        have h2 := Fintype.linearIndependent_iff.mp hv _ hp0
        have h3 := Fintype.linearIndependent_iff.mp hv _ hq0
        exact hc (funext fun i => Complex.ext (h2 i) (h3 i))
      rw [(hTR _ p.2).dir_combo (hTR _ q.2) hf, (hTR _ p.2).pot_combo (hTR _ q.2) hψ hloc hf]
      rcases hpq with h2 | h2
      · exact add_lt_add_of_lt_of_le (hle _ p.2 h2) (hle' _ q.2)
      · exact add_lt_add_of_le_of_lt (hle' _ p.2) (hle _ q.2 h2))
    refine h1.trans (le_of_eq ?_)
    congr 1
    exact integral_congr_ae (Eventually.of_forall hψ3)
  have hrank : Module.rank ℝ S
      ≤ (⌊C.B / (4 * π * √C.M) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)⌋₊ : ℕ) :=
    rank_le fun s hs => Nat.le_floor (key s hs)
  refine ⟨Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0), ?_⟩
  have h2 := Module.finrank_le_of_rank_le hrank
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le hconst)

/-! ### The two certificates -/

/-- `g(κ)/κ = Ψ(κ) = (185/27)² (κ-28)²/(κ(κ+4)²(κ+36)²)`, the short certificate -/
def certShort : Cert (Fin 2) where
  B := 34225 / 729 / 8 * (13 / 9)
  M := 36
  a := ![36, 4]
  b := ![34225 / 729 / 8 * (4 / 9), 34225 / 729 / 8]
  hB := by norm_num
  hM := by norm_num
  ha := by intro k; fin_cases k <;> norm_num
  hb := by intro k; fin_cases k <;> norm_num
  hg1 := by
    intro x hx hx1
    have key : (34225 / 729 / 8 * (13 / 9)) / (x + 36)
        + ∑ k : Fin 2, (![34225 / 729 / 8 * (4 / 9), 34225 / 729 / 8] k)
          * ((![36, 4] k - x) / (x + ![36, 4] k) ^ 2) = x * Psi x := by
      rw [Psi_eq hx]; simp [Fin.sum_univ_two]; field_simp; ring
    rw [key]; nlinarith [one_le_Psi hx hx1]
  hg0 := by
    intro x hx1
    have hx : 0 < x := by linarith
    have key : (34225 / 729 / 8 * (13 / 9)) / (x + 36)
        + ∑ k : Fin 2, (![34225 / 729 / 8 * (4 / 9), 34225 / 729 / 8] k)
          * ((![36, 4] k - x) / (x + ![36, 4] k) ^ 2) = x * Psi x := by
      rw [Psi_eq hx]; simp [Fin.sum_univ_two]; field_simp; ring
    rw [key]; exact mul_nonneg hx.le (Psi_nonneg hx)

/-- the long certificate, the function `g` of the table -/
def certLong : Cert (Fin 6) where
  B := 139.7290889
  M := 10000
  a := ![4.38, 76, 515, 2300, 6500, 10000]
  b := ![6.3292795, 13.3732819, 26.7644257, 43.3895994, 42.2107787, 7.6596867]
  hB := by norm_num
  hM := by norm_num
  ha := by intro k; fin_cases k <;> norm_num
  hb := by intro k; fin_cases k <;> norm_num
  hg1 := by
    intro x hx hx1
    have key : 139.7290889 / (x + 10000)
        + ∑ k : Fin 6, (![6.3292795, 13.3732819, 26.7644257, 43.3895994, 42.2107787, 7.6596867] k)
          * ((![4.38, 76, 515, 2300, 6500, 10000] k - x)
            / (x + ![4.38, 76, 515, 2300, 6500, 10000] k) ^ 2) = g x := by
      simp [Fin.sum_univ_succ, g, atom]; ring
    rw [key]; exact le_g hx hx1
  hg0 := by
    intro x hx
    have key : 139.7290889 / (x + 10000)
        + ∑ k : Fin 6, (![6.3292795, 13.3732819, 26.7644257, 43.3895994, 42.2107787, 7.6596867] k)
          * ((![4.38, 76, 515, 2300, 6500, 10000] k - x)
            / (x + ![4.38, 76, 515, 2300, 6500, 10000] k) ^ 2) = g x := by
      simp [Fin.sum_univ_succ, g, atom]; ring
    rw [key]; exact (g_pos (by linarith)).le

/-- **Theorem 1.** The Cwikel–Lieb–Rozenblum inequality in dimension three with the constant
`444925/(1259712 π)`. -/
theorem clr_short {V : E3 → ℝ} (hV : LocallyIntegrable V volume)
    (hVp : Integrable (fun x => max (V x) 0 ^ (3 / 2 : ℝ)) (volume : Measure E3))
    (S : Submodule ℝ (E3 → ℝ)) (hS : ∀ u ∈ S, ContDiff ℝ ∞ u ∧ HasCompactSupport u)
    (hlt : ∀ u ∈ S, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2) :
    FiniteDimensional ℝ S ∧ (Module.finrank ℝ S : ℝ)
      ≤ 444925 / (1259712 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) := by
  have h := clr_of_cert certShort hV hVp S hS hlt
  have e : certShort.B / (4 * π * √certShort.M) = 444925 / (1259712 * π) := by
    have h36 : √(36 : ℝ) = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    simp only [certShort]
    rw [h36]
    have := pi_pos
    field_simp; ring
  rwa [e] at h

/-- **Theorem 1, second constant**: `139.7290889/(400 π) < 0.1112`. -/
theorem clr_long {V : E3 → ℝ} (hV : LocallyIntegrable V volume)
    (hVp : Integrable (fun x => max (V x) 0 ^ (3 / 2 : ℝ)) (volume : Measure E3))
    (S : Submodule ℝ (E3 → ℝ)) (hS : ∀ u ∈ S, ContDiff ℝ ∞ u ∧ HasCompactSupport u)
    (hlt : ∀ u ∈ S, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2) :
    FiniteDimensional ℝ S ∧ (Module.finrank ℝ S : ℝ)
      ≤ 139.7290889 / (400 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) := by
  have h := clr_of_cert certLong hV hVp S hS hlt
  have e : certLong.B / (4 * π * √certLong.M) = 139.7290889 / (400 * π) := by
    have h4 : √(10000 : ℝ) = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    simp only [certLong]
    rw [h4]
    have := pi_pos
    field_simp; ring
  rwa [e] at h

end

end BeatLieb
