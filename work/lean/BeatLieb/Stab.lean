module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# A strict inequality on a finite-dimensional space survives small changes
-/

@[expose] public section

namespace BeatLieb

open Real Set

variable {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup L] [NormedSpace ℂ L] {J : Type*} [Fintype J]

/-- If `∑‖Bⱼc‖² < ‖Ac‖²` for all `c ≠ 0`, the same holds with a small extra term `E‖Nc‖²` and with
`A` replaced by any `A'` close to it. -/
theorem stab (A N : X →ₗ[ℂ] L) (B : J → X →ₗ[ℂ] L)
    (h : ∀ c, c ≠ 0 → ∑ j, ‖B j c‖ ^ 2 < ‖A c‖ ^ 2) :
    ∃ ε > (0 : ℝ), ∃ E > (0 : ℝ), ∀ A' : X →ₗ[ℂ] L, (∀ c, ‖A' c - A c‖ ≤ ε * ‖c‖) →
      ∀ c, c ≠ 0 → ∑ j, ‖B j c‖ ^ 2 + E * ‖N c‖ ^ 2 < ‖A' c‖ ^ 2 := by
  have : ProperSpace X := FiniteDimensional.proper ℂ X
  have hA : Continuous A := A.continuous_of_finiteDimensional
  have hN : Continuous N := N.continuous_of_finiteDimensional
  have hB : ∀ j, Continuous (B j) := fun j => (B j).continuous_of_finiteDimensional
  -- the normalised vector
  have hsc : ∀ c : X, c ≠ 0 → ‖((‖c‖⁻¹ : ℝ) : ℂ) • c‖ = 1 := fun c hc => by
    have : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ this]
  have hscale : ∀ (T : X →ₗ[ℂ] L) (c : X), ‖T (((‖c‖⁻¹ : ℝ) : ℂ) • c)‖ ^ 2 = (‖c‖⁻¹) ^ 2 * ‖T c‖ ^ 2 :=
    fun T c => by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow]
  rcases (Metric.sphere (0 : X) 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, 1, one_pos, fun A' _ c hc => ?_⟩
    have : ((‖c‖⁻¹ : ℝ) : ℂ) • c ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact hsc c hc
    rw [hS] at this
    exact absurd this (notMem_empty _)
  let D : X → ℝ := fun c => ∑ j, ‖B j c‖ ^ 2
  have hD0 : ∀ c, 0 ≤ D c := fun c => Finset.sum_nonneg fun j _ => by positivity
  have hDc : Continuous D := continuous_finsetSum _ fun j _ => ((hB j).norm).pow 2
  have hf : Continuous fun c => ‖A c‖ - √(D c) := hA.norm.sub hDc.sqrt
  obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn hS hf.continuousOn
  obtain ⟨c₁, hc₁, hmax⟩ := (isCompact_sphere (0 : X) 1).exists_isMaxOn hS
    (hN.norm.pow 2).continuousOn
  have hne : ∀ c ∈ Metric.sphere (0 : X) 1, c ≠ 0 := fun c hc h0 => by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hc; norm_num at hc
  set δ := ‖A c₀‖ - √(D c₀) with hδ
  have hδ0 : 0 < δ := by
    have h1 := Real.sqrt_lt_sqrt (hD0 c₀) (h c₀ (hne c₀ hc₀))
    rw [Real.sqrt_sq (norm_nonneg _)] at h1
    exact sub_pos.mpr h1
  set K := ‖N c₁‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨δ / 2, by positivity, δ ^ 2 / (8 * (K + 1)), by positivity, fun A' hA' c hc => ?_⟩
  have key : ∀ x ∈ Metric.sphere (0 : X) 1,
      D x + δ ^ 2 / (8 * (K + 1)) * ‖N x‖ ^ 2 < ‖A' x‖ ^ 2 := by
    intro x hx
    have h1 : δ ≤ ‖A x‖ - √(D x) := hmin hx
    have h2 : ‖N x‖ ^ 2 ≤ K := hmax hx
    have h3 : ‖A' x - A x‖ ≤ δ / 2 := by
      have := hA' x
      rwa [mem_sphere_zero_iff_norm.mp hx, mul_one] at this
    have h4 : ‖A x‖ - ‖A' x‖ ≤ δ / 2 := by
      refine le_trans (norm_sub_norm_le _ _) ?_
      rw [norm_sub_rev]; exact h3
    have h5 : √(D x) + δ / 2 ≤ ‖A' x‖ := by linarith
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 : √(D x) ^ 2 = D x := Real.sq_sqrt (hD0 x)
    have h8 : δ ^ 2 / (8 * (K + 1)) * ‖N x‖ ^ 2 ≤ δ ^ 2 / 8 := by
      calc δ ^ 2 / (8 * (K + 1)) * ‖N x‖ ^ 2 ≤ δ ^ 2 / (8 * (K + 1)) * (K + 1) := by
            gcongr; linarith
        _ = δ ^ 2 / 8 := by field_simp
    nlinarith [mul_nonneg (Real.sqrt_nonneg (D x)) hδ0.le, sq_pos_of_pos hδ0]
  have hx := key _ (mem_sphere_zero_iff_norm.mpr (hsc c hc))
  simp only [D, hscale] at hx
  have hr : 0 < (‖c‖⁻¹) ^ 2 := by
    have := norm_pos_iff.mpr hc
    positivity
  rw [← Finset.mul_sum] at hx
  have h9 : (‖c‖⁻¹) ^ 2 * (∑ j, ‖B j c‖ ^ 2 + δ ^ 2 / (8 * (K + 1)) * ‖N c‖ ^ 2)
      < (‖c‖⁻¹) ^ 2 * ‖A' c‖ ^ 2 := by
    refine lt_of_eq_of_lt ?_ hx; ring
  exact lt_of_mul_lt_mul_left h9 hr.le

end BeatLieb
