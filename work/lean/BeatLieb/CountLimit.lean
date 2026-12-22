module

public import BeatLieb.Count
public import BeatLieb.Birman
public import BeatLieb.Upper

/-!
# The bound for `V = φ²`, `φ ∈ C_c^∞`, and spaces of Schwartz functions (Steps 3, 5 and 24)
-/

@[expose] public section

namespace BeatLieb

open MeasureTheory SchwartzMap Real Filter Topology Set
open scoped ComplexConjugate ENNReal LineDeriv

noncomputable section

/-- monotonicity of `S₀(a)/√a` makes the difference quotient terms harmless -/
theorem EnergyData.fd_le (A : EnergyData) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    A.S0 a / a - 2 / t * (A.S0 (a + t) - A.S0 a) ≤ A.S0 a / (4 * a ^ 2) * t := by
  have hat : 0 < a + t := by positivity
  have hm := A.S0_div_sqrt_mono (mem_Ioi.mpr ha) (mem_Ioi.mpr hat) (by linarith)
  simp only at hm
  have hS := A.S0_nonneg ha
  set s := √a with hs
  set r := √(a + t) with hr
  have hs0 : 0 < s := sqrt_pos.mpr ha
  have hr0 : 0 < r := sqrt_pos.mpr hat
  have hsr : s ≤ r := sqrt_le_sqrt (by linarith)
  have es : a = s ^ 2 := (sq_sqrt ha.le).symm
  have er : t = r ^ 2 - s ^ 2 := by rw [hr, hs, sq_sqrt hat.le, sq_sqrt ha.le]; ring
  set X := A.S0 a with hX
  set Y := A.S0 (a + t) with hY
  have h1 : X * r / s ≤ Y := by
    rw [div_le_div_iff₀ hs0 hr0] at hm
    rw [div_le_iff₀ hs0]; exact hm
  have h2 : 2 / t * (X * r / s - X) ≤ 2 / t * (Y - X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : 2 / t * (X * r / s - X) = 2 * X / (s * (r + s)) := by
    have h3 : r - s ≠ 0 := by
      intro h4
      have : t = 0 := by rw [er, show r = s by linarith]; ring
      exact ht.ne' this
    have h5 : t = (r - s) * (r + s) := by rw [er]; ring
    rw [h5]; field_simp
  have e2 : X / a - 2 * X / (s * (r + s)) = X * t / (s ^ 2 * (r + s) ^ 2) := by
    rw [er, es]; field_simp; ring
  have h3 : X * t / (s ^ 2 * (r + s) ^ 2) ≤ X * t / (s ^ 2 * (4 * s ^ 2)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (2 * s) ^ 2 ≤ (r + s) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e3 : X * t / (s ^ 2 * (4 * s ^ 2)) = X / (4 * a ^ 2) * t := by rw [es]; field_simp
  linarith

/-- the embedding of Schwartz functions as a linear map -/
def emL : 𝓢(E3, ℂ) →ₗ[ℂ] L2 := (toLpCLM ℂ (E := E3) ℂ 2 volume).toLinearMap

theorem emL_apply (f : 𝓢(E3, ℂ)) : emL f = em f := rfl

namespace RT
variable {φ : E3 → ℂ} (h : RT φ)
include h

/-- **The bound for `V = φ²`.** `u` parametrises an `n`-dimensional space of Schwartz functions on
which `∫|∇u|² + E₀∫|u|² < ∫V|u|²`. -/
theorem count_schwartz {K : Type} [Fintype K] (C : Cert K) {n : ℕ}
    (u : (Fin n → ℂ) →ₗ[ℂ] 𝓢(E3, ℂ)) {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hu : ∀ c, c ≠ 0 → ∑ j, ‖em (∂_{ej j} (u c))‖ ^ 2 + E₀ * ‖em (u c)‖ ^ 2
      < ‖mulOp φ (em (u c))‖ ^ 2) :
    (n : ℝ) ≤ C.B / (4 * π * √C.M) * intV32 φ := by
  -- positive energy
  have h1 : ∀ E t : ℝ, 0 < E → E ≤ E₀ → 0 < t →
      (n : ℝ) ≤ OpData.rhs C (fun α => h.en.S α E) t := fun E t hE hEE ht => by
    refine h.op.dim_le hE ((mulOp φ).toLinearMap ∘ₗ emL ∘ₗ u) (fun c hc => ?_) C ht
    refine h.birman hE (u c) (lt_of_le_of_lt ?_ (hu c hc))
    have : E * ‖em (u c)‖ ^ 2 ≤ E₀ * ‖em (u c)‖ ^ 2 := by gcongr
    linarith
  -- the energy tends to zero
  have h2 : ∀ t : ℝ, 0 < t → (n : ℝ) ≤ OpData.rhs C h.en.S0 t := fun t ht => by
    have hlim : Tendsto (fun E => OpData.rhs C (fun α => h.en.S α E) t) (𝓝[>] 0)
        (𝓝 (OpData.rhs C h.en.S0 t)) := by
      refine (((h.en.tendsto_S C.hM).div_const _).const_mul _).add
        (tendsto_finsetSum _ fun k _ => ?_)
      have a1 := h.en.tendsto_S (C.ha k)
      have a2 := h.en.tendsto_S (add_pos (C.ha k) ht)
      exact ((a1.div_const _).sub ((a2.sub a1).const_mul _)).const_mul _
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hE₀] with E hE using h1 E t hE.1 hE.2 ht
  -- the step tends to zero
  have h3 : (n : ℝ) ≤ C.B * (h.en.S0 C.M / C.M) := by
    set R := ∑ k, C.b k * (h.en.S0 (C.a k) / (4 * C.a k ^ 2)) with hR
    have hlim : Tendsto (fun t : ℝ => C.B * (h.en.S0 C.M / C.M) + R * t) (𝓝[>] 0)
        (𝓝 (C.B * (h.en.S0 C.M / C.M) + R * 0)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul R).const_add _
    rw [mul_zero, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (h2 t ht).trans (add_le_add le_rfl ?_)
    rw [hR, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.en.fd_le (C.ha k) ht) (C.hb k)
  have hsM : 0 < √C.M := sqrt_pos.mpr C.hM
  have h4 := h.S0_upper C.hM
  calc (n : ℝ) ≤ C.B * (h.en.S0 C.M / C.M) := h3
    _ = C.B / √C.M * (h.en.S0 C.M / √C.M) := by
        nth_rewrite 2 [← mul_self_sqrt C.hM.le]; field_simp
    _ ≤ C.B / √C.M * (intV32 φ / (4 * π)) :=
        mul_le_mul_of_nonneg_left h4 (div_nonneg C.hB.le hsM.le)
    _ = _ := by field_simp

end RT

end

end BeatLieb
