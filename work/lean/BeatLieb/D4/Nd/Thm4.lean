module

public import BeatLieb.D4.OneL
public import BeatLieb.D4.Nd.CntR
public import BeatLieb.Nd.Fam

/-!
# Matrix-valued potentials in four dimensions, smooth case

`n ≤ β₀/(32π²) ∫ tr |φ|⁴`, if `φ` is a smooth compactly supported function with values in the real
symmetric matrices and there is an `n`-dimensional space of vectors of Schwartz functions on which
`∫|∇u|² + E₀∫|u|² < ∫|φu|²`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory SchwartzMap Real
open BeatLieb.V2.Nd (Mt tp tp_eq trF ev trace_fc fc_poly)

noncomputable section

variable {ν : ℕ}

theorem bd4 {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ) {n : ℕ}
    (u : (Fin n → ℂ) →ₗ[ℂ] (Fin ν → 𝓢(E4, ℂ))) {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hu : ∀ c, c ≠ 0 → ∑ j, ‖emV (dV j (u c))‖ ^ 2 + E₀ * ‖emV (u c)‖ ^ 2
      < ‖mF φ (emV (u c))‖ ^ 2) :
    (n : ℝ) ≤ One.beta0 / (32 * π ^ 2) * nV φ := by
  have hk : ∀ k, One.PK k = Dat.PA ∨ One.PK k = Dat.PB := by decide
  have h1 := cnt h (c := One.cK) (a := One.aK) (P := One.PK)
    (fun k => by fin_cases k <;> simp [One.cK] <;> norm_num)
    (fun k => by fin_cases k <;> simp [One.aK] <;> norm_num)
    (fun k => by rcases hk k with h | h <;> rw [h] <;> decide)
    (fun k => by rcases hk k with h | h <;> rw [h] <;> decide)
    (fun k => by
      rcases hk k with h | h <;> rw [h] <;>
      · simp only [P2, Dat.PA, Dat.PB, List.length_cons, List.length_nil, Finset.sum_range_succ,
          Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
        norm_num)
    (fun k => if h : One.PK k = Dat.PA then h ▸ Dat.crtA else ((hk k).resolve_left h) ▸ Dat.crtB)
    One.hD u hE₀ hu
  rw [One.sum_beta0] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- `tr |A|⁴ = ∑ |(A²)_ab|²` -/
theorem tp_four {A : Mt ν} (h : A.IsHermitian) : tp 4 A = ∑ a, ∑ b, (∑ c, A a c * A c b) ^ 2 := by
  have h1 : tp 4 A = trF (fun t => (Polynomial.X ^ 4 : Polynomial ℝ).eval t) A := by
    rw [tp_eq, trF]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast,
      ← abs_pow, abs_of_nonneg (by positivity)]
  rw [h1, ← trace_fc, fc_poly h, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : A ^ 4 = (A * A) * (A * A) := by
    rw [← pow_two A, ← pow_add]
  have h3 : ∀ a b, A b a = A a b := fun a b => by
    have := h.apply a b
    rwa [star_trivial] at this
  rw [h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h4 : (A * A) b a = (A * A) a b := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [h3 a c, h3 c b, mul_comm]
  rw [h4, ← sq, Matrix.mul_apply]

end

end BeatLieb.D4.Nd
