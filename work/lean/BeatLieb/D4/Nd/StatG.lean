module

public import BeatLieb.Nd.Stat

/-!
# The Lieb–Thirring inequality of Laptev and Weidl for a general exponent

The definition of the only assumption in Theorem 2 of `proof6.tex` for `d ≥ 5`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real
open scoped ContDiff Gradient ENNReal InnerProductSpace

/-- Theorem 3.1 of A. Laptev and T. Weidl, *Sharp Lieb–Thirring inequalities in high dimensions*, Acta Math.
184 (2000), for the exponent `σ` and matrix-valued `0 ≤ U ∈ C_c^∞(ℝ^k)`:
`tr(-Δ-U)₋^σ ≤ L_cl(σ,k) ∫ tr U(z)^(σ+k/2) dz`. They prove it for every `σ ≥ 3/2`. Here `σ = 2` is used.

It is stated for finite families: `φ₁, …, φₙ ∈ C_c^∞(ℝ^k; ℝ^ν)` are orthonormal in `L²`, `φ i a` is the
`a`-th component of `φᵢ`, and the form of `-Δ-U` is diagonal with entries `-eᵢ ≤ 0` on their span.
By the min–max principle `eᵢ` is at most the `i`-th eigenvalue of `(-Δ-U)₋` (both in decreasing
order), so the inequality for the operator gives this one. For `σ = 3/2` it is `LaptevWeidl k`
(`laptevWeidlAt_iff`). -/
def LaptevWeidlAt (σ : ℝ) (k : ℕ) : Prop :=
  ∀ (ν n : ℕ) (U : EuclideanSpace ℝ (Fin k) → Matrix (Fin ν) (Fin ν) ℝ)
    (φ : Fin n → Fin ν → EuclideanSpace ℝ (Fin k) → ℝ) (e : Fin n → ℝ)
    (hU : ∀ z, (U z).PosSemidef),
    (∀ a b, ContDiff ℝ ∞ (fun z => U z a b) ∧ HasCompactSupport fun z => U z a b) →
    (∀ i a, ContDiff ℝ ∞ (φ i a) ∧ HasCompactSupport (φ i a)) →
    (∀ i j, ∑ a, ∫ z, φ i a z * φ j a z = if i = j then 1 else 0) →
    (∀ i j, (∑ a, ∫ z, ⟪∇ (φ i a) z, ∇ (φ j a) z⟫_ℝ)
      - (∑ a, ∑ b, ∫ z, φ i a z * U z a b * φ j b z) = if i = j then -e i else 0) →
    (∀ i, 0 ≤ e i) →
    ∑ i, e i ^ σ ≤ Lcl σ k * ∫ z, ∑ c, (hU z).isHermitian.eigenvalues c ^ (σ + k / 2 : ℝ)

/-- the assumption of `proof4.tex` is the case `σ = 3/2` -/
theorem laptevWeidlAt_iff (k : ℕ) : LaptevWeidlAt (3 / 2) k ↔ LaptevWeidl k := by
  have h : (3 / 2 + k / 2 : ℝ) = (3 + k) / 2 := by ring
  rw [LaptevWeidlAt, LaptevWeidl, h]

end BeatLieb.V2.Nd
