module

public import BeatLieb.V2.CrtF
public import BeatLieb.Nd.CntR

/-!
# Matrix-valued potentials in three dimensions, smooth case

`n ≤ (1.0551/(4π)) ∫ tr |φ|³`, if `φ` is a smooth compactly supported function with values in the real
symmetric matrices and there is an `n`-dimensional space of vectors of Schwartz functions on which
`∫|∇u|² + E₀∫|u|² < ∫|φu|²`. The certificates are those of the scalar case.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory SchwartzMap Real

noncomputable section

variable {ν : ℕ}

theorem bd3 {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ) {n : ℕ}
    (u : (Fin n → ℂ) →ₗ[ℂ] (Fin ν → 𝓢(E3, ℂ))) {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hu : ∀ c, c ≠ 0 → ∑ j, ‖emV (dV j (u c))‖ ^ 2 + E₀ * ‖emV (u c)‖ ^ 2
      < ‖mF φ (emV (u c))‖ ^ 2) :
    (n : ℝ) ≤ 1.0551 / (4 * π) * intV32 φ := by
  have hk : ∀ k, PK k = P1 ∨ PK k = P2 := by decide
  refine cnt_le h (c := cK) (a := aK) (P := PK) ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) hD u hE₀ hu
  · intro k; fin_cases k <;> simp [cK] <;> norm_num
  · intro k; fin_cases k <;> simp [aK] <;> norm_num
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k
    exact if h : PK k = P1 then h ▸ crt1 else ((hk k).resolve_left h) ▸ crt2

end

end BeatLieb.V2.Nd
