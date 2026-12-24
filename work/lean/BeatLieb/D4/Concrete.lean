module

public import BeatLieb.D4.Smooth
public import BeatLieb.D4.FreeOps

/-!
# Real test functions on `ℝ⁴`
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real
open scoped ComplexConjugate

noncomputable section

/-- a real test function `φ ∈ C_c^∞(ℝ⁴; ℝ)` -/
structure RT (φ : E4 → ℂ) : Prop where
  sc : SC φ
  real : ∀ x, conj (φ x) = φ x

/-- the potential `V = φ²` -/
def VV (φ : E4 → ℂ) (x : E4) : ℂ := φ x * φ x

namespace RT
variable {φ : E4 → ℂ} (h : RT φ)
include h

theorem scV : SC (VV φ) := h.sc.mul h.sc

theorem realV (x : E4) : conj (VV φ x) = VV φ x := by rw [VV, map_mul, h.real]

theorem mulOp_VV : mulOp φ * mulOp φ = mulOp (VV φ) := mulOp_mul h.sc.bc h.sc.bc

end RT

theorem star_real {f : E4 → ℂ} (hf : BC f) (hr : ∀ x, conj (f x) = f x) :
    star (mulOp f) = mulOp f := by
  rw [star_mulOp hf]; congr 1; funext x; exact hr x

end

end BeatLieb.D4
