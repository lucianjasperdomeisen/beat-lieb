module

public import BeatLieb.D4.FreeOps
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Test functions on `ℝ⁴` and their partial derivatives
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory SchwartzMap Real
open scoped ComplexConjugate ENNReal ContDiff

noncomputable section

/-- `f ∈ C_c^∞(ℝ⁴; ℂ)` -/
structure SC (f : E4 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

/-- `∂ⱼf` -/
def pd (j : Fin 4) (f : E4 → ℂ) (x : E4) : ℂ := fderiv ℝ f x (ej j)

namespace SC
variable {f g : E4 → ℂ} (hf : SC f) (hg : SC g)
include hf

theorem bc : BC f :=
  ⟨hf.smooth.continuous, hf.supp.exists_bound_of_continuous hf.smooth.continuous⟩

theorem tg : f.HasTemperateGrowth := hf.supp.hasTemperateGrowth hf.smooth

theorem memLp (p : ℝ≥0∞) : MemLp f p (volume : Measure E4) :=
  hf.smooth.continuous.memLp_of_hasCompactSupport hf.supp

theorem pd (j : Fin 4) : SC (pd j f) := by
  refine ⟨?_, ?_⟩
  · have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
    exact h.clm_apply contDiff_const
  · exact hf.supp.fderiv_apply (𝕜 := ℝ) (ej j)

include hg in
theorem mul : SC fun x => f x * g x := ⟨hf.smooth.mul hg.smooth, hf.supp.mul_right⟩

theorem derivPair (j : Fin 4) : DerivPair j f (D4.pd j f) :=
  ⟨hf.bc, (hf.pd j).bc, hf.tg, (hf.pd j).tg, fun _ => rfl⟩

theorem diff : Differentiable ℝ f := hf.smooth.differentiable (by simp)

include hg in
theorem pd_mul (j : Fin 4) (x : E4) : D4.pd j (fun x => f x * g x) x
    = D4.pd j f x * g x + f x * D4.pd j g x := by
  simp only [D4.pd]
  rw [fderiv_fun_mul (hf.diff x) (hg.diff x)]
  simp [mul_comm]; ring

theorem pd_comm (i j : Fin 4) (x : E4) :
    D4.pd i (D4.pd j f) x = D4.pd j (D4.pd i f) x := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  have h1 : ∀ a b : Fin 4, D4.pd a (D4.pd b f) x
      = fderiv ℝ (fderiv ℝ f) x (ej a) (ej b) := fun a b => by
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h.differentiable (by simp) x
    change fderiv ℝ (fun y => fderiv ℝ f y (ej b)) x (ej a) = _
    rw [fderiv_clm_apply h2 (differentiableAt_const _)]
    simp
  rw [h1, h1]
  exact (hf.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

omit hf in
/-- derivatives of real functions are real -/
theorem conj_pd (hr : ∀ x, conj (f x) = f x) (j : Fin 4) (x : E4) :
    conj (D4.pd j f x) = D4.pd j f x := by
  have h1 : (Complex.conjCLE ∘ f) = f := funext hr
  have h2 := Complex.conjCLE.comp_fderiv (f := f) (x := x)
  rw [h1] at h2
  have h3 := DFunLike.congr_fun h2 (ej j)
  exact h3.symm

end SC

end

end BeatLieb.D4
