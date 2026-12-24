module

public import BeatLieb.D4.FreeOps

/-!
# Modulations `e^{2πi⟨a,x⟩}` and their action on Fourier multipliers
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

/-- `e^{2πi⟨a,x⟩}` -/
def chi (a x : E4) : ℂ := Complex.exp ((2 * π * inner ℝ a x : ℝ) * I)

theorem norm_chi (a x : E4) : ‖chi a x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem BC_chi (a : E4) : BC (chi a) := by
  refine ⟨?_, 1, fun x => (norm_chi a x).le⟩
  have : Continuous fun x : E4 => 2 * π * inner ℝ a x := by fun_prop
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp this).mul continuous_const)

theorem temperate_chi (a : E4) : (chi a).HasTemperateGrowth := by
  have h : (fun x : E4 => 2 * π * inner ℝ a x).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

theorem chi_conj_mul (a x : E4) : conj (chi a x) * chi a x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_chi]; norm_num

theorem star_mul_chi (a : E4) : star (mulOp (chi a)) * mulOp (chi a) = 1 := by
  rw [star_mulOp (BC_chi a), mulOp_mul (BC_chi a).star' (BC_chi a), ← mulOp_one]
  congr 1; funext x; exact chi_conj_mul a x

theorem mul_star_chi (a : E4) : mulOp (chi a) * star (mulOp (chi a)) = 1 := by
  rw [star_mulOp (BC_chi a), mulOp_mul (BC_chi a) (BC_chi a).star', ← mulOp_one]
  congr 1; funext x; rw [mul_comm]; exact chi_conj_mul a x

theorem fourier_chi (a : E4) (f : 𝓢(E4, ℂ)) :
    𝓕 (smulLeftCLM ℂ (chi a) f) = compSubConstCLM ℂ a (𝓕 f) := by
  ext ξ
  rw [compSubConstCLM_apply, fourier_coe, fourier_coe, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [smulLeftCLM_apply_apply (temperate_chi a), smul_smul, chi, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, real_inner_comm a v]
  push_cast; ring

/-- translation `f ↦ f(· - a)` on `L²` -/
def Ta (a : E4) : L2 →L[ℂ] L2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E4 => x - a)
    (measurePreserving_sub_right volume a)).toContinuousLinearMap

theorem coeFn_Ta (a : E4) (f : L2) : Ta a f =ᵐ[volume] fun x => f (x - a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)

theorem ae_sub {p : E4 → Prop} (a : E4) (h : ∀ᵐ x ∂(volume : Measure E4), p x) :
    ∀ᵐ x ∂(volume : Measure E4), p (x - a) :=
  (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae h

theorem Ta_em (a : E4) (f : 𝓢(E4, ℂ)) : Ta a (em f) = em (compSubConstCLM ℂ a f) := by
  apply Lp.ext
  filter_upwards [coeFn_Ta a (em f), ae_sub a (coeFn_em f), coeFn_em (compSubConstCLM ℂ a f)]
    with x h1 h2 h3
  rw [h1, h2, h3, compSubConstCLM_apply]

theorem Fo_chi (a : E4) : Fo * mulOp (chi a) = Ta a * Fo := by
  refine ext_em fun f => ?_
  change Fo (mulOp (chi a) (em f)) = Ta a (Fo (em f))
  rw [mulOp_em (BC_chi a) (temperate_chi a), Fo_em, Fo_em, Ta_em, fourier_chi]

end

end BeatLieb.D4
