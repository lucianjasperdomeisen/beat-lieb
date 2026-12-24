module

public import BeatLieb.D4.Dif

/-!
# Translations in momentum space by a small vector
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

theorem norm_shx (j : Fin 4) (x : Jx) : ‖x.1 • ej j‖ ≤ 1 := by
  have h1 : ‖ej j‖ = 1 := by simp [ej]
  rw [norm_smul, h1, mul_one, Real.norm_eq_abs]
  linarith [x.2]

/-- translation by `x eⱼ` -/
def sx (j : Fin 4) : KOp wx → KOp wx := KOp.sh (fun x : Jx => x.1 • ej j) (norm_shx j)

theorem ej_apply (j k : Fin 4) : (ej j) k = if k = j then 1 else 0 := by
  simp [ej, PiLp.single_apply]

theorem dl_perm {f : Gl → ℝ} (hf : PI f) (j : Fin 4) {L L' : Gl} (hL : L.Perm L') :
    dl j L f = dl j L' f := by
  induction hL generalizing f with
  | nil => rfl
  | cons x hl ih => simp only [dl, hf _ _ hl, ih (hf.cons x)]
  | swap x y L =>
    simp only [dl]
    have : (dl j L fun L' => f (y :: x :: L')) = dl j L fun L' => f (x :: y :: L') := by
      congr 1; funext L'; exact hf _ _ (List.Perm.swap _ _ _)
    rw [this]; ring
  | trans _ _ ih1 ih2 => rw [ih1 hf, ih2 hf]

end

end BeatLieb.D4
