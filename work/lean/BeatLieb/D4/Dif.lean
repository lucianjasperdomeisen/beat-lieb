module

public import BeatLieb.D4.Jet

/-!
# Constant families and the families for the derivatives

`p0`: no dependence on `x`; `pr`: the ray `(1+x)(α, e)`; `pe`: the energy `(1+x)e`; `pa`: the coupling
`(1+x)α`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

/-! ### Families that do not depend on the parameter -/

section
variable {J : Type} {w : Wt J}

/-- constant family -/
def Cst (A : KOp w) : Prop := ∀ i i', A.a i = A.a i'

theorem Cst.mul {A B : KOp w} (hA : Cst A) (hB : Cst B) : Cst (A * B) := fun i i' => by
  rw [KOp.mul_a, KOp.mul_a, hA i i', hB i i']
theorem Cst.add {A B : KOp w} (hA : Cst A) (hB : Cst B) : Cst (A + B) := fun i i' =>
  RK.ext (funext fun p => by simp [hA i i', hB i i'])
    (funext fun p => funext fun q => by simp [hA i i', hB i i'])
    (funext fun p => funext fun q => by simp [hA i i', hB i i'])
theorem Cst.smul {A : KOp w} (c : ℂ) (hA : Cst A) : Cst (c • A) := fun i i' =>
  RK.ext (funext fun p => by simp [hA i i']) (funext fun p => funext fun q => by simp [hA i i'])
    (funext fun p => funext fun q => by simp [hA i i'])
theorem Cst.sub {A B : KOp w} (hA : Cst A) (hB : Cst B) : Cst (A - B) := fun i i' =>
  RK.ext (funext fun p => by simp [hA i i', hB i i'])
    (funext fun p => funext fun q => by simp [hA i i', hB i i'])
    (funext fun p => funext fun q => by simp [hA i i', hB i i'])
theorem Cst.zero : Cst (0 : KOp w) := fun _ _ => rfl
theorem Cst.one : Cst (1 : KOp w) := fun _ _ => rfl
theorem Cst.tr {A : KOp w} (hA : Cst A) (i i' : J) : KOp.tr A i = KOp.tr A i' := by
  rw [KOp.tr, KOp.tr, hA i i']

end

/-! ### Words with the same letters -/

theorem od_none1 : od [none] = -2 := rfl
theorem od_some1 (j : Fin 4) : od [some j] = 1 := rfl
theorem od_cons (a : Lt) (F : List Lt) : od (a :: F) = od [a] + od F := by
  rw [← od_append]; rfl

/-! ### The three families -/

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)

theorem jx_lo (x : Jx) : 1 / 2 ≤ 1 + x.1 := by have := (abs_le.mp x.2).1; linarith
theorem jx_hi (x : Jx) : 1 + x.1 ≤ 3 / 2 := by have := (abs_le.mp x.2).2; linarith

include hα he

/-- no dependence on `x` -/
theorem p0 : Par wx (fun _ => α) (fun _ => e) :=
  ⟨fun _ => hα, ⟨α, hα, fun _ => le_rfl⟩, ⟨e, he, fun _ => by simp [wx]⟩,
    ⟨e, he.le, fun _ => by simp [wx]⟩⟩

/-- the ray `(1+x)(α, e)` -/
theorem pr : Par wx (fun x => (1 + x.1) * α) (fun x => (1 + x.1) * e) :=
  ⟨fun x => mul_nonneg (by linarith [jx_lo x]) hα,
    ⟨3 / 2 * α, by positivity, fun x => mul_le_mul_of_nonneg_right (jx_hi x) hα⟩,
    ⟨1 / 2 * e, by positivity, fun x => by
      simpa [wx] using mul_le_mul_of_nonneg_right (jx_lo x) he.le⟩,
    ⟨3 / 2 * e, by positivity, fun x => by
      simpa [wx] using mul_le_mul_of_nonneg_right (jx_hi x) he.le⟩⟩

/-- the energy `(1+x)e` -/
theorem pe : Par wx (fun _ => α) (fun x => (1 + x.1) * e) :=
  ⟨fun _ => hα, ⟨α, hα, fun _ => le_rfl⟩,
    ⟨1 / 2 * e, by positivity, fun x => by
      simpa [wx] using mul_le_mul_of_nonneg_right (jx_lo x) he.le⟩,
    ⟨3 / 2 * e, by positivity, fun x => by
      simpa [wx] using mul_le_mul_of_nonneg_right (jx_hi x) he.le⟩⟩

/-- the coupling `(1+x)α` -/
theorem pa : Par wx (fun x => (1 + x.1) * α) (fun _ => e) :=
  ⟨fun x => mul_nonneg (by linarith [jx_lo x]) hα,
    ⟨3 / 2 * α, by positivity, fun x => mul_le_mul_of_nonneg_right (jx_hi x) hα⟩,
    ⟨e, he, fun _ => by simp [wx]⟩, ⟨e, he.le, fun _ => by simp [wx]⟩⟩

end

end

end BeatLieb.D4
