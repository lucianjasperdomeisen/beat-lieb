module

public import BeatLieb.Nd.Fam
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal families of test functions

Finitely many vectors of test functions are linear combinations of finitely many vectors of test
functions that are orthonormal in `L²`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

noncomputable section

variable {k ν : ℕ}

/-- vectors of test functions -/
def TV (k ν : ℕ) : Submodule ℝ (Fin ν → Eu k → ℝ) where
  carrier := {f | ∀ a, TF (f a)}
  add_mem' h1 h2 a := (h1 a).add (h2 a)
  zero_mem' _ := TF.zero
  smul_mem' c _ h a := (h a).const_mul c

/-- the same space without a topology -/
def Tt (k ν : ℕ) : Type := TV k ν

instance : AddCommGroup (Tt k ν) := inferInstanceAs (AddCommGroup (TV k ν))
instance : Module ℝ (Tt k ν) := inferInstanceAs (Module ℝ (TV k ν))

/-- the components -/
def Tt.co (f : Tt k ν) : Fin ν → Eu k → ℝ := f.1

theorem Tt.tf (f : Tt k ν) (a : Fin ν) : TF (f.co a) := f.2 a
theorem Tt.add_co (f g : Tt k ν) (a : Fin ν) (z : Eu k) : (f + g).co a z = f.co a z + g.co a z := rfl
theorem Tt.smul_co (c : ℝ) (f : Tt k ν) (a : Fin ν) (z : Eu k) : (c • f).co a z = c * f.co a z := rfl
theorem Tt.zero_co (a : Fin ν) (z : Eu k) : (0 : Tt k ν).co a z = 0 := rfl

theorem Tt.sum_co {ι : Type*} (s : Finset ι) (f : ι → Tt k ν) (a : Fin ν) (z : Eu k) :
    (∑ i ∈ s, f i).co a z = ∑ i ∈ s, (f i).co a z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Tt.add_co, ih]

theorem Tt.int (f g : Tt k ν) (a : Fin ν) : Integrable (fun z => f.co a z * g.co a z) volume :=
  ((f.tf a).mul (g.tf a)).int

/-- the inner product `∑ₐ ∫ fₐ gₐ` -/
@[instance_reducible]
def ipc (k ν : ℕ) : InnerProductSpace.Core ℝ (Tt k ν) where
  inner f g := ∑ a, ∫ z, f.co a z * g.co a z
  conj_inner_symm f g := by
    simp only [conj_trivial]
    exact Finset.sum_congr rfl fun a _ => integral_congr_ae
      (Eventually.of_forall fun z => mul_comm _ _)
  re_inner_nonneg f := by
    rw [RCLike.re_to_real]
    exact Finset.sum_nonneg fun a _ => integral_nonneg fun z => mul_self_nonneg _
  add_left f g h := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_add (f.int h a) (g.int h a)]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [Tt.add_co]; ring)
  smul_left f g c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [Tt.smul_co, conj_trivial]; ring)
  definite f h := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      integral_nonneg fun z => mul_self_nonneg (f.co a z)).mp h
    refine Subtype.ext (funext fun a => ?_)
    have h2 := h1 a (Finset.mem_univ a)
    have h3 : Continuous fun z => f.co a z * f.co a z := (f.tf a).cont.mul (f.tf a).cont
    have h4 := (integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg (f.co a z))
      (f.int f a)).mp h2
    have h5 := (h3.ae_eq_iff_eq volume continuous_const).mp h4
    funext z
    exact mul_self_eq_zero.mp (congrFun h5 z)

/-- **Orthonormalisation.** -/
theorem exists_onb {ι : Type*} [Finite ι] {g : ι → Fin ν → Eu k → ℝ} (hg : ∀ l a, TF (g l a)) :
    ∃ (N : ℕ) (φ : Fin N → Fin ν → Eu k → ℝ) (α : ι → Fin N → ℝ), (∀ i a, TF (φ i a)) ∧
      (∀ i j, ∑ a, ∫ z, φ i a z * φ j a z = if i = j then 1 else 0) ∧
      ∀ l a z, g l a z = ∑ i, α l i * φ i a z := by
  let _ : NormedAddCommGroup (Tt k ν) := (ipc k ν).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Tt k ν) := InnerProductSpace.ofCore (ipc k ν).toCore
  let G : ι → Tt k ν := fun l => ⟨g l, hg l⟩
  let F : Submodule ℝ (Tt k ν) := Submodule.span ℝ (Set.range G)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range G)
  let b := stdOrthonormalBasis ℝ F
  have hG : ∀ l, G l ∈ F := fun l => Submodule.subset_span (Set.mem_range_self l)
  refine ⟨_, fun i => (b i : Tt k ν).co, fun l i => b.repr ⟨G l, hG l⟩ i, fun i a => Tt.tf _ a,
    fun i j => ?_, fun l a z => ?_⟩
  · have h1 : ∑ a, ∫ z, (b i : Tt k ν).co a z * (b j : Tt k ν).co a z = inner ℝ (b i) (b j) := rfl
    rw [h1, b.inner_eq_ite i j]
  · have h1 := congrArg (Subtype.val) (b.sum_repr ⟨G l, hG l⟩)
    have h2 : (∑ i, b.repr ⟨G l, hG l⟩ i • (b i : Tt k ν)) = G l := by
      refine Eq.trans ?_ h1
      simp
    have h3 := congrArg (fun f : Tt k ν => f.co a z) h2
    beta_reduce at h3
    rw [Tt.sum_co] at h3
    exact h3.symm

end

end BeatLieb.V2.Nd
