module

public import BeatLieb.D4.Form
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Fin.VecNotation

/-!
# Operators that differ only in the first order part

The first order part `k1` of an operator is bookkeeping. `Sm A B` says that `A` and `B` are the same
operator. Between two operators without multiplication part, and to the right of an operator without
multiplication and first order part, only the operator matters.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {J : Type} {w : Wt J}

/-- the same operators, maybe with different first order parts -/
structure Sm (A B : KOp w) : Prop where
  D : ∀ i p, (A.a i).D p = (B.a i).D p
  k : ∀ i p q, (A.a i).k p q = (B.a i).k p q

namespace Sm

theorem refl (A : KOp w) : Sm A A := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem add {A A' B B' : KOp w} (h : Sm A A') (h' : Sm B B') : Sm (A + B) (A' + B') :=
  ⟨fun i p => by rw [KOp.add_D, KOp.add_D, h.D, h'.D], fun i p q => by
    rw [KOp.add_k, KOp.add_k, h.k, h'.k]⟩

theorem smul {A A' : KOp w} (c : ℂ) (h : Sm A A') : Sm (c • A) (c • A') :=
  ⟨fun i p => by rw [KOp.smul_D, KOp.smul_D, h.D], fun i p q => by
    rw [KOp.smul_k, KOp.smul_k, h.k]⟩

theorem mul {A A' B B' : KOp w} (h : Sm A A') (h' : Sm B B') : Sm (A * B) (A' * B') :=
  ⟨fun i p => by rw [KOp.mul_D, KOp.mul_D, h.D, h'.D], fun i p q => by
    rw [KOp.mul_k, KOp.mul_k]; simp only [h.D, h.k, h'.D, h'.k]⟩

theorem sum {ι : Type*} (S : Finset ι) {A B : ι → KOp w} (h : ∀ c ∈ S, Sm (A c) (B c)) :
    Sm (∑ c ∈ S, A c) (∑ c ∈ S, B c) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact refl _
  | insert c S hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc]
    exact (h c (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- between two pure kernels only the operator matters -/
theorem mid {A X X' C : KOp w} (h : Sm X X') (hA : ∀ i p, (A.a i).D p = 0)
    (hC : ∀ i p, (C.a i).D p = 0) : A * X * C = A * X' * C := by
  have h1 := ((refl A).mul h).mul (refl C)
  refine KOp.ext' h1.D h1.k fun i p q => ?_
  have e : ∀ Y : KOp w, ((A * Y * C).a i).k1 p q = 0 := fun Y => by
    rw [KOp.mul_k1, KOp.mul_D, hA, hC]; ring
  rw [e, e]

/-- to the right of a pure kernel without first order part only the operator matters -/
theorem right {A X X' : KOp w} {s : ℤ} (h : Sm X X') (hA : KOp.Pn s A) : A * X = A * X' := by
  have h1 := (refl A).mul h
  refine KOp.ext' h1.D h1.k fun i p q => ?_
  have e : ∀ Y : KOp w, ((A * Y).a i).k1 p q = 0 := fun Y => by
    rw [KOp.mul_k1, hA.1.1, hA.2]; ring
  rw [e, e]

end Sm

theorem sq_coe {x : ℝ} (hx : 0 ≤ x) : ((√x : ℝ) : ℂ) * ((√x : ℝ) : ℂ) = x := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)

theorem ca_mul (A : KOp w1) : (pt hα he).ca * A = (α : ℂ) • A :=
  KOp.ext' (fun i p => by rw [Par.ca, KOp.cc_mul_D, KOp.smul_D]) (fun i p q => by
    rw [Par.ca, KOp.cc_mul_k, KOp.smul_k]) fun i p q => by rw [Par.ca, KOp.cc_mul_k1, KOp.smul_k1]

theorem ce_mul (A : KOp w1) : (pt hα he).ce * A = (e : ℂ) • A :=
  KOp.ext' (fun i p => by rw [Par.ce, KOp.cc_mul_D, KOp.smul_D]) (fun i p q => by
    rw [Par.ce, KOp.cc_mul_k, KOp.smul_k]) fun i p q => by rw [Par.ce, KOp.cc_mul_k1, KOp.smul_k1]

end

theorem sm_Vr {f : E4 → ℂ} (hf : RT f) : Sm (Vr w hf) (Mr w hf) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end

end BeatLieb.D4
