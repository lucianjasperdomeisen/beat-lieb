module

public import BeatLieb.D4.KTr
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Basic

/-!
# Matrices over the ring of momentum space operators

`KOp ν w` is the ring of `ν × ν` matrices over the ring `D4.KOp w`. Orders, the renormalised trace,
adjoints and translations are defined entrywise, `tr A = ∑_a tr A_aa`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {J : Type} {w : Wt J} {ν : ℕ}

/-- `ν × ν` matrices of families of operators -/
abbrev KOp (ν : ℕ) (w : Wt J) := Matrix (Fin ν) (Fin ν) (D4.KOp w)

theorem sum_D {ι : Type*} (S : Finset ι) (A : ι → D4.KOp w) (i : J) (p : E4) :
    ((∑ c ∈ S, A c).a i).D p = ∑ c ∈ S, ((A c).a i).D p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, D4.KOp.add_D, ih]

theorem sum_k {ι : Type*} (S : Finset ι) (A : ι → D4.KOp w) (i : J) (p q : E4) :
    ((∑ c ∈ S, A c).a i).k p q = ∑ c ∈ S, ((A c).a i).k p q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, D4.KOp.add_k, ih]

theorem sum_k1 {ι : Type*} (S : Finset ι) (A : ι → D4.KOp w) (i : J) (p q : E4) :
    ((∑ c ∈ S, A c).a i).k1 p q = ∑ c ∈ S, ((A c).a i).k1 p q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, D4.KOp.add_k1, ih]

namespace KOp

theorem ext' {A B : KOp ν w} (hD : ∀ a b i p, ((A a b).a i).D p = ((B a b).a i).D p)
    (hk : ∀ a b i p q, ((A a b).a i).k p q = ((B a b).a i).k p q)
    (h1 : ∀ a b i p q, ((A a b).a i).k1 p q = ((B a b).a i).k1 p q) : A = B :=
  Matrix.ext fun a b => D4.KOp.ext' (hD a b) (hk a b) (h1 a b)

/-! ### Orders -/

/-- order `s` -/
def W (s : ℤ) (A : KOp ν w) : Prop := ∀ a b, D4.KOp.W s (A a b)

theorem W.mono {s t : ℤ} {A : KOp ν w} (h : W s A) (hst : s ≤ t) : W t A :=
  fun a b => (h a b).mono hst

theorem W.zero (s : ℤ) : W s (0 : KOp ν w) := fun _ _ => D4.KOp.W.zero s

theorem W.diag {s : ℤ} {d : D4.KOp w} (h : D4.KOp.W s d) :
    W s (Matrix.diagonal fun _ => d : KOp ν w) := fun a b => by
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact h
  · exact D4.KOp.W.zero s

theorem W.one : W 0 (1 : KOp ν w) := W.diag D4.KOp.W.one

theorem W.add {s : ℤ} {A B : KOp ν w} (h : W s A) (h' : W s B) : W s (A + B) :=
  fun a b => (h a b).add (h' a b)

theorem W.smul {s : ℤ} {A : KOp ν w} (c : ℂ) (h : W s A) : W s (c • A) := fun a b => (h a b).smul c

theorem W.neg {s : ℤ} {A : KOp ν w} (h : W s A) : W s (-A) := fun a b => (h a b).neg

theorem W.sub {s : ℤ} {A B : KOp ν w} (h : W s A) (h' : W s B) : W s (A - B) :=
  fun a b => (h a b).sub (h' a b)

theorem W.mul {s t : ℤ} {A B : KOp ν w} (h : W s A) (h' : W t B) : W (s + t) (A * B) := fun a b => by
  rw [Matrix.mul_apply]
  exact D4.KOp.W.sum _ _ fun c _ => (h a c).mul (h' c b)

theorem W.sum {s : ℤ} {ι : Type*} (S : Finset ι) (A : ι → KOp ν w) (h : ∀ a ∈ S, W s (A a)) :
    W s (∑ a ∈ S, A a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using W.zero s
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-! ### The trace -/

/-- the renormalised trace of a family -/
def tr (A : KOp ν w) (i : J) : ℂ := ∑ a, D4.KOp.tr (A a a) i

/-- the kernel without its first order part is of trace class: order `-5` -/
def Tc (A : KOp ν w) : Prop := ∀ a b, D4.KOp.Tc (A a b)

theorem W.tc {s : ℤ} {A : KOp ν w} (h : W s A) (hs : s ≤ -1) : Tc A := fun a b => (h a b).tc hs

theorem Tc.add {A B : KOp ν w} (h : Tc A) (h' : Tc B) : Tc (A + B) := fun a b => (h a b).add (h' a b)
theorem Tc.smul {A : KOp ν w} (c : ℂ) (h : Tc A) : Tc (c • A) := fun a b => (h a b).smul c
theorem Tc.neg {A : KOp ν w} (h : Tc A) : Tc (-A) := fun a b => (h a b).neg
theorem Tc.zero : Tc (0 : KOp ν w) := fun _ _ => D4.KOp.Tc.zero
theorem Tc.sub {A B : KOp ν w} (h : Tc A) (h' : Tc B) : Tc (A - B) := fun a b => (h a b).sub (h' a b)

theorem Tc.sum {ι : Type*} (S : Finset ι) (A : ι → KOp ν w) (h : ∀ a ∈ S, Tc (A a)) :
    Tc (∑ a ∈ S, A a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Tc.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem tr_add {A B : KOp ν w} (hA : Tc A) (hB : Tc B) (i : J) :
    tr (A + B) i = tr A i + tr B i := by
  simp only [tr, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => D4.KOp.tr_add (hA a a) (hB a a) i

theorem tr_smul (c : ℂ) (A : KOp ν w) (i : J) : tr (c • A) i = c * tr A i := by
  simp only [tr, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => D4.KOp.tr_smul c _ i

theorem tr_neg (A : KOp ν w) (i : J) : tr (-A) i = -tr A i := by
  simp only [tr, Matrix.neg_apply, D4.KOp.tr_neg, Finset.sum_neg_distrib]

theorem tr_zero (i : J) : tr (0 : KOp ν w) i = 0 := by
  simp only [tr, Matrix.zero_apply, D4.KOp.tr_zero, Finset.sum_const_zero]

theorem tr_sub {A B : KOp ν w} (hA : Tc A) (hB : Tc B) (i : J) :
    tr (A - B) i = tr A i - tr B i := by
  rw [sub_eq_add_neg, tr_add hA hB.neg, tr_neg, sub_eq_add_neg]

theorem tr_sum {ι : Type*} (S : Finset ι) (A : ι → KOp ν w) (h : ∀ a ∈ S, Tc (A a)) (i : J) :
    tr (∑ a ∈ S, A a) i = ∑ a ∈ S, tr (A a) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tr_zero i
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tr_add (h a (Finset.mem_insert_self _ _))
      (Tc.sum S A fun b hb => h b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => h b (Finset.mem_insert_of_mem hb)]

theorem tr_mul {A B : KOp ν w} (h : ∀ a c, D4.KOp.Tc (A a c * B c a)) (i : J) :
    tr (A * B) i = ∑ a, ∑ c, D4.KOp.tr (A a c * B c a) i := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply]
  exact D4.KOp.tr_sum _ _ (fun c _ => h a c) i

theorem tr_comm_aux {A B : KOp ν w} (h1 : ∀ a c, D4.KOp.Tc (A a c * B c a))
    (h2 : ∀ a c, D4.KOp.Tc (B a c * A c a)) {i : J}
    (h3 : ∀ a c, D4.KOp.tr (A a c * B c a) i = D4.KOp.tr (B c a * A a c) i) :
    tr (A * B) i = tr (B * A) i := by
  rw [tr_mul h1, tr_mul h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => h3 c a

theorem tr_comm {s t : ℤ} {A B : KOp ν w} (hA : W s A) (hB : W t B) (hst : s + t ≤ -1) (i : J) :
    tr (A * B) i = tr (B * A) i :=
  tr_comm_aux (fun a c => ((hA a c).mul (hB c a)).tc hst)
    (fun a c => ((hB a c).mul (hA c a)).tc (by omega))
    fun a c => D4.KOp.tr_comm (hA a c) (hB c a) hst i

/-! ### Pure kernels -/

/-- no multiplication part, and a kernel of order `s` -/
def Kn (s : ℤ) (A : KOp ν w) : Prop := ∀ a b, D4.KOp.Kn s (A a b)

/-- no multiplication part, no first order part, and a kernel of order `s` -/
def Pn (s : ℤ) (A : KOp ν w) : Prop := ∀ a b, D4.KOp.Pn s (A a b)

theorem Pn.kn {s : ℤ} {A : KOp ν w} (h : Pn s A) : Kn s A := fun a b => (h a b).1

theorem Kn.mono {s t : ℤ} {A : KOp ν w} (h : Kn s A) (hst : s ≤ t) : Kn t A :=
  fun a b => (h a b).mono hst

theorem Pn.mono {s t : ℤ} {A : KOp ν w} (h : Pn s A) (hst : s ≤ t) : Pn t A :=
  fun a b => (h a b).mono hst

theorem Pn.tc {s : ℤ} {A : KOp ν w} (h : Pn s A) (hs : s ≤ -5) : Tc A := fun a b => (h a b).tc hs

theorem Pn.toW {s : ℤ} {A : KOp ν w} (h : Pn s A) : W (s + 4) A := fun a b => (h a b).toW

theorem W.toKn {s : ℤ} {A : KOp ν w} (h : W s A) (h0 : ∀ a b i p, ((A a b).a i).D p = 0) :
    Kn (s - 2) A := fun a b => (h a b).toKn (h0 a b)

theorem Kn.add {s : ℤ} {A B : KOp ν w} (h : Kn s A) (h' : Kn s B) : Kn s (A + B) :=
  fun a b => (h a b).add (h' a b)

theorem Kn.smul {s : ℤ} {A : KOp ν w} (c : ℂ) (h : Kn s A) : Kn s (c • A) := fun a b => (h a b).smul c

theorem Kn.zero (s : ℤ) : Kn s (0 : KOp ν w) := fun _ _ => D4.KOp.Kn.zero s

theorem Pn.add {s : ℤ} {A B : KOp ν w} (h : Pn s A) (h' : Pn s B) : Pn s (A + B) :=
  fun a b => (h a b).add (h' a b)

theorem Pn.smul {s : ℤ} {A : KOp ν w} (c : ℂ) (h : Pn s A) : Pn s (c • A) := fun a b => (h a b).smul c

theorem Pn.zero (s : ℤ) : Pn s (0 : KOp ν w) := fun _ _ => D4.KOp.Pn.zero s

theorem Pn.sum' {s : ℤ} {ι : Type*} (S : Finset ι) (A : ι → D4.KOp w)
    (h : ∀ a ∈ S, D4.KOp.Pn s (A a)) : D4.KOp.Pn s (∑ a ∈ S, A a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using D4.KOp.Pn.zero s
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem Kn.sum' {s : ℤ} {ι : Type*} (S : Finset ι) (A : ι → D4.KOp w)
    (h : ∀ a ∈ S, D4.KOp.Kn s (A a)) : D4.KOp.Kn s (∑ a ∈ S, A a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using D4.KOp.Kn.zero s
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem Kn.mul_W {s t : ℤ} {A B : KOp ν w} (h : Kn s A) (h' : W t B) : Kn (s + t) (A * B) :=
  fun a b => by
    rw [Matrix.mul_apply]
    exact Kn.sum' _ _ fun c _ => (h a c).mul_W (h' c b)

theorem W.mul_Kn {s t : ℤ} {A B : KOp ν w} (h : W s A) (h' : Kn t B) : Kn (s + t) (A * B) :=
  fun a b => by
    rw [Matrix.mul_apply]
    exact Kn.sum' _ _ fun c _ => (h a c).mul_Kn (h' c b)

/-- the product of two pure kernels has no first order part -/
theorem Kn.mul {s t : ℤ} {A B : KOp ν w} (h : Kn s A) (h' : Kn t B) : Pn (s + t) (A * B) :=
  fun a b => by
    rw [Matrix.mul_apply]
    exact Pn.sum' _ _ fun c _ => (h a c).mul (h' c b)

theorem Pn.mul_W {s t : ℤ} {A B : KOp ν w} (h : Pn s A) (h' : W t B) : Pn (s + t) (A * B) :=
  fun a b => by
    rw [Matrix.mul_apply]
    exact Pn.sum' _ _ fun c _ => (h a c).mul_W (h' c b)

theorem W.mul_Pn {s t : ℤ} {A B : KOp ν w} (h : W s A) (h' : Pn t B) : Pn (s + t) (A * B) :=
  fun a b => by
    rw [Matrix.mul_apply]
    exact Pn.sum' _ _ fun c _ => (h a c).mul_Pn (h' c b)

/-- cyclicity for two pure kernels -/
theorem Kn.tr_comm {s t : ℤ} {A B : KOp ν w} (hA : Kn s A) (hB : Kn t B) (hst : s + t ≤ -5) (i : J) :
    tr (A * B) i = tr (B * A) i :=
  tr_comm_aux (fun a c => ((hA a c).mul (hB c a)).tc hst)
    (fun a c => ((hB a c).mul (hA c a)).tc (by omega))
    fun a c => (hA a c).tr_comm (hB c a) hst i

/-- cyclicity if one factor is a pure kernel without first order part -/
theorem Pn.tr_comm {s t : ℤ} {A B : KOp ν w} (hA : Pn s A) (hB : W t B) (hst : s + t ≤ -5) (i : J) :
    tr (A * B) i = tr (B * A) i :=
  tr_comm_aux (fun a c => ((hA a c).mul_W (hB c a)).tc hst)
    (fun a c => ((hB a c).mul_Pn (hA c a)).tc (by omega))
    fun a c => (hA a c).tr_comm (hB c a) hst i

/-- the trace of an operator of order `s ≤ -1` is `O(ℓ^s)` -/
theorem W.tr_le {s : ℤ} {A : KOp ν w} (h : W s A) (hs : s ≤ -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖tr A i‖ ≤ C * w.l i ^ s := by
  have h1 := fun a => (h a a).tr_le hs
  choose C hC hb using h1
  refine ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC a, fun i => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hb a i)

/-- the trace of a pure kernel of order `s ≤ -5` is `O(ℓ^(s+4))` -/
theorem Pn.tr_bound {s : ℤ} {A : KOp ν w} (h : Pn s A) (hs : s ≤ -5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖tr A i‖ ≤ C * w.l i ^ (s + 4) := by
  have h1 := fun a => D4.KOp.tr_bound (h a a).ok2 hs
  choose C hC hb using h1
  refine ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC a, fun i => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hb a i)

theorem tr_bdd {A : KOp ν w} (h : Tc A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖tr A i‖ ≤ C := by
  have h1 := fun a => D4.KOp.tr_bdd (h a a)
  choose C hC hb using h1
  exact ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC a, fun i =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hb a i)⟩

/-! ### Adjoints -/

theorem star_co (A : KOp ν w) (a b : Fin ν) : (star A) a b = star (A b a) := rfl

theorem star_smul' (c : ℂ) (A : KOp ν w) : star (c • A) = conj c • star A :=
  Matrix.ext fun a b => D4.KOp.star_smul' c (A b a)

theorem W.star {s : ℤ} {A : KOp ν w} (h : W s A) : W s (star A) := fun a b => (h b a).star

theorem Kn.star {s : ℤ} {A : KOp ν w} (h : Kn s A) : Kn s (star A) := fun a b => (h b a).star

theorem Pn.star {s : ℤ} {A : KOp ν w} (h : Pn s A) : Pn s (star A) := fun a b => (h b a).star

theorem tr_star (A : KOp ν w) (i : J) : tr (star A) i = conj (tr A i) := by
  rw [tr, tr, map_sum]
  exact Finset.sum_congr rfl fun a _ => D4.KOp.tr_star (A a a) i

theorem tr_mul_star_nonneg {s : ℤ} {X : KOp ν w} {i : J} (h : Kn s X) (hs : s + s ≤ -5) :
    0 ≤ (tr (X * star X) i).re := by
  have h1 : ∀ a c, D4.KOp.Tc (X a c * (star X) c a) := fun a c =>
    ((h a c).mul (h a c).star).tc hs
  rw [tr_mul h1, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun c _ => D4.KOp.tr_mul_star_nonneg fun p => (h a c).1 i p

/-! ### Multipliers and central elements -/

/-- `d` on every component -/
def di (d : D4.KOp w) : KOp ν w := Matrix.diagonal fun _ => d

theorem di_co (d : D4.KOp w) (a b : Fin ν) : (di d : KOp ν w) a b = if a = b then d else 0 := by
  rw [di, Matrix.diagonal_apply]

theorem di_mul_co (d : D4.KOp w) (A : KOp ν w) (a b : Fin ν) : (di d * A : KOp ν w) a b = d * A a b :=
  Matrix.diagonal_mul _ _ _ _

theorem mul_di_co (d : D4.KOp w) (A : KOp ν w) (a b : Fin ν) : (A * di d : KOp ν w) a b = A a b * d :=
  Matrix.mul_diagonal _ _ _ _

theorem di_mul (d d' : D4.KOp w) : (di d * di d' : KOp ν w) = di (d * d') :=
  Matrix.diagonal_mul_diagonal _ _

theorem di_add (d d' : D4.KOp w) : (di d + di d' : KOp ν w) = di (d + d') :=
  Matrix.diagonal_add _ _

theorem di_neg (d : D4.KOp w) : (-di d : KOp ν w) = di (-d) := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.neg_apply, di_co, di_co]; split_ifs <;> simp

theorem di_smul (c : ℂ) (d : D4.KOp w) : (c • di d : KOp ν w) = di (c • d) := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.smul_apply, di_co, di_co]; split_ifs <;> simp

theorem di_one : (di 1 : KOp ν w) = 1 := Matrix.diagonal_one

theorem di_zero : (di 0 : KOp ν w) = 0 := Matrix.diagonal_zero

theorem di_sum {ι : Type*} (S : Finset ι) (d : ι → D4.KOp w) :
    (∑ c ∈ S, di (d c) : KOp ν w) = di (∑ c ∈ S, d c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [di_zero]
  | insert c S hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, ih, di_add]

theorem star_di (d : D4.KOp w) : star (di d : KOp ν w) = di (star d) := by
  refine Matrix.ext fun a b => ?_
  rw [star_co, di_co, di_co]
  rcases eq_or_ne a b with rfl | h
  · rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right h.symm, star_zero]

theorem W.di {s : ℤ} {d : D4.KOp w} (h : D4.KOp.W s d) : W s (KOp.di d : KOp ν w) := W.diag h

/-- multiplication by `m i p` -/
def dg (m : J → E4 → ℂ) (h1 : ∀ i, StronglyMeasurable (m i)) (h2 : ∃ s, w.OD s m) : KOp ν w :=
  di (D4.KOp.dg m h1 h2)

theorem W.dg {m : J → E4 → ℂ} {h1 : ∀ i, StronglyMeasurable (m i)} {h2 : ∃ s, w.OD s m} {s : ℤ}
    (h : w.OD s m) : W s (dg m h1 h2 : KOp ν w) := W.diag (D4.KOp.W.dg h)

/-- `c i`, a scalar depending on the parameter -/
def cc (c : J → ℂ) (h : ∃ s, w.OD s fun i _ => c i) : KOp ν w := di (D4.KOp.cc c h)

theorem cc_comm {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp ν w) :
    cc c h * A = A * cc c h :=
  Matrix.ext fun a b => by rw [cc, di_mul_co, mul_di_co, D4.KOp.cc_comm]

theorem tr_cc {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp ν w) (i : J) :
    tr (cc c h * A) i = c i * tr A i := by
  rw [tr, tr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cc, di_mul_co, D4.KOp.tr_cc]

theorem W.cc {c : J → ℂ} {s : ℤ} {h : ∃ s, w.OD s fun i _ => c i} (h' : w.OD s fun i _ => c i) :
    W s (cc c h : KOp ν w) := W.diag (D4.KOp.W.cc h')

/-! ### Translations -/

theorem sh_add' {h : J → E4} {hh : ∀ i, ‖h i‖ ≤ 1} (A B : D4.KOp w) :
    D4.KOp.sh h hh (A + B) = D4.KOp.sh h hh A + D4.KOp.sh h hh B :=
  D4.KOp.ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp

theorem sh_zero' {h : J → E4} {hh : ∀ i, ‖h i‖ ≤ 1} : D4.KOp.sh h hh (0 : D4.KOp w) = 0 :=
  D4.KOp.ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp

theorem sh_sum' {h : J → E4} {hh : ∀ i, ‖h i‖ ≤ 1} {ι : Type*} (S : Finset ι) (A : ι → D4.KOp w) :
    D4.KOp.sh h hh (∑ c ∈ S, A c) = ∑ c ∈ S, D4.KOp.sh h hh (A c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sh_zero']
  | insert c S hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, sh_add', ih]

/-- translation by `h` in momentum space -/
def sh (h : J → E4) (hh : ∀ i, ‖h i‖ ≤ 1) (A : KOp ν w) : KOp ν w :=
  Matrix.of fun a b => D4.KOp.sh h hh (A a b)

section sh
variable {h : J → E4} {hh : ∀ i, ‖h i‖ ≤ 1}

theorem sh_co (A : KOp ν w) (a b : Fin ν) : sh h hh A a b = D4.KOp.sh h hh (A a b) := rfl

theorem sh_mul (A B : KOp ν w) : sh h hh (A * B) = sh h hh A * sh h hh B :=
  Matrix.ext fun a b => by
    rw [sh_co, Matrix.mul_apply, Matrix.mul_apply, sh_sum']
    exact Finset.sum_congr rfl fun c _ => D4.KOp.sh_mul (hh := hh) _ _

theorem sh_di (d : D4.KOp w) : sh h hh (di d : KOp ν w) = di (D4.KOp.sh h hh d) :=
  Matrix.ext fun a b => by
    rw [sh_co, di_co, di_co]; split_ifs
    · rfl
    · exact sh_zero'

theorem sh_one : sh h hh (1 : KOp ν w) = 1 := by
  rw [← di_one, sh_di, D4.KOp.sh_one]

theorem sh_sub (A B : KOp ν w) : sh h hh (A - B) = sh h hh A - sh h hh B :=
  Matrix.ext fun a b => D4.KOp.sh_sub (hh := hh) _ _

theorem tr_sh (A : KOp ν w) (i : J) : tr (sh h hh A) i = tr A i :=
  Finset.sum_congr rfl fun a _ => D4.KOp.tr_sh (hh := hh) (A a a) i

end sh

end KOp

/-! ### One parameter -/

/-- matrices of operators -/
abbrev RKm (ν : ℕ) := Fin ν → Fin ν → RK

namespace RKm

/-- product of matrices of operators -/
def mul (A B : RKm ν) : RKm ν := fun a b =>
  ⟨fun p => ∑ c, ((A a c).mul (B c b)).D p, fun p q => ∑ c, ((A a c).mul (B c b)).k p q,
    fun p q => ∑ c, ((A a c).mul (B c b)).k1 p q⟩

def one : RKm ν := fun a b => if a = b then RK.one else ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- the renormalised trace -/
def tr (A : RKm ν) : ℂ := ∑ a, (A a a).tr

end RKm

/-- the value of a family at the parameter `i` -/
def KOp.at (A : KOp ν w) (i : J) : RKm ν := fun a b => (A a b).a i

theorem KOp.mul_a (A B : KOp ν w) (i : J) : KOp.at (A * B) i = (KOp.at A i).mul (KOp.at B i) := by
  funext a b
  refine RK.ext (funext fun p => ?_) (funext fun p => funext fun q => ?_)
    (funext fun p => funext fun q => ?_)
  · change (((A * B) a b).a i).D p = _
    rw [Matrix.mul_apply, sum_D]; rfl
  · change (((A * B) a b).a i).k p q = _
    rw [Matrix.mul_apply, sum_k]; rfl
  · change (((A * B) a b).a i).k1 p q = _
    rw [Matrix.mul_apply, sum_k1]; rfl

theorem KOp.one_a (i : J) : KOp.at (1 : KOp ν w) i = RKm.one := by
  funext a b
  change ((1 : KOp ν w) a b).a i = if a = b then RK.one else ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  rw [Matrix.one_apply]
  split_ifs <;> rfl

theorem KOp.tr_a (A : KOp ν w) (i : J) : KOp.tr A i = (KOp.at A i).tr := rfl

end

end BeatLieb.D4.Nd
