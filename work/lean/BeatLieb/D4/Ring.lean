module

public import BeatLieb.D4.Weight
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Algebra.Basic

/-!
# The filtered ring of operators "multiplication + integral kernel" in momentum space

`RK` is a triple `(D, k, k1)`: `(Au)(p) = D(p)u(p) + ∫ k(p,q)u(q)dq`, and `k1` is the part of the kernel
that is of first order in the potential. `KOp w` is the ring of families of such triples, indexed by
`i ∈ J`, with bounds that are uniform in `i`. The trace is the trace of `k - k1`. In four dimensions
the first order part has to be subtracted, because `k` itself is not of trace class for the words
that are needed.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- multiplication by `D` plus the integral operator with kernel `k`; `k1` is the first order part
of `k` -/
@[ext] structure RK where
  D : E4 → ℂ
  k : E4 → E4 → ℂ
  k1 : E4 → E4 → ℂ

namespace RK

/-- product of operators -/
def mul (A B : RK) : RK :=
  ⟨fun p => A.D p * B.D p,
    fun p q => A.D p * B.k p q + A.k p q * B.D q + ∫ r, A.k p r * B.k r q,
    fun p q => A.D p * B.k1 p q + A.k1 p q * B.D q⟩

def one : RK := ⟨fun _ => 1, fun _ _ => 0, fun _ _ => 0⟩

/-- the renormalised trace: the trace of the kernel without its first order part -/
def tr (A : RK) : ℂ := ∫ p, (A.k p p - A.k1 p p)

end RK

variable {J : Type}

/-- a family of operators with uniform bounds -/
@[ext] structure KOp (w : Wt J) where
  a : J → RK
  mD : ∀ i, StronglyMeasurable (a i).D
  mK : ∀ i, StronglyMeasurable fun z : E4 × E4 => (a i).k z.1 z.2
  mK1 : ∀ i, StronglyMeasurable fun z : E4 × E4 => (a i).k1 z.1 z.2
  fin : ∃ s : ℤ, w.OD s (fun i => (a i).D) ∧ w.OK s (fun i => (a i).k)

namespace KOp

variable {w : Wt J}

theorem ext' {A B : KOp w} (hD : ∀ i p, (A.a i).D p = (B.a i).D p)
    (hk : ∀ i p q, (A.a i).k p q = (B.a i).k p q)
    (h1 : ∀ i p q, (A.a i).k1 p q = (B.a i).k1 p q) : A = B := by
  apply KOp.ext
  funext i
  exact RK.ext (funext (hD i)) (funext fun p => funext (hk i p)) (funext fun p => funext (h1 i p))

theorem meas_left (A : KOp w) (i : J) (q : E4) : StronglyMeasurable fun p => (A.a i).k p q :=
  (A.mK i).comp_measurable measurable_prodMk_right

theorem meas_right (A : KOp w) (i : J) (p : E4) : StronglyMeasurable fun q => (A.a i).k p q :=
  (A.mK i).comp_measurable measurable_prodMk_left

theorem integrable_kk (A B : KOp w) (i : J) (p q : E4) :
    Integrable fun r => (A.a i).k p r * (B.a i).k r q := by
  obtain ⟨s, -, hA⟩ := A.fin
  obtain ⟨t, -, hB⟩ := B.fin
  obtain ⟨C, hC, h⟩ := hA.dom hB 0
  refine Integrable.mono' ((integrable_br_sub q).const_mul (C * w.lam i q ^ (s + t)))
    ((A.meas_right i p).mul (B.meas_left i q)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => ?_)
  simpa using h i p q r

theorem integrable_kkk (A B C : KOp w) (i : J) (p q : E4) :
    Integrable (fun z : E4 × E4 => (A.a i).k p z.1 * ((B.a i).k z.1 z.2 * (C.a i).k z.2 q))
      (volume.prod volume) := by
  obtain ⟨s, -, hA⟩ := A.fin
  obtain ⟨t, -, hB⟩ := B.fin
  obtain ⟨u, -, hC⟩ := C.fin
  obtain ⟨c, hc, h⟩ := hB.dom hC (s.natAbs + 5)
  obtain ⟨d, hd, h'⟩ := hA 0
  have hi : Integrable (fun z : E4 × E4 => br (z.1 - q) * br (z.2 - q)) (volume.prod volume) :=
    (integrable_br_sub q).mul_prod (integrable_br_sub q)
  refine Integrable.mono' (hi.const_mul (d * w.lam i q ^ s * (c * w.lam i q ^ (t + u)))) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact (((A.meas_right i p).comp_measurable measurable_fst).mul
      ((B.mK i).mul ((C.meas_left i q).comp_measurable measurable_snd))).aestronglyMeasurable
  · obtain ⟨r, x⟩ := z
    simp only
    have h1 := h i r q x
    have h2 : ‖(A.a i).k p r‖ ≤ d * (w.lam i q ^ s * (1 + ‖r - q‖) ^ s.natAbs) := by
      have h3 := h' i p r
      rw [pow_zero, one_mul] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left (w.zpow_le s i r q) hd)
    have hpos : 0 < (1 + ‖r - q‖) ^ 5 := by positivity
    rw [norm_mul]
    calc ‖(A.a i).k p r‖ * ‖(B.a i).k r x * (C.a i).k x q‖
        ≤ d * (w.lam i q ^ s * (1 + ‖r - q‖) ^ s.natAbs) * ‖(B.a i).k r x * (C.a i).k x q‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = d * w.lam i q ^ s * br (r - q)
            * ((1 + ‖r - q‖) ^ (s.natAbs + 5) * ‖(B.a i).k r x * (C.a i).k x q‖) := by
          rw [br, pow_add]; field_simp
      _ ≤ d * w.lam i q ^ s * br (r - q) * (c * w.lam i q ^ (t + u) * br (x - q)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hd (w.zpow_pos s i q).le)
            (br_nonneg _))
      _ = _ := by ring

/-! ### Ring structure -/

instance : Zero (KOp w) := ⟨⟨fun _ => ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩,
  fun _ => stronglyMeasurable_const, fun _ => stronglyMeasurable_const,
  fun _ => stronglyMeasurable_const, 0, Wt.OD.zero 0, Wt.OK.zero 0⟩⟩

theorem OD_one : w.OD 0 fun _ _ => 1 := ⟨1, zero_le_one, fun i p => by simp⟩

instance : One (KOp w) := ⟨⟨fun _ => RK.one, fun _ => stronglyMeasurable_const,
  fun _ => stronglyMeasurable_const, fun _ => stronglyMeasurable_const, 0, OD_one, Wt.OK.zero 0⟩⟩

instance : Add (KOp w) := ⟨fun A B =>
  ⟨fun i => ⟨fun p => (A.a i).D p + (B.a i).D p, fun p q => (A.a i).k p q + (B.a i).k p q,
      fun p q => (A.a i).k1 p q + (B.a i).k1 p q⟩,
    fun i => (A.mD i).add (B.mD i), fun i => (A.mK i).add (B.mK i),
    fun i => (A.mK1 i).add (B.mK1 i), by
      obtain ⟨s, h1, h2⟩ := A.fin
      obtain ⟨t, h3, h4⟩ := B.fin
      exact ⟨max s t, (h1.mono (le_max_left _ _)).add (h3.mono (le_max_right _ _)),
        (h2.mono (le_max_left _ _)).add (h4.mono (le_max_right _ _))⟩⟩⟩

theorem OD_smul {s : ℤ} {D : J → E4 → ℂ} (c : ℂ) (h : w.OD s D) : w.OD s fun i p => c * D i p := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨‖c‖ * C, by positivity, fun i p => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h i p) (norm_nonneg c)

theorem OK_smul {s : ℤ} {k : J → E4 → E4 → ℂ} (c : ℂ) (h : w.OK s k) :
    w.OK s fun i p q => c * k i p q := by
  intro N
  obtain ⟨C, hC, h⟩ := h N
  refine ⟨‖c‖ * C, by positivity, fun i p q => ?_⟩
  rw [norm_mul, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i p q) (norm_nonneg c)

instance : SMul ℂ (KOp w) := ⟨fun c A =>
  ⟨fun i => ⟨fun p => c * (A.a i).D p, fun p q => c * (A.a i).k p q, fun p q => c * (A.a i).k1 p q⟩,
    fun i => (A.mD i).const_mul c, fun i => (A.mK i).const_mul c, fun i => (A.mK1 i).const_mul c, by
      obtain ⟨s, h1, h2⟩ := A.fin
      exact ⟨s, OD_smul c h1, OK_smul c h2⟩⟩⟩

instance : Neg (KOp w) := ⟨fun A =>
  ⟨fun i => ⟨fun p => -(A.a i).D p, fun p q => -(A.a i).k p q, fun p q => -(A.a i).k1 p q⟩,
    fun i => (A.mD i).neg, fun i => (A.mK i).neg, fun i => (A.mK1 i).neg, by
      obtain ⟨s, h1, h2⟩ := A.fin
      refine ⟨s, ?_, ?_⟩
      · simpa using OD_smul (-1) h1
      · simpa using OK_smul (-1) h2⟩⟩

theorem meas_mul (A B : KOp w) (i : J) :
    StronglyMeasurable fun z : E4 × E4 => ((A.a i).mul (B.a i)).k z.1 z.2 := by
  have h1 : StronglyMeasurable fun z : (E4 × E4) × E4 =>
      (A.a i).k z.1.1 z.2 * (B.a i).k z.2 z.1.2 :=
    ((A.mK i).comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((B.mK i).comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact ((((A.mD i).comp_measurable measurable_fst).mul (B.mK i)).add
    ((A.mK i).mul ((B.mD i).comp_measurable measurable_snd))).add h1.integral_prod_right'

theorem meas_mul1 (A B : KOp w) (i : J) :
    StronglyMeasurable fun z : E4 × E4 => ((A.a i).mul (B.a i)).k1 z.1 z.2 :=
  (((A.mD i).comp_measurable measurable_fst).mul (B.mK1 i)).add
    ((A.mK1 i).mul ((B.mD i).comp_measurable measurable_snd))

instance : Mul (KOp w) := ⟨fun A B =>
  ⟨fun i => (A.a i).mul (B.a i), fun i => (A.mD i).mul (B.mD i), A.meas_mul B, A.meas_mul1 B, by
      obtain ⟨s, h1, h2⟩ := A.fin
      obtain ⟨t, h3, h4⟩ := B.fin
      exact ⟨s + t, h1.mul h3, ((h4.Dmul h1).add (h2.mulD h3)).add (h2.kmul h4)⟩⟩⟩

section unfold
variable (A B : KOp w) (i : J) (p q : E4) (c : ℂ)
@[simp] theorem zero_D : ((0 : KOp w).a i).D p = 0 := rfl
@[simp] theorem zero_k : ((0 : KOp w).a i).k p q = 0 := rfl
@[simp] theorem zero_k1 : ((0 : KOp w).a i).k1 p q = 0 := rfl
@[simp] theorem one_D : ((1 : KOp w).a i).D p = 1 := rfl
@[simp] theorem one_k : ((1 : KOp w).a i).k p q = 0 := rfl
@[simp] theorem one_k1 : ((1 : KOp w).a i).k1 p q = 0 := rfl
@[simp] theorem add_D : ((A + B).a i).D p = (A.a i).D p + (B.a i).D p := rfl
@[simp] theorem add_k : ((A + B).a i).k p q = (A.a i).k p q + (B.a i).k p q := rfl
@[simp] theorem add_k1 : ((A + B).a i).k1 p q = (A.a i).k1 p q + (B.a i).k1 p q := rfl
@[simp] theorem neg_D : ((-A).a i).D p = -(A.a i).D p := rfl
@[simp] theorem neg_k : ((-A).a i).k p q = -(A.a i).k p q := rfl
@[simp] theorem neg_k1 : ((-A).a i).k1 p q = -(A.a i).k1 p q := rfl
@[simp] theorem smul_D : ((c • A).a i).D p = c * (A.a i).D p := rfl
@[simp] theorem smul_k : ((c • A).a i).k p q = c * (A.a i).k p q := rfl
@[simp] theorem smul_k1 : ((c • A).a i).k1 p q = c * (A.a i).k1 p q := rfl
@[simp] theorem mul_D : ((A * B).a i).D p = (A.a i).D p * (B.a i).D p := rfl
theorem mul_k : ((A * B).a i).k p q = (A.a i).D p * (B.a i).k p q + (A.a i).k p q * (B.a i).D q
    + ∫ r, (A.a i).k p r * (B.a i).k r q := rfl
theorem mul_k1 : ((A * B).a i).k1 p q = (A.a i).D p * (B.a i).k1 p q
    + (A.a i).k1 p q * (B.a i).D q := rfl
theorem mul_a : (A * B).a i = (A.a i).mul (B.a i) := rfl
theorem one_a : (1 : KOp w).a i = RK.one := rfl
end unfold

theorem int_add3 {f g h : E4 → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    ∫ x, (f x + g x + h x) = (∫ x, f x) + (∫ x, g x) + ∫ x, h x := by
  rw [integral_add (f := fun x => f x + g x) (hf.add hg) hh, integral_add hf hg]

theorem mul_assoc_k (A B C : KOp w) (i : J) (p q : E4) :
    ∫ s, (∫ r, (A.a i).k p r * (B.a i).k r s) * (C.a i).k s q
      = ∫ r, (A.a i).k p r * ∫ s, (B.a i).k r s * (C.a i).k s q := by
  have h := integral_integral_swap (f := fun r s => (A.a i).k p r * ((B.a i).k r s * (C.a i).k s q))
    (integrable_kkk A B C i p q)
  simp only [integral_const_mul] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only
  ring

instance : Ring (KOp w) where
  add_assoc A B C := ext' (fun i p => by simp [add_assoc]) (fun i p q => by simp [add_assoc])
    fun i p q => by simp [add_assoc]
  zero_add A := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp
  add_zero A := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp
  add_comm A B := ext' (fun i p => by simp [add_comm]) (fun i p q => by simp [add_comm])
    fun i p q => by simp [add_comm]
  neg_add_cancel A := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_mul A := ext' (fun i p => by simp) (fun i p q => by simp [mul_k]) fun i p q => by simp [mul_k1]
  mul_zero A := ext' (fun i p => by simp) (fun i p q => by simp [mul_k]) fun i p q => by simp [mul_k1]
  one_mul A := ext' (fun i p => by simp) (fun i p q => by simp [mul_k]) fun i p q => by simp [mul_k1]
  mul_one A := ext' (fun i p => by simp) (fun i p q => by simp [mul_k]) fun i p q => by simp [mul_k1]
  left_distrib A B C := ext' (fun i p => by simp [mul_add]) (h1 := fun i p q => by
    simp only [mul_k1, add_k1, add_D]; ring) fun i p q => by
    simp only [mul_k, add_k, add_D, mul_add]
    rw [integral_add (integrable_kk A B i p q) (integrable_kk A C i p q)]
    ring
  right_distrib A B C := ext' (fun i p => by simp [add_mul]) (h1 := fun i p q => by
    simp only [mul_k1, add_k1, add_D]; ring) fun i p q => by
    simp only [mul_k, add_k, add_D, add_mul]
    rw [integral_add (integrable_kk A C i p q) (integrable_kk B C i p q)]
    ring
  mul_assoc A B C := ext' (fun i p => by simp [mul_assoc]) (h1 := fun i p q => by
    simp only [mul_k1, mul_D]; ring) fun i p q => by
    have e1 : ∫ s, ((A * B).a i).k p s * (C.a i).k s q
        = (A.a i).D p * (∫ s, (B.a i).k p s * (C.a i).k s q)
          + (∫ s, (A.a i).k p s * ((B.a i).D s * (C.a i).k s q))
          + ∫ s, (∫ r, (A.a i).k p r * (B.a i).k r s) * (C.a i).k s q := by
      have i1 := (integrable_kk B C i p q).const_mul ((A.a i).D p)
      have i3 : Integrable fun s => (∫ r, (A.a i).k p r * (B.a i).k r s) * (C.a i).k s q := by
        have h := (integrable_kkk A B C i p q).integral_prod_right
        refine h.congr (Filter.Eventually.of_forall fun s => ?_)
        simp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        simp only
        ring
      have i4 := integrable_kk (A * B) C i p q
      have i2 : Integrable fun s => (A.a i).k p s * ((B.a i).D s * (C.a i).k s q) := by
        have h := (i4.sub i1).sub i3
        refine h.congr (Filter.Eventually.of_forall fun s => ?_)
        simp only [Pi.sub_apply, mul_k]
        ring
      rw [← integral_const_mul]
      refine Eq.trans ?_ (int_add3 i1 i2 i3)
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [mul_k]
      ring
    have e2 : ∫ r, (A.a i).k p r * ((B * C).a i).k r q
        = (∫ s, (A.a i).k p s * ((B.a i).D s * (C.a i).k s q))
          + (∫ r, (A.a i).k p r * (B.a i).k r q) * (C.a i).D q
          + ∫ r, (A.a i).k p r * ∫ s, (B.a i).k r s * (C.a i).k s q := by
      have i1 := (integrable_kk A B i p q).mul_const ((C.a i).D q)
      have i3 : Integrable fun r => (A.a i).k p r * ∫ s, (B.a i).k r s * (C.a i).k s q := by
        have h := (integrable_kkk A B C i p q).integral_prod_left
        refine h.congr (Filter.Eventually.of_forall fun r => ?_)
        simp only
        rw [← integral_const_mul]
      have i4 := integrable_kk A (B * C) i p q
      have i2 : Integrable fun s => (A.a i).k p s * ((B.a i).D s * (C.a i).k s q) := by
        have h := (i4.sub i1).sub i3
        refine h.congr (Filter.Eventually.of_forall fun s => ?_)
        simp only [Pi.sub_apply, mul_k]
        ring
      rw [← integral_mul_const]
      refine Eq.trans ?_ (int_add3 i2 i1 i3)
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [mul_k]
      ring
    rw [mul_k, e1, mul_k A (B * C), e2, mul_assoc_k, mul_k A B, mul_k B C]
    simp only [mul_D]
    ring

@[simp] theorem sub_D (A B : KOp w) (i : J) (p : E4) :
    ((A - B).a i).D p = (A.a i).D p - (B.a i).D p := by rw [sub_eq_add_neg]; simp; ring
@[simp] theorem sub_k (A B : KOp w) (i : J) (p q : E4) :
    ((A - B).a i).k p q = (A.a i).k p q - (B.a i).k p q := by rw [sub_eq_add_neg]; simp; ring
@[simp] theorem sub_k1 (A B : KOp w) (i : J) (p q : E4) :
    ((A - B).a i).k1 p q = (A.a i).k1 p q - (B.a i).k1 p q := by rw [sub_eq_add_neg]; simp; ring

instance : Module ℂ (KOp w) where
  one_smul A := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp
  mul_smul c d A := ext' (fun i p => by simp [mul_assoc]) (fun i p q => by simp [mul_assoc])
    fun i p q => by simp [mul_assoc]
  smul_zero c := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp
  smul_add c A B := ext' (fun i p => by simp [mul_add]) (fun i p q => by simp [mul_add])
    fun i p q => by simp [mul_add]
  add_smul c d A := ext' (fun i p => by simp [add_mul]) (fun i p q => by simp [add_mul])
    fun i p q => by simp [add_mul]
  zero_smul A := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp

instance : Algebra ℂ (KOp w) := Algebra.ofModule
  (fun c A B => ext' (fun i p => by simp [mul_assoc]) (h1 := fun i p q => by
    simp only [mul_k1, smul_k1, smul_D]; ring) fun i p q => by
    simp only [mul_k, smul_k, smul_D, mul_assoc, integral_const_mul]; ring)
  (fun c A B => ext' (fun i p => by simp [mul_left_comm]) (h1 := fun i p q => by
    simp only [mul_k1, smul_k1, smul_D]; ring) fun i p q => by
    have h : ∀ r, (A.a i).k p r * (c * (B.a i).k r q) = c * ((A.a i).k p r * (B.a i).k r q) :=
      fun r => by ring
    simp only [mul_k, smul_k, smul_D, h, integral_const_mul]; ring)

end KOp

end

end BeatLieb.D4
