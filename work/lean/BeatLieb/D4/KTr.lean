module

public import BeatLieb.D4.Ring
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Orders, the renormalised trace, adjoints and translations

* `W s A`: order `s`. The multiplication part has order `s`, the kernel `k` order `s - 2` and the
  kernel `k - k1` without its first order part order `s - 4`.
* `tr A i = ∫ (k - k1) i p p dp`, defined for order `≤ -1`; `tr_comm` is Fubini's theorem.
* `tr (X X*) ≥ 0` if the multiplication part of `X` vanishes.
* `sh h A`: translation by `h` in momentum space, a ring automorphism that preserves `tr`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {J : Type} {w : Wt J}

theorem zpow_anti_base {a b : ℝ} (ha : 0 < a) (h : a ≤ b) {n : ℤ} (hn : n ≤ 0) : b ^ n ≤ a ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = -m := ⟨-n, by ring⟩
  rw [zpow_neg, zpow_neg]
  exact inv_anti₀ (zpow_pos ha _) (zpow_le_zpow_left₀ (by omega) ha.le h)

namespace KOp

/-- the kernel without its first order part -/
def k2 (A : KOp w) (i : J) (p q : E4) : ℂ := (A.a i).k p q - (A.a i).k1 p q

theorem k2_mul (A B : KOp w) (i : J) (p q : E4) : (A * B).k2 i p q
    = (A.a i).D p * B.k2 i p q + A.k2 i p q * (B.a i).D q + ∫ r, (A.a i).k p r * (B.a i).k r q := by
  simp only [k2, mul_k, mul_k1]; ring

theorem k2_add (A B : KOp w) (i : J) (p q : E4) : (A + B).k2 i p q = A.k2 i p q + B.k2 i p q := by
  simp only [k2, add_k, add_k1]; ring

theorem k2_smul (c : ℂ) (A : KOp w) (i : J) (p q : E4) : (c • A).k2 i p q = c * A.k2 i p q := by
  simp only [k2, smul_k, smul_k1]; ring

theorem mK2 (A : KOp w) (i : J) : StronglyMeasurable fun z : E4 × E4 => A.k2 i z.1 z.2 :=
  (A.mK i).sub (A.mK1 i)

/-- order `s` -/
def W (s : ℤ) (A : KOp w) : Prop :=
  w.OD s (fun i => (A.a i).D) ∧ w.OK (s - 2) (fun i => (A.a i).k) ∧ w.OK (s - 4) A.k2

theorem W.mono {s t : ℤ} {A : KOp w} (h : W s A) (hst : s ≤ t) : W t A :=
  ⟨h.1.mono hst, h.2.1.mono (by omega), h.2.2.mono (by omega)⟩

theorem OK_zero' {s : ℤ} {k : J → E4 → E4 → ℂ} (h : ∀ i p q, k i p q = 0) : w.OK s k := by
  have : k = fun _ _ _ => 0 := by funext i p q; exact h i p q
  rw [this]; exact Wt.OK.zero _

theorem W.zero (s : ℤ) : W s (0 : KOp w) :=
  ⟨Wt.OD.zero _, Wt.OK.zero _, OK_zero' fun i p q => by simp [k2]⟩

theorem W.one : W 0 (1 : KOp w) := ⟨OD_one, Wt.OK.zero _, OK_zero' fun i p q => by simp [k2]⟩

theorem W.add {s : ℤ} {A B : KOp w} (h : W s A) (h' : W s B) : W s (A + B) :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, by simpa only [← k2_add] using h.2.2.add h'.2.2⟩

theorem W.smul {s : ℤ} {A : KOp w} (c : ℂ) (h : W s A) : W s (c • A) :=
  ⟨OD_smul c h.1, OK_smul c h.2.1, by simpa only [← k2_smul] using OK_smul c h.2.2⟩

theorem W.neg {s : ℤ} {A : KOp w} (h : W s A) : W s (-A) := by
  have := h.smul (-1); rwa [neg_one_smul] at this

theorem W.sub {s : ℤ} {A B : KOp w} (h : W s A) (h' : W s B) : W s (A - B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem W.mul {s t : ℤ} {A B : KOp w} (h : W s A) (h' : W t B) : W (s + t) (A * B) := by
  refine ⟨h.1.mul h'.1, ?_, ?_⟩
  · have h1 := (h'.2.1.Dmul h.1).mono (t := s + t - 2) (by omega)
    have h2 := (h.2.1.mulD h'.1).mono (t := s + t - 2) (by omega)
    have h3 := (h.2.1.kmul h'.2.1).mono (t := s + t - 2) (by omega)
    exact (h1.add h2).add h3
  · have h1 := (h'.2.2.Dmul h.1).mono (t := s + t - 4) (by omega)
    have h2 := (h.2.2.mulD h'.1).mono (t := s + t - 4) (by omega)
    have h3 := (h.2.1.kmul h'.2.1).mono (t := s + t - 4) (by omega)
    have e : (A * B).k2 = fun i p q => (A.a i).D p * B.k2 i p q + A.k2 i p q * (B.a i).D q
        + ∫ r, (A.a i).k p r * (B.a i).k r q := by funext i p q; exact k2_mul A B i p q
    rw [e]; exact (h1.add h2).add h3

theorem W.sum {s : ℤ} {ι : Type*} (S : Finset ι) (A : ι → KOp w) (h : ∀ a ∈ S, W s (A a)) :
    W s (∑ a ∈ S, A a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using W.zero s
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-! ### The trace -/

/-- the renormalised trace of a family -/
def tr (A : KOp w) (i : J) : ℂ := (A.a i).tr

theorem lam_neg_five_le (i : J) (p : E4) : w.lam i p ^ (-5 : ℤ) ≤ br p := by
  rw [br, zpow_neg]
  refine inv_anti₀ (by positivity) ?_
  have h1 := w.one_le i
  have h2 : (w.lam i p ^ (5 : ℤ)) = w.lam i p ^ 5 := by norm_cast
  rw [h2]
  exact pow_le_pow_left₀ (by positivity) (by unfold Wt.lam; linarith) 5

theorem meas_diag (A : KOp w) (i : J) : StronglyMeasurable fun p => A.k2 i p p :=
  (A.mK2 i).comp_measurable (measurable_id.prodMk measurable_id)

theorem integrable_diag {A : KOp w} (h : w.OK (-5) A.k2) (i : J) :
    Integrable fun p => A.k2 i p p := by
  obtain ⟨C, hC, h⟩ := h 0
  refine Integrable.mono' (integrable_br.const_mul C) (A.meas_diag i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  have h1 := h i p p
  rw [pow_zero, one_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (lam_neg_five_le i p) hC)

/-- the kernel without its first order part is of trace class: order `-5` -/
def Tc (A : KOp w) : Prop := w.OK (-5) A.k2

theorem W.tc {s : ℤ} {A : KOp w} (h : W s A) (hs : s ≤ -1) : Tc A := h.2.2.mono (by omega)

theorem Tc.add {A B : KOp w} (h : Tc A) (h' : Tc B) : Tc (A + B) := by
  have := Wt.OK.add h h'
  simp only [← k2_add] at this; exact this
theorem Tc.smul {A : KOp w} (c : ℂ) (h : Tc A) : Tc (c • A) := by
  have := OK_smul c h
  simp only [← k2_smul] at this; exact this
theorem Tc.neg {A : KOp w} (h : Tc A) : Tc (-A) := by
  have := h.smul (-1); rwa [neg_one_smul] at this
theorem Tc.zero : Tc (0 : KOp w) := OK_zero' fun i p q => by simp [k2]
theorem Tc.sub {A B : KOp w} (h : Tc A) (h' : Tc B) : Tc (A - B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem Tc.sum {ι : Type*} (S : Finset ι) (A : ι → KOp w) (h : ∀ a ∈ S, Tc (A a)) :
    Tc (∑ a ∈ S, A a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Tc.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem tr_add {A B : KOp w} (hA : Tc A) (hB : Tc B) (i : J) :
    tr (A + B) i = tr A i + tr B i := by
  change ∫ p, (A + B).k2 i p p = _
  simp only [k2_add]
  exact integral_add (integrable_diag hA i) (integrable_diag hB i)

theorem tr_smul (c : ℂ) (A : KOp w) (i : J) : tr (c • A) i = c * tr A i := by
  change ∫ p, (c • A).k2 i p p = _
  simp only [k2_smul]
  exact integral_const_mul c _

theorem tr_neg (A : KOp w) (i : J) : tr (-A) i = -tr A i := by
  rw [← neg_one_smul ℂ A, tr_smul]; ring

theorem tr_zero (i : J) : tr (0 : KOp w) i = 0 := by
  change ∫ _, ((0 : ℂ) - 0) = 0
  simp

theorem tr_sub {A B : KOp w} (hA : Tc A) (hB : Tc B) (i : J) :
    tr (A - B) i = tr A i - tr B i := by
  rw [sub_eq_add_neg, tr_add hA hB.neg, tr_neg, sub_eq_add_neg]

theorem tr_sum {ι : Type*} (S : Finset ι) (A : ι → KOp w) (h : ∀ a ∈ S, Tc (A a)) (i : J) :
    tr (∑ a ∈ S, A a) i = ∑ a ∈ S, tr (A a) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tr_zero i
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tr_add (h a (Finset.mem_insert_self _ _))
      (Tc.sum S A fun b hb => h b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => h b (Finset.mem_insert_of_mem hb)]

theorem integrable_swap {s t : ℤ} {A B : KOp w} (hA : w.OK s fun i => (A.a i).k)
    (hB : w.OK t fun i => (B.a i).k) (hst : s + t ≤ -5)
    (i : J) : Integrable (fun z : E4 × E4 => (A.a i).k z.1 z.2 * (B.a i).k z.2 z.1)
      (volume.prod volume) := by
  obtain ⟨C, hC, h⟩ := hA.dom hB 0
  have h1 : Integrable (fun z : E4 × E4 => br (z.2 - z.1) * br z.1) (volume.prod volume) := by
    have := (integrable_br_br 0).swap
    simpa [Function.comp_def] using this
  refine Integrable.mono' (h1.const_mul C) ((A.mK i).mul ((B.mK i).comp_measurable
    measurable_swap)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨p, r⟩ := z
  have h2 := h i p p r
  rw [pow_zero, one_mul] at h2
  refine h2.trans ?_
  have h3 : w.lam i p ^ (s + t) ≤ br p :=
    (w.zpow_mono (by omega) i p).trans (lam_neg_five_le i p)
  calc C * w.lam i p ^ (s + t) * br (r - p) ≤ C * br p * br (r - p) := by
        have := br_nonneg (r - p)
        gcongr
    _ = _ := by ring

/-- **Cyclicity**, with separate orders `a, b` of the multiplication parts, `a', b'` of the
kernels and `a'', b''` of the kernels without their first order part -/
theorem tr_comm' {a a' a'' b b' b'' : ℤ} {A B : KOp w} (hA : w.OD a fun i => (A.a i).D)
    (hA' : w.OK a' fun i => (A.a i).k) (hA2 : w.OK a'' A.k2) (hB : w.OD b fun i => (B.a i).D)
    (hB' : w.OK b' fun i => (B.a i).k) (hB2 : w.OK b'' B.k2) (h1 : a + b'' ≤ -5)
    (h2 : a'' + b ≤ -5) (h3 : a' + b' ≤ -5) (i : J) : tr (A * B) i = tr (B * A) i := by
  have hAB := integrable_swap hA' hB' h3 i
  have hBA := integrable_swap hB' hA' (by omega) i
  have d1 : Integrable fun p => (A.a i).D p * B.k2 i p p := by
    have h1 : w.OK (-5) fun i p q => (A.a i).D p * B.k2 i p q :=
      (hB2.Dmul hA).mono (by omega)
    obtain ⟨C, hC, h⟩ := h1 0
    refine Integrable.mono' (integrable_br.const_mul C)
      ((A.mD i).mul (B.meas_diag i)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have h1 := h i p p
    rw [pow_zero, one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (lam_neg_five_le i p) hC)
  have d2 : Integrable fun p => A.k2 i p p * (B.a i).D p := by
    have h1 : w.OK (-5) fun i p q => A.k2 i p q * (B.a i).D q :=
      (hA2.mulD hB).mono (by omega)
    obtain ⟨C, hC, h⟩ := h1 0
    refine Integrable.mono' (integrable_br.const_mul C)
      ((A.meas_diag i).mul (B.mD i)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have h1 := h i p p
    rw [pow_zero, one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (lam_neg_five_le i p) hC)
  have e1 : tr (A * B) i = (∫ p, (A.a i).D p * B.k2 i p p) + (∫ p, A.k2 i p p * (B.a i).D p)
      + ∫ p, ∫ r, (A.a i).k p r * (B.a i).k r p := by
    change ∫ p, (A * B).k2 i p p = _
    simp only [k2_mul]
    exact int_add3 d1 d2 hAB.integral_prod_left
  have e2 : tr (B * A) i = (∫ p, (B.a i).D p * A.k2 i p p) + (∫ p, B.k2 i p p * (A.a i).D p)
      + ∫ p, ∫ r, (B.a i).k p r * (A.a i).k r p := by
    change ∫ p, (B * A).k2 i p p = _
    simp only [k2_mul]
    refine int_add3 ?_ ?_ hBA.integral_prod_left
    · simpa only [mul_comm] using d2
    · simpa only [mul_comm] using d1
  have e3 : ∫ p, ∫ r, (A.a i).k p r * (B.a i).k r p = ∫ p, ∫ r, (B.a i).k p r * (A.a i).k r p := by
    rw [integral_integral_swap hAB]
    simp only [mul_comm]
  have e4 : ∫ p, (B.a i).D p * A.k2 i p p = ∫ p, A.k2 i p p * (B.a i).D p := by
    simp only [mul_comm]
  have e5 : ∫ p, B.k2 i p p * (A.a i).D p = ∫ p, (A.a i).D p * B.k2 i p p := by
    simp only [mul_comm]
  rw [e1, e2, e3, e4, e5]
  ring

theorem tr_comm {s t : ℤ} {A B : KOp w} (hA : W s A) (hB : W t B) (hst : s + t ≤ -1) (i : J) :
    tr (A * B) i = tr (B * A) i :=
  tr_comm' hA.1 hA.2.1 hA.2.2 hB.1 hB.2.1 hB.2.2 (by omega) (by omega) (by omega) i

/-! ### Pure kernels -/

/-- no multiplication part, and a kernel of order `s` -/
def Kn (s : ℤ) (A : KOp w) : Prop := (∀ i p, (A.a i).D p = 0) ∧ w.OK s fun i => (A.a i).k

/-- no multiplication part, no first order part, and a kernel of order `s` -/
def Pn (s : ℤ) (A : KOp w) : Prop := Kn s A ∧ ∀ i p q, (A.a i).k1 p q = 0

theorem Kn.od {s : ℤ} {A : KOp w} (h : Kn s A) (t : ℤ) : w.OD t fun i => (A.a i).D :=
  ⟨0, le_rfl, fun i p => by simp [h.1 i p]⟩

theorem Kn.mono {s t : ℤ} {A : KOp w} (h : Kn s A) (hst : s ≤ t) : Kn t A := ⟨h.1, h.2.mono hst⟩

theorem Pn.mono {s t : ℤ} {A : KOp w} (h : Pn s A) (hst : s ≤ t) : Pn t A := ⟨h.1.mono hst, h.2⟩

theorem Pn.k2_eq {s : ℤ} {A : KOp w} (h : Pn s A) : A.k2 = fun i => (A.a i).k := by
  funext i p q; simp [k2, h.2 i p q]

theorem Pn.ok2 {s : ℤ} {A : KOp w} (h : Pn s A) : w.OK s A.k2 := by rw [h.k2_eq]; exact h.1.2

theorem Pn.tc {s : ℤ} {A : KOp w} (h : Pn s A) (hs : s ≤ -5) : Tc A := h.ok2.mono hs

theorem Pn.toW {s : ℤ} {A : KOp w} (h : Pn s A) : W (s + 4) A :=
  ⟨h.1.od _, h.1.2.mono (by omega), h.ok2.mono (by omega)⟩

theorem W.toKn {s : ℤ} {A : KOp w} (h : W s A) (h0 : ∀ i p, (A.a i).D p = 0) : Kn (s - 2) A :=
  ⟨h0, h.2.1⟩

theorem Kn.add {s : ℤ} {A B : KOp w} (h : Kn s A) (h' : Kn s B) : Kn s (A + B) :=
  ⟨fun i p => by simp [h.1 i p, h'.1 i p], h.2.add h'.2⟩

theorem Kn.smul {s : ℤ} {A : KOp w} (c : ℂ) (h : Kn s A) : Kn s (c • A) :=
  ⟨fun i p => by simp [h.1 i p], OK_smul c h.2⟩

theorem Kn.zero (s : ℤ) : Kn s (0 : KOp w) := ⟨fun _ _ => rfl, Wt.OK.zero _⟩

theorem Pn.add {s : ℤ} {A B : KOp w} (h : Pn s A) (h' : Pn s B) : Pn s (A + B) :=
  ⟨h.1.add h'.1, fun i p q => by simp [h.2 i p q, h'.2 i p q]⟩

theorem Pn.smul {s : ℤ} {A : KOp w} (c : ℂ) (h : Pn s A) : Pn s (c • A) :=
  ⟨h.1.smul c, fun i p q => by simp [h.2 i p q]⟩

theorem Pn.zero (s : ℤ) : Pn s (0 : KOp w) := ⟨Kn.zero s, fun _ _ _ => rfl⟩

theorem Kn.mul_W {s t : ℤ} {A B : KOp w} (h : Kn s A) (h' : W t B) : Kn (s + t) (A * B) := by
  refine ⟨fun i p => by simp [h.1 i p], ?_⟩
  have h1 := (h'.2.1.Dmul (h.od (s + 2))).mono (t := s + t) (by omega)
  have h2 := (h.2.mulD h'.1).mono (t := s + t) (by omega)
  have h3 := (h.2.kmul h'.2.1).mono (t := s + t) (by omega)
  exact (h1.add h2).add h3

theorem W.mul_Kn {s t : ℤ} {A B : KOp w} (h : W s A) (h' : Kn t B) : Kn (s + t) (A * B) := by
  refine ⟨fun i p => by simp [h'.1 i p], ?_⟩
  have h1 := (h'.2.Dmul h.1).mono (t := s + t) (by omega)
  have h2 := (h.2.1.mulD (h'.od (t + 2))).mono (t := s + t) (by omega)
  have h3 := (h.2.1.kmul h'.2).mono (t := s + t) (by omega)
  exact (h1.add h2).add h3

/-- the product of two pure kernels has no first order part -/
theorem Kn.mul {s t : ℤ} {A B : KOp w} (h : Kn s A) (h' : Kn t B) : Pn (s + t) (A * B) := by
  refine ⟨⟨fun i p => by simp [h.1 i p], ?_⟩, fun i p q => by simp [mul_k1, h.1 i, h'.1 i]⟩
  have h1 := (h'.2.Dmul (h.od s)).mono (t := s + t) (by omega)
  have h2 := (h.2.mulD (h'.od t)).mono (t := s + t) (by omega)
  have h3 := (h.2.kmul h'.2).mono (t := s + t) (by omega)
  exact (h1.add h2).add h3

theorem Pn.mul_W {s t : ℤ} {A B : KOp w} (h : Pn s A) (h' : W t B) : Pn (s + t) (A * B) :=
  ⟨h.1.mul_W h', fun i p q => by simp [mul_k1, h.1.1 i, h.2 i]⟩

theorem W.mul_Pn {s t : ℤ} {A B : KOp w} (h : W s A) (h' : Pn t B) : Pn (s + t) (A * B) :=
  ⟨h.mul_Kn h'.1, fun i p q => by simp [mul_k1, h'.1.1 i, h'.2 i]⟩

/-- cyclicity for two pure kernels -/
theorem Kn.tr_comm {s t : ℤ} {A B : KOp w} (hA : Kn s A) (hB : Kn t B) (hst : s + t ≤ -5) (i : J) :
    tr (A * B) i = tr (B * A) i := by
  have h1 := integrable_swap hA.2 hB.2 hst i
  have e : ∀ X Y : KOp w, (∀ p, (X.a i).D p = 0) → (∀ p, (Y.a i).D p = 0) →
      tr (X * Y) i = ∫ p, ∫ r, (X.a i).k p r * (Y.a i).k r p := fun X Y hX hY => by
    change ∫ p, (X * Y).k2 i p p = _
    simp only [k2_mul, hX, hY, zero_mul, mul_zero, zero_add]
  rw [e A B (hA.1 i) (hB.1 i), e B A (hB.1 i) (hA.1 i), integral_integral_swap h1]
  simp only [mul_comm]

/-- cyclicity if one factor is a pure kernel without first order part -/
theorem Pn.tr_comm {s t : ℤ} {A B : KOp w} (hA : Pn s A) (hB : W t B) (hst : s + t ≤ -5) (i : J) :
    tr (A * B) i = tr (B * A) i :=
  tr_comm' (hA.1.od s) hA.1.2 hA.ok2 hB.1 hB.2.1 hB.2.2 (by omega) (by omega) (by omega) i

theorem integral_lam_neg_five (i : J) :
    ∫ p, w.lam i p ^ (-5 : ℤ) = (w.l i)⁻¹ * I5 := by
  have h0 := w.l_pos i
  have h1 : ∀ p : E4, w.lam i p ^ (-5 : ℤ) = (w.l i ^ 5)⁻¹ * br ((w.l i)⁻¹ • p) := fun p => by
    rw [br, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, ← mul_inv, ← mul_pow, zpow_neg]
    congr 1
    have : w.lam i p = w.l i * (1 + (w.l i)⁻¹ * ‖p‖) := by unfold Wt.lam; field_simp
    rw [this]
    norm_cast
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_inv_smul]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_pos (by positivity), show ∫ x : E4, br x = I5 from rfl]
  field_simp

/-- the trace of a kernel of order `s ≤ -5` is `O(ℓ^(s+4))` -/
theorem tr_bound {s : ℤ} {A : KOp w} (h : w.OK s A.k2) (hs : s ≤ -5) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖tr A i‖ ≤ C * w.l i ^ (s + 4) := by
  obtain ⟨C, hC, h⟩ := h 0
  refine ⟨C * I5, mul_nonneg hC I5_nonneg, fun i => ?_⟩
  have h0 := w.l_pos i
  have hint : Integrable fun p => w.lam i p ^ (-5 : ℤ) := by
    refine Integrable.mono' integrable_br ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.zpow₀ (by unfold Wt.lam; fun_prop) _ fun p => Or.inl (w.lam_pos i p).ne'
    · rw [Real.norm_eq_abs, abs_of_pos (w.zpow_pos _ i p)]; exact lam_neg_five_le i p
  have h1 : ∀ p, ‖A.k2 i p p‖ ≤ C * w.l i ^ (s + 5) * w.lam i p ^ (-5 : ℤ) := fun p => by
    have h2 := h i p p
    rw [pow_zero, one_mul] at h2
    refine h2.trans ?_
    have h3 : w.lam i p ^ s = w.lam i p ^ (s + 5) * w.lam i p ^ (-5 : ℤ) := by
      rw [← zpow_add₀ (w.lam_pos i p).ne']; congr 1; ring
    have h4 : w.lam i p ^ (s + 5) ≤ w.l i ^ (s + 5) := zpow_anti_base h0 (w.l_le_lam i p) (by omega)
    rw [h3, ← mul_assoc]
    have := (w.zpow_pos (-5) i p).le
    gcongr
  have h2 := norm_integral_le_of_norm_le (hint.const_mul (C * w.l i ^ (s + 5)))
    (Filter.Eventually.of_forall h1)
  rw [integral_const_mul, integral_lam_neg_five] at h2
  refine h2.trans (le_of_eq ?_)
  have h3 : w.l i ^ (s + 5) = w.l i ^ (s + 4) * w.l i := by
    rw [← zpow_add_one₀ h0.ne']; congr 1; ring
  rw [h3]; field_simp

/-- the trace of an operator of order `s ≤ -1` is `O(ℓ^s)` -/
theorem W.tr_le {s : ℤ} {A : KOp w} (h : W s A) (hs : s ≤ -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖tr A i‖ ≤ C * w.l i ^ s := by
  have := tr_bound h.2.2 (by omega)
  rwa [show s - 4 + 4 = s by ring] at this

theorem tr_bdd {A : KOp w} (h : Tc A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖tr A i‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := tr_bound h le_rfl
  refine ⟨C, hC, fun i => (h1 i).trans ?_⟩
  refine mul_le_of_le_one_right hC ?_
  exact zpow_le_one_of_nonpos₀ (w.one_le i) (by norm_num)

/-! ### Adjoints -/

theorem OK_star {s : ℤ} {k : J → E4 → E4 → ℂ} (h : w.OK s k) :
    w.OK s fun i p q => conj (k i q p) := by
  intro N
  obtain ⟨C, hC, h⟩ := h (N + s.natAbs)
  refine ⟨C, hC, fun i p q => ?_⟩
  have h1 := h i q p
  have h2 := w.zpow_le s i p q
  have hpos : 0 < (1 + ‖p - q‖) ^ s.natAbs := by positivity
  rw [RCLike.norm_conj]
  refine le_of_mul_le_mul_right ?_ hpos
  calc (1 + ‖p - q‖) ^ N * ‖k i q p‖ * (1 + ‖p - q‖) ^ s.natAbs
      = (1 + ‖q - p‖) ^ (N + s.natAbs) * ‖k i q p‖ := by rw [norm_sub_rev q p, pow_add]; ring
    _ ≤ C * w.lam i p ^ s := h1
    _ ≤ C * (w.lam i q ^ s * (1 + ‖p - q‖) ^ s.natAbs) := mul_le_mul_of_nonneg_left h2 hC
    _ = _ := by ring

theorem OD_star {s : ℤ} {D : J → E4 → ℂ} (h : w.OD s D) : w.OD s fun i p => conj (D i p) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun i p => by rw [RCLike.norm_conj]; exact h i p⟩

instance : Star (KOp w) := ⟨fun A =>
  ⟨fun i => ⟨fun p => conj ((A.a i).D p), fun p q => conj ((A.a i).k q p),
      fun p q => conj ((A.a i).k1 q p)⟩,
    fun i => Complex.continuous_conj.comp_stronglyMeasurable (A.mD i),
    fun i => Complex.continuous_conj.comp_stronglyMeasurable
      ((A.mK i).comp_measurable measurable_swap),
    fun i => Complex.continuous_conj.comp_stronglyMeasurable
      ((A.mK1 i).comp_measurable measurable_swap), by
      obtain ⟨s, h1, h2⟩ := A.fin
      exact ⟨s, OD_star h1, OK_star h2⟩⟩⟩

@[simp] theorem star_D (A : KOp w) (i : J) (p : E4) :
    ((star A).a i).D p = conj ((A.a i).D p) := rfl
@[simp] theorem star_k (A : KOp w) (i : J) (p q : E4) :
    ((star A).a i).k p q = conj ((A.a i).k q p) := rfl
@[simp] theorem star_k1 (A : KOp w) (i : J) (p q : E4) :
    ((star A).a i).k1 p q = conj ((A.a i).k1 q p) := rfl

theorem k2_star (A : KOp w) (i : J) (p q : E4) : (star A).k2 i p q = conj (A.k2 i q p) := by
  simp [k2]

instance : StarRing (KOp w) where
  star_involutive A := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp
  star_mul A B := ext' (fun i p => by simp [mul_comm]) (h1 := fun i p q => by
    simp only [star_k1, mul_k1, star_D, map_add, map_mul]; ring) fun i p q => by
    simp only [star_k, mul_k, star_D, map_add, map_mul, ← integral_conj]
    have : ∀ r, conj ((A.a i).k q r) * conj ((B.a i).k r p)
        = conj ((B.a i).k r p) * conj ((A.a i).k q r) := fun r => mul_comm _ _
    simp only [this]
    ring
  star_add A B := ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp

theorem star_smul' (c : ℂ) (A : KOp w) : star (c • A) = conj c • star A :=
  ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp

theorem W.star {s : ℤ} {A : KOp w} (h : W s A) : W s (star A) :=
  ⟨OD_star h.1, OK_star h.2.1, by simpa only [← k2_star] using OK_star h.2.2⟩

theorem Kn.star {s : ℤ} {A : KOp w} (h : Kn s A) : Kn s (star A) :=
  ⟨fun i p => by simp [h.1 i p], OK_star h.2⟩

theorem Pn.star {s : ℤ} {A : KOp w} (h : Pn s A) : Pn s (star A) :=
  ⟨h.1.star, fun i p q => by simp [h.2 i q p]⟩

theorem tr_star (A : KOp w) (i : J) : tr (star A) i = conj (tr A i) := by
  change ∫ p, (star A).k2 i p p = _
  simp only [k2_star]
  exact integral_conj

/-- `tr XX* = ∬|k|²` if the multiplication part of `X` vanishes. -/
theorem tr_mul_star {X : KOp w} {i : J} (h : ∀ p, (X.a i).D p = 0) :
    tr (X * star X) i = ((∫ p, ∫ r, ‖(X.a i).k p r‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [mul_k, mul_k1, star_D, h, map_zero, zero_mul, mul_zero, add_zero, zero_add, star_k,
    sub_zero]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only [Complex.mul_conj']
  push_cast; rfl

theorem tr_mul_star_nonneg {X : KOp w} {i : J} (h : ∀ p, (X.a i).D p = 0) :
    0 ≤ (tr (X * star X) i).re := by
  rw [tr_mul_star h, Complex.ofReal_re]
  exact integral_nonneg fun p => integral_nonneg fun r => by positivity

/-! ### Multipliers and central elements -/

/-- multiplication by `m i p` -/
def dg (m : J → E4 → ℂ) (h1 : ∀ i, StronglyMeasurable (m i)) (h2 : ∃ s, w.OD s m) : KOp w :=
  ⟨fun i => ⟨m i, fun _ _ => 0, fun _ _ => 0⟩, h1, fun _ => stronglyMeasurable_const,
    fun _ => stronglyMeasurable_const, by
    obtain ⟨s, h⟩ := h2; exact ⟨s, h, Wt.OK.zero s⟩⟩

section dg
variable {m : J → E4 → ℂ} {h1 : ∀ i, StronglyMeasurable (m i)} {h2 : ∃ s, w.OD s m}
@[simp] theorem dg_D (i : J) (p : E4) : ((dg m h1 h2 : KOp w).a i).D p = m i p := rfl
@[simp] theorem dg_k (i : J) (p q : E4) : ((dg m h1 h2 : KOp w).a i).k p q = 0 := rfl
@[simp] theorem dg_k1 (i : J) (p q : E4) : ((dg m h1 h2 : KOp w).a i).k1 p q = 0 := rfl
theorem W.dg {s : ℤ} (h : w.OD s m) : W s (dg m h1 h2 : KOp w) :=
  ⟨h, Wt.OK.zero _, OK_zero' fun i p q => by simp [k2]⟩
end dg

/-- `A` is a pure multiplication operator -/
def IsD (A : KOp w) : Prop := ∀ i p q, (A.a i).k p q = 0 ∧ (A.a i).k1 p q = 0

theorem IsD.comm {A B : KOp w} (hA : IsD A) (hB : IsD B) : A * B = B * A :=
  ext' (fun i p => by simp [mul_comm]) (fun i p q => by simp [mul_k, hA i, hB i])
    fun i p q => by simp [mul_k1, hA i, hB i]

theorem IsD.mul {A B : KOp w} (hA : IsD A) (hB : IsD B) : IsD (A * B) := fun i p q => by
  simp [mul_k, mul_k1, hA i, hB i]

theorem IsD.one : IsD (1 : KOp w) := fun _ _ _ => ⟨rfl, rfl⟩

theorem IsD.add {A B : KOp w} (hA : IsD A) (hB : IsD B) : IsD (A + B) := fun i p q => by
  simp [hA i, hB i]

theorem IsD.smul {A : KOp w} (c : ℂ) (hA : IsD A) : IsD (c • A) := fun i p q => by
  simp [hA i]

/-- `c i`, a scalar depending on the parameter -/
def cc (c : J → ℂ) (h : ∃ s, w.OD s fun i _ => c i) : KOp w :=
  dg (fun i _ => c i) (fun _ => stronglyMeasurable_const) h

theorem cc_comm {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp w) :
    cc c h * A = A * cc c h :=
  ext' (fun i p => by simp [cc, mul_comm]) (fun i p q => by simp [cc, mul_k, mul_comm])
    fun i p q => by simp [cc, mul_k1, mul_comm]

theorem cc_mul_D {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp w) (i : J) (p : E4) :
    ((cc c h * A).a i).D p = c i * (A.a i).D p := by simp [cc]

theorem cc_mul_k {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp w) (i : J) (p q : E4) :
    ((cc c h * A).a i).k p q = c i * (A.a i).k p q := by simp [cc, mul_k]

theorem cc_mul_k1 {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp w) (i : J) (p q : E4) :
    ((cc c h * A).a i).k1 p q = c i * (A.a i).k1 p q := by simp [cc, mul_k1]

theorem cc_mul_k2 {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp w) (i : J) (p q : E4) :
    (cc c h * A).k2 i p q = c i * A.k2 i p q := by
  simp only [k2, cc_mul_k, cc_mul_k1]; ring

theorem tr_cc {c : J → ℂ} {h : ∃ s, w.OD s fun i _ => c i} (A : KOp w) (i : J) :
    tr (cc c h * A) i = c i * tr A i := by
  change ∫ p, (cc c h * A).k2 i p p = _
  simp only [cc_mul_k2]
  exact integral_const_mul _ _

theorem OD_bdd {c : J → ℂ} {C : ℝ} (h : ∀ i, ‖c i‖ ≤ C) : w.OD 0 fun i _ => c i :=
  ⟨|C|, abs_nonneg C, fun i p => by simpa using (h i).trans (le_abs_self C)⟩

theorem W.cc {c : J → ℂ} {s : ℤ} {h : ∃ s, w.OD s fun i _ => c i} (h' : w.OD s fun i _ => c i) :
    W s (cc c h : KOp w) := W.dg h'

/-! ### Translations -/

theorem lam_shift {h : J → E4} (hh : ∀ i, ‖h i‖ ≤ 1) (s : ℤ) (i : J) (p : E4) :
    w.lam i (p + h i) ^ s ≤ w.lam i p ^ s * 2 ^ s.natAbs := by
  refine (w.zpow_le s i (p + h i) p).trans ?_
  have h1 : 1 + ‖p + h i - p‖ ≤ 2 := by rw [add_sub_cancel_left]; linarith [hh i]
  have := (w.zpow_pos s i p).le
  gcongr

/-- translation by `h` in momentum space -/
def sh (h : J → E4) (hh : ∀ i, ‖h i‖ ≤ 1) (A : KOp w) : KOp w :=
  ⟨fun i => ⟨fun p => (A.a i).D (p + h i), fun p q => (A.a i).k (p + h i) (q + h i),
      fun p q => (A.a i).k1 (p + h i) (q + h i)⟩,
    fun i => (A.mD i).comp_measurable (measurable_add_const _),
    fun i => (A.mK i).comp_measurable
      ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _)),
    fun i => (A.mK1 i).comp_measurable
      ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _)), by
      obtain ⟨s, h1, h2⟩ := A.fin
      refine ⟨s, ?_, ?_⟩
      · obtain ⟨C, hC, h1⟩ := h1
        refine ⟨C * 2 ^ s.natAbs, by positivity, fun i p => (h1 i _).trans ?_⟩
        rw [mul_assoc, mul_comm (2 ^ s.natAbs)]
        exact mul_le_mul_of_nonneg_left (lam_shift hh s i p) hC
      · intro N
        obtain ⟨C, hC, h2⟩ := h2 N
        refine ⟨C * 2 ^ s.natAbs, by positivity, fun i p q => ?_⟩
        have h3 := h2 i (p + h i) (q + h i)
        rw [add_sub_add_right_eq_sub] at h3
        refine h3.trans ?_
        rw [mul_assoc, mul_comm (2 ^ s.natAbs)]
        exact mul_le_mul_of_nonneg_left (lam_shift hh s i q) hC⟩

section sh
variable {h : J → E4} {hh : ∀ i, ‖h i‖ ≤ 1}

@[simp] theorem sh_D (A : KOp w) (i : J) (p : E4) :
    ((sh h hh A).a i).D p = (A.a i).D (p + h i) := rfl
@[simp] theorem sh_k (A : KOp w) (i : J) (p q : E4) :
    ((sh h hh A).a i).k p q = (A.a i).k (p + h i) (q + h i) := rfl
@[simp] theorem sh_k1 (A : KOp w) (i : J) (p q : E4) :
    ((sh h hh A).a i).k1 p q = (A.a i).k1 (p + h i) (q + h i) := rfl

theorem sh_mul (A B : KOp w) : sh h hh (A * B) = sh h hh A * sh h hh B :=
  ext' (fun i p => by simp) (h1 := fun i p q => by simp [mul_k1]) fun i p q => by
    simp only [sh_k, mul_k, sh_D]
    rw [← integral_add_right_eq_self (fun r => (A.a i).k (p + h i) r * (B.a i).k r (q + h i)) (h i)]

theorem sh_one : sh h hh (1 : KOp w) = 1 :=
  ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp

theorem sh_sub (A B : KOp w) : sh h hh (A - B) = sh h hh A - sh h hh B :=
  ext' (fun i p => by simp) (fun i p q => by simp) fun i p q => by simp

theorem tr_sh (A : KOp w) (i : J) : tr (sh h hh A) i = tr A i :=
  integral_add_right_eq_self (fun p => (A.a i).k p p - (A.a i).k1 p p) (h i)

end sh

end KOp

end

end BeatLieb.D4
