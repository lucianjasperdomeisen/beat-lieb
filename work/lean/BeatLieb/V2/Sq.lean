module

public import BeatLieb.V2.Lim
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Fin.VecNotation

/-!
# Positivity of squares

For `A` without multiplication part, the traces of `A A*`, `A G A*`, `A G A* G` and
`A (G - E G G + ∑ G ∂ₐ∂ₐ G) A*` are nonnegative. All follow from `G = ∑ Y_a Y_a*`.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {φ : E3 → ℂ} (h : RT φ)

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)

/-- the factors in `G = ∑ Y Y*` -/
def Yy : Fin 5 → KOp w1 :=
  ![(pt hα he).Gr h * dj w1 0, (pt hα he).Gr h * dj w1 1, (pt hα he).Gr h * dj w1 2,
    ((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr w1 h), ((√e : ℝ) : ℂ) • (pt hα he).Gr h]

theorem ca_mul (A : KOp w1) : (pt hα he).ca * A = (α : ℂ) • A :=
  KOp.ext' (fun i p => by rw [Par.ca, KOp.cc_mul_D, KOp.smul_D]) fun i p q => by
    rw [Par.ca, KOp.cc_mul_k, KOp.smul_k]

theorem ce_mul (A : KOp w1) : (pt hα he).ce * A = (e : ℂ) • A :=
  KOp.ext' (fun i p => by rw [Par.ce, KOp.cc_mul_D, KOp.smul_D]) fun i p q => by
    rw [Par.ce, KOp.cc_mul_k, KOp.smul_k]

theorem sq_coe {x : ℝ} (hx : 0 ≤ x) : ((√x : ℝ) : ℂ) * ((√x : ℝ) : ℂ) = x := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

theorem Mr_sq : Mr w1 h * Mr w1 h = Mr w1 (rtV h) := Mr_mul h (rtV h) fun _ => rfl

theorem GVG_eq : ((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr w1 h)
    * star (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr w1 h))
    = (α : ℂ) • ((pt hα he).Gr h * Mr w1 (rtV h) * (pt hα he).Gr h) := by
  rw [KOp.star_smul', star_mul, star_Mr, (pt hα he).star_Gr, Complex.conj_ofReal,
    smul_mul_smul_comm, sq_coe hα, ← Mr_sq h]
  simp only [mul_assoc]

theorem GG_eq {c : ℝ} (hc : 0 ≤ c) : ((√c : ℝ) : ℂ) • (pt hα he).Gr h
    * star (((√c : ℝ) : ℂ) • (pt hα he).Gr h)
    = (c : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h) := by
  rw [KOp.star_smul', (pt hα he).star_Gr, Complex.conj_ofReal, smul_mul_smul_comm, sq_coe hc]

theorem GdG_eq (j : Fin 3) : (pt hα he).Gr h * dj w1 j * star ((pt hα he).Gr h * dj w1 j)
    = -((pt hα he).Gr h * dj w1 j * dj w1 j * (pt hα he).Gr h) := by
  rw [star_mul, star_dj, (pt hα he).star_Gr]
  simp only [neg_mul, mul_neg, mul_assoc]

/-- `G = -∑ G∂ⱼ∂ⱼG + αGVG + eGG` -/
theorem Gr_split : (pt hα he).Gr h
    = -((pt hα he).Gr h * dj w1 0 * dj w1 0 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj w1 1 * dj w1 1 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj w1 2 * dj w1 2 * (pt hα he).Gr h)
      + (α : ℂ) • ((pt hα he).Gr h * Mr w1 (rtV h) * (pt hα he).Gr h)
      + (e : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h) := by
  have h1 : (pt hα he).Gr h = (pt hα he).Gr h * ((pt hα he).Hr h * (pt hα he).Gr h) := by
    rw [(pt hα he).Hr_mul_Gr, mul_one]
  have h2 : (pt hα he).Hr h * (pt hα he).Gr h
      = -((dj w1 0 * dj w1 0 + dj w1 1 * dj w1 1 + dj w1 2 * dj w1 2) * (pt hα he).Gr h)
        + (α : ℂ) • (Mr w1 (rtV h) * (pt hα he).Gr h) + (e : ℂ) • (pt hα he).Gr h := by
    rw [Par.Hr, Fin.sum_univ_three, add_mul, add_mul, mul_assoc (pt hα he).ca, ca_mul hα he, ce_mul hα he,
      neg_mul]
  rw [h2] at h1
  conv_lhs => rw [h1]
  simp only [mul_add, add_mul, mul_neg, mul_smul_comm, mul_assoc]

theorem Gr_sum : (pt hα he).Gr h = ∑ a, Yy h hα he a * star (Yy h hα he a) := by
  rw [Fin.sum_univ_five]
  simp only [Yy, Matrix.cons_val]
  rw [GdG_eq h hα he, GdG_eq h hα he, GdG_eq h hα he, GVG_eq h hα he, GG_eq h hα he he.le]
  conv_lhs => rw [Gr_split h hα he]
  abel

/-- multiplication by `B` or `B*` lowers the order of a kernel by one -/
structure Gd (B : KOp w1) : Prop where
  r : ∀ {t : ℤ} {A : KOp w1}, KOp.Kn t A → KOp.Kn (t - 1) (A * B)
  rs : ∀ {t : ℤ} {A : KOp w1}, KOp.Kn t A → KOp.Kn (t - 1) (A * star B)
  ls : ∀ {t : ℤ} {A : KOp w1}, KOp.Kn t A → KOp.Kn (t - 1) (star B * A)
  c : ∀ {t : ℤ} {A : KOp w1}, KOp.Kn t A → t ≤ -2 →
    KOp.tr (A * B * star B) () = KOp.tr (star B * (A * B)) ()

theorem Gd.ofW {B : KOp w1} (hB : KOp.W (-1) B) : Gd B :=
  ⟨fun hA => hA.mul_W hB, fun hA => hA.mul_W hB.star, fun hA => (hB.star.mul_Kn hA).mono (by omega),
    fun hA ht => (hA.mul_W hB).tr_comm hB.star (by omega) ()⟩

theorem Gd.ofKn {B : KOp w1} (hB : KOp.Kn (-2) B) : Gd B :=
  ⟨fun hA => (hA.mul hB).mono (by omega), fun hA => (hA.mul hB.star).mono (by omega),
    fun hA => (hB.star.mul hA).mono (by omega),
    fun hA ht => (hA.mul hB).tr_comm hB.star.toW (by omega) ()⟩

theorem gd_Yy (a : Fin 5) : Gd (Yy h hα he a) := by
  have h1 : ∀ j, KOp.W (-1) ((pt hα he).Gr h * dj w1 j) := fun j =>
    (((pt hα he).W_Gr h).mul (W_dj j)).mono (by norm_num)
  have h2 : KOp.Kn (-2) ((pt hα he).Gr h * Mr w1 h) :=
    (((pt hα he).W_Gr h).mul_Kn (kn_Mr h)).mono (by norm_num)
  have h3 : KOp.W (-1) ((pt hα he).Gr h) := ((pt hα he).W_Gr h).mono (by norm_num)
  fin_cases a
  exacts [.ofW (h1 0), .ofW (h1 1), .ofW (h1 2), .ofKn (h2.smul _), .ofW (h3.smul _)]

/-- `tr A G A* ≥ 0` -/
theorem pos01 {t : ℤ} {A : KOp w1} (hA : KOp.Kn t A) (ht : t ≤ -1) :
    0 ≤ (KOp.tr (A * (pt hα he).Gr h * star A) ()).re := by
  have h1 : A * (pt hα he).Gr h * star A
      = ∑ a, (A * Yy h hα he a) * star (A * Yy h hα he a) := by
    conv_lhs => rw [Gr_sum h hα he]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul]; simp only [mul_assoc]
  have h2 : ∀ a, KOp.Kn (t - 1) (A * Yy h hα he a) := fun a => (gd_Yy h hα he a).r hA
  rw [h1, KOp.tr_sum _ _ fun a _ => ((h2 a).mul (h2 a).star).tc (by omega), Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => KOp.tr_mul_star_nonneg ((h2 a).1 ())

/-- `tr A G A* G ≥ 0` -/
theorem pos11 {t : ℤ} {A : KOp w1} (hA : KOp.Kn t A) (ht : t ≤ 0) :
    0 ≤ (KOp.tr (A * (pt hα he).Gr h * star A * (pt hα he).Gr h) ()).re := by
  have hY := gd_Yy h hα he
  have h1 : A * (pt hα he).Gr h * star A * (pt hα he).Gr h
      = ∑ b, ∑ a, (A * Yy h hα he a * star (Yy h hα he a) * star A * Yy h hα he b)
          * star (Yy h hα he b) := by
    conv_lhs => rw [Gr_sum h hα he]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_assoc]
  have h0 : ∀ a, KOp.Kn (2 * t - 2) (A * Yy h hα he a * star (Yy h hα he a) * star A) := fun a =>
    (((hY a).rs ((hY a).r hA)).mul hA.star).mono (by omega)
  have h3 : ∀ a b, KOp.Tc ((A * Yy h hα he a * star (Yy h hα he a) * star A * Yy h hα he b)
      * star (Yy h hα he b)) := fun a b => ((hY b).rs ((hY b).r (h0 a))).tc (by omega)
  rw [h1, KOp.tr_sum _ _ fun b _ => KOp.Tc.sum _ _ fun a _ => h3 a b, Complex.re_sum]
  refine Finset.sum_nonneg fun b _ => ?_
  rw [KOp.tr_sum _ _ fun a _ => h3 a b, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [(hY b).c (h0 a) (by omega)]
  have h4 : star (Yy h hα he b) * (A * Yy h hα he a * star (Yy h hα he a) * star A * Yy h hα he b)
      = (star (Yy h hα he b) * A * Yy h hα he a)
        * star (star (Yy h hα he b) * A * Yy h hα he a) := by
    simp only [star_mul, star_star, mul_assoc]
  rw [h4]
  exact KOp.tr_mul_star_nonneg (((hY a).r ((hY b).ls hA)).1 ())

/-- `tr A (αGVG + dGG) A* ≥ 0` for `d ≥ 0` -/
theorem posV {t : ℤ} {A : KOp w1} (hA : KOp.Kn t A) (ht : t ≤ 0) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ (KOp.tr (A * ((α : ℂ) • ((pt hα he).Gr h * Mr w1 (rtV h) * (pt hα he).Gr h)
      + (d : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)) * star A) ()).re := by
  have hG := (pt hα he).W_Gr h
  have h1 : KOp.Kn (t - 2) (A * (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr w1 h))) :=
    (hA.mul ((hG.mul_Kn (kn_Mr h)).smul _)).mono (by omega)
  have h2 : KOp.Kn (t - 2) (A * (((√d : ℝ) : ℂ) • (pt hα he).Gr h)) :=
    (hA.mul_W (hG.smul _)).mono (by omega)
  have h3 : A * ((α : ℂ) • ((pt hα he).Gr h * Mr w1 (rtV h) * (pt hα he).Gr h)
      + (d : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)) * star A
      = (A * (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr w1 h)))
        * star (A * (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr w1 h)))
      + (A * (((√d : ℝ) : ℂ) • (pt hα he).Gr h)) * star (A * (((√d : ℝ) : ℂ) • (pt hα he).Gr h)) := by
    rw [← GVG_eq h hα he, ← GG_eq h hα he hd, star_mul A, star_mul A]
    simp only [mul_add, add_mul, mul_assoc]
  rw [h3, KOp.tr_add ((h1.mul h1.star).tc (by omega)) ((h2.mul h2.star).tc (by omega)),
    Complex.add_re]
  exact add_nonneg (KOp.tr_mul_star_nonneg (h1.1 ())) (KOp.tr_mul_star_nonneg (h2.1 ()))

end

end

end BeatLieb.V2
