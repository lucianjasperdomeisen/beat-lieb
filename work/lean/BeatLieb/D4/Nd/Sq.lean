module

public import BeatLieb.D4.Sq
public import BeatLieb.D4.Nd.Lim

/-!
# Positivity of squares

For `A` without multiplication part, the traces of `A A*`, `A G A*`, `A G A* G` and
`A (G - E G G + ∑ G ∂ₐ∂ₐ G) A*` are nonnegative. All follow from `G = ∑ Y_a Y_a*`,
which holds up to the first order part.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-! ### The same operator with a different first order part -/

section
variable {J : Type} {w : Wt J}

/-- the same operators, maybe with different first order parts -/
def Sm (A B : KOp ν w) : Prop := ∀ a b, D4.Sm (A a b) (B a b)

theorem Sm.refl (A : KOp ν w) : Sm A A := fun _ _ => D4.Sm.refl _

theorem Sm.add {A A' B B' : KOp ν w} (h : Sm A A') (h' : Sm B B') : Sm (A + B) (A' + B') :=
  fun a b => (h a b).add (h' a b)

theorem Sm.smul {A A' : KOp ν w} (c : ℂ) (h : Sm A A') : Sm (c • A) (c • A') :=
  fun a b => (h a b).smul c

theorem Sm.mul {A A' B B' : KOp ν w} (h : Sm A A') (h' : Sm B B') : Sm (A * B) (A' * B') :=
  fun a b => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact D4.Sm.sum _ fun c _ => (h a c).mul (h' c b)

theorem Sm.mid {A X X' C : KOp ν w} (h : Sm X X') (hA : ∀ a b i p, ((A a b).a i).D p = 0)
    (hC : ∀ a b i p, ((C a b).a i).D p = 0) : A * X * C = A * X' * C :=
  Matrix.ext fun a b => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      (h d c).mid (hA a d) (hC c b)

theorem Sm.right {A X X' : KOp ν w} {s : ℤ} (h : Sm X X') (hA : KOp.Pn s A) : A * X = A * X' :=
  Matrix.ext fun a b => by
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => (h c b).right (hA a c)

theorem sm_Vr : Sm (Vr h w) (Mr (rtV h) w) := fun a b => D4.sm_Vr ((rtV h).rt a b)

end

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)

/-- the factors in `G = ∑ Y Y*` -/
def Yy : Fin 6 → KOp ν w1 :=
  ![(pt hα he).Gr h * dj ν w1 0, (pt hα he).Gr h * dj ν w1 1, (pt hα he).Gr h * dj ν w1 2,
    (pt hα he).Gr h * dj ν w1 3, ((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr h w1), ((√e : ℝ) : ℂ) • (pt hα he).Gr h]

theorem ca_mul (A : KOp ν w1) : ((pt hα he).ca ν) * A = (α : ℂ) • A :=
  Matrix.ext fun a b => (KOp.di_mul_co _ _ _ _).trans (D4.ca_mul hα he (A a b))

theorem ce_mul (A : KOp ν w1) : ((pt hα he).ce ν) * A = (e : ℂ) • A :=
  Matrix.ext fun a b => (KOp.di_mul_co _ _ _ _).trans (D4.ce_mul hα he (A a b))

theorem Mr_sq : Mr h w1 * Mr h w1 = Mr (rtV h) w1 := Mr_mul h

theorem GVG_eq : ((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr h w1)
    * star (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr h w1))
    = (α : ℂ) • ((pt hα he).Gr h * Mr (rtV h) w1 * (pt hα he).Gr h) := by
  rw [KOp.star_smul', star_mul, star_Mr, (pt hα he).star_Gr, Complex.conj_ofReal,
    smul_mul_smul_comm, sq_coe hα, ← Mr_sq h]
  simp only [mul_assoc]

theorem GG_eq {c : ℝ} (hc : 0 ≤ c) : ((√c : ℝ) : ℂ) • (pt hα he).Gr h
    * star (((√c : ℝ) : ℂ) • (pt hα he).Gr h)
    = (c : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h) := by
  rw [KOp.star_smul', (pt hα he).star_Gr, Complex.conj_ofReal, smul_mul_smul_comm, sq_coe hc]

theorem GdG_eq (j : Fin 4) : (pt hα he).Gr h * dj ν w1 j * star ((pt hα he).Gr h * dj ν w1 j)
    = -((pt hα he).Gr h * dj ν w1 j * dj ν w1 j * (pt hα he).Gr h) := by
  rw [star_mul, star_dj, (pt hα he).star_Gr]
  simp only [neg_mul, mul_neg, mul_assoc]

/-- `G = -∑ G∂ⱼ∂ⱼG + αGVG + eGG` -/
theorem Gr_split : (pt hα he).Gr h
    = -((pt hα he).Gr h * dj ν w1 0 * dj ν w1 0 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj ν w1 1 * dj ν w1 1 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj ν w1 2 * dj ν w1 2 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj ν w1 3 * dj ν w1 3 * (pt hα he).Gr h)
      + (α : ℂ) • ((pt hα he).Gr h * Vr h w1 * (pt hα he).Gr h)
      + (e : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h) := by
  have h1 : (pt hα he).Gr h = (pt hα he).Gr h * ((pt hα he).Hr h * (pt hα he).Gr h) := by
    rw [(pt hα he).Hr_mul_Gr, mul_one]
  have h2 : (pt hα he).Hr h * (pt hα he).Gr h
      = -((dj ν w1 0 * dj ν w1 0 + dj ν w1 1 * dj ν w1 1 + dj ν w1 2 * dj ν w1 2
          + dj ν w1 3 * dj ν w1 3) * (pt hα he).Gr h)
        + (α : ℂ) • (Vr h w1 * (pt hα he).Gr h) + (e : ℂ) • (pt hα he).Gr h := by
    rw [Par.Hr, Fin.sum_univ_four, add_mul, add_mul, mul_assoc ((pt hα he).ca ν), ca_mul hα he,
      ce_mul hα he, neg_mul]
  rw [h2] at h1
  conv_lhs => rw [h1]
  simp only [mul_add, add_mul, mul_neg, mul_smul_comm, mul_assoc]

theorem sm_GVG : Sm ((pt hα he).Gr h * Vr h w1 * (pt hα he).Gr h)
    ((pt hα he).Gr h * Mr (rtV h) w1 * (pt hα he).Gr h) :=
  ((Sm.refl _).mul (sm_Vr h)).mul (Sm.refl _)

/-- `G = ∑ Y Y*` as operators -/
theorem Gr_sum : Sm ((pt hα he).Gr h) (∑ a, Yy h hα he a * star (Yy h hα he a)) := by
  rw [Fin.sum_univ_six]
  simp only [Yy, Matrix.cons_val]
  rw [GdG_eq h hα he, GdG_eq h hα he, GdG_eq h hα he, GdG_eq h hα he, GVG_eq h hα he,
    GG_eq h hα he he.le]
  conv_lhs => rw [Gr_split h hα he]
  have h1 := ((Sm.refl (-((pt hα he).Gr h * dj ν w1 0 * dj ν w1 0 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj ν w1 1 * dj ν w1 1 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj ν w1 2 * dj ν w1 2 * (pt hα he).Gr h
      + (pt hα he).Gr h * dj ν w1 3 * dj ν w1 3 * (pt hα he).Gr h))).add
    ((sm_GVG h hα he).smul (α : ℂ))).add (Sm.refl ((e : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)))
  convert h1 using 1
  abel

/-- multiplication by `B` or `B*` lowers the order of a kernel by one -/
structure Gd (B : KOp ν w1) : Prop where
  r : ∀ {t : ℤ} {A : KOp ν w1}, KOp.Kn t A → KOp.Kn (t - 1) (A * B)
  rs : ∀ {t : ℤ} {A : KOp ν w1}, KOp.Kn t A → KOp.Kn (t - 1) (A * star B)
  ls : ∀ {t : ℤ} {A : KOp ν w1}, KOp.Kn t A → KOp.Kn (t - 1) (star B * A)
  p : ∀ {t : ℤ} {A : KOp ν w1}, KOp.Pn t A → KOp.Pn (t - 1) (A * B)
  ps : ∀ {t : ℤ} {A : KOp ν w1}, KOp.Pn t A → KOp.Pn (t - 1) (A * star B)
  c : ∀ {t : ℤ} {A : KOp ν w1}, KOp.Pn t A → t ≤ -3 →
    KOp.tr (A * B * star B) () = KOp.tr (star B * (A * B)) ()

theorem Gd.ofW {B : KOp ν w1} (hB : KOp.W (-1) B) : Gd B :=
  ⟨fun hA => hA.mul_W hB, fun hA => hA.mul_W hB.star, fun hA => (hB.star.mul_Kn hA).mono (by omega),
    fun hA => hA.mul_W hB, fun hA => hA.mul_W hB.star,
    fun hA ht => (hA.mul_W hB).tr_comm hB.star (by omega) ()⟩

theorem Gd.ofKn {B : KOp ν w1} (hB : KOp.Kn (-2) B) : Gd B :=
  ⟨fun hA => (hA.mul hB).kn.mono (by omega), fun hA => (hA.mul hB.star).kn.mono (by omega),
    fun hA => (hB.star.mul hA).kn.mono (by omega), fun hA => (hA.kn.mul hB).mono (by omega),
    fun hA => (hA.kn.mul hB.star).mono (by omega),
    fun hA ht => (hA.kn.mul hB).kn.tr_comm hB.star (by omega) ()⟩

theorem gd_Yy (a : Fin 6) : Gd (Yy h hα he a) := by
  have h1 : ∀ j, KOp.W (-1) ((pt hα he).Gr h * dj ν w1 j) := fun j =>
    (((pt hα he).W_Gr h).mul (W_dj j)).mono (by norm_num)
  have h2 : KOp.Kn (-2) ((pt hα he).Gr h * Mr h w1) :=
    (((pt hα he).W_Gr h).mul_Kn (kn_Mr h)).mono (by norm_num)
  have h3 : KOp.W (-1) ((pt hα he).Gr h) := ((pt hα he).W_Gr h).mono (by norm_num)
  fin_cases a
  exacts [.ofW (h1 0), .ofW (h1 1), .ofW (h1 2), .ofW (h1 3), .ofKn (h2.smul _), .ofW (h3.smul _)]

/-- `tr A G A* ≥ 0` -/
theorem pos01 {t : ℤ} {A : KOp ν w1} (hA : KOp.Kn t A) (ht : t ≤ -2) :
    0 ≤ (KOp.tr (A * (pt hα he).Gr h * star A) ()).re := by
  have h1 : A * (pt hα he).Gr h * star A
      = ∑ a, (A * Yy h hα he a) * star (A * Yy h hα he a) := by
    rw [(Gr_sum h hα he).mid (fun a b => (hA a b).1) fun a b => (hA.star a b).1]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul]; simp only [mul_assoc]
  have h2 : ∀ a, KOp.Kn (t - 1) (A * Yy h hα he a) := fun a => (gd_Yy h hα he a).r hA
  rw [h1, KOp.tr_sum _ _ fun a _ => ((h2 a).mul (h2 a).star).tc (by omega), Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => KOp.tr_mul_star_nonneg (h2 a) (by omega)

/-- `tr A G A* G ≥ 0` -/
theorem pos11 {t : ℤ} {A : KOp ν w1} (hA : KOp.Kn t A) (ht : t ≤ -1) :
    0 ≤ (KOp.tr (A * (pt hα he).Gr h * star A * (pt hα he).Gr h) ()).re := by
  have hY := gd_Yy h hα he
  have h1 : A * (pt hα he).Gr h * star A * (pt hα he).Gr h
      = ∑ b, ∑ a, (A * Yy h hα he a * star (Yy h hα he a) * star A * Yy h hα he b)
          * star (Yy h hα he b) := by
    rw [(Gr_sum h hα he).right ((hA.mul_W ((pt hα he).W_Gr h)).mul hA.star),
      (Gr_sum h hα he).mid (fun a b => (hA a b).1) fun a b => (hA.star a b).1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_assoc]
  have h0 : ∀ a, KOp.Pn (2 * t - 2) (A * Yy h hα he a * star (Yy h hα he a) * star A) := fun a =>
    (((hY a).rs ((hY a).r hA)).mul hA.star).mono (by omega)
  have h3 : ∀ a b, KOp.Tc ((A * Yy h hα he a * star (Yy h hα he a) * star A * Yy h hα he b)
      * star (Yy h hα he b)) := fun a b => ((hY b).ps ((hY b).p (h0 a))).tc (by omega)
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
  exact KOp.tr_mul_star_nonneg ((hY a).r ((hY b).ls hA)) (by omega)

/-- `tr A (αGVG + dGG) A* ≥ 0` for `d ≥ 0` -/
theorem posV {t : ℤ} {A : KOp ν w1} (hA : KOp.Kn t A) (ht : t ≤ -1) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ (KOp.tr (A * ((α : ℂ) • ((pt hα he).Gr h * Vr h w1 * (pt hα he).Gr h)
      + (d : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)) * star A) ()).re := by
  have hG := (pt hα he).W_Gr h
  have h1 : KOp.Kn (t - 2) (A * (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr h w1))) :=
    (hA.mul ((hG.mul_Kn (kn_Mr h)).smul _)).kn.mono (by omega)
  have h2 : KOp.Kn (t - 2) (A * (((√d : ℝ) : ℂ) • (pt hα he).Gr h)) :=
    (hA.mul_W (hG.smul _)).mono (by omega)
  have h3 : A * ((α : ℂ) • ((pt hα he).Gr h * Vr h w1 * (pt hα he).Gr h)
      + (d : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)) * star A
      = (A * (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr h w1)))
        * star (A * (((√α : ℝ) : ℂ) • ((pt hα he).Gr h * Mr h w1)))
      + (A * (((√d : ℝ) : ℂ) • (pt hα he).Gr h)) * star (A * (((√d : ℝ) : ℂ) • (pt hα he).Gr h)) := by
    rw [(((sm_GVG h hα he).smul (α : ℂ)).add (Sm.refl _)).mid (fun a b => (hA a b).1)
      fun a b => (hA.star a b).1, ← GVG_eq h hα he, ← GG_eq h hα he hd, star_mul A, star_mul A]
    simp only [mul_add, add_mul, mul_assoc]
  rw [h3, KOp.tr_add ((h1.mul h1.star).tc (by omega)) ((h2.mul h2.star).tc (by omega)),
    Complex.add_re]
  exact add_nonneg (KOp.tr_mul_star_nonneg h1 (by omega)) (KOp.tr_mul_star_nonneg h2 (by omega))

end

end

end BeatLieb.D4.Nd
