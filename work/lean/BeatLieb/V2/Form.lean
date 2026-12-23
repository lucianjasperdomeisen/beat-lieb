module

public import BeatLieb.V2.Idx

/-!
# The quadratic forms on operators

`Ph s M N` is the bilinear form `(A, B) ↦ Re tr (A M B* N)` on operators of order `s`, where `M`, `N`
are words. `Fm.ph` are the forms used for the squares, and `Fm.pos` says that they are nonnegative on
operators without multiplication part.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

/-- operators of order `s`, as a real vector space -/
def Ws (s : ℤ) : Submodule ℝ (KOp w1) where
  carrier := {A | KOp.W s A}
  add_mem' h h' := h.add h'
  zero_mem' := KOp.W.zero s
  smul_mem' c A h := by
    have := KOp.W.smul (c : ℂ) h
    rwa [Complex.coe_smul] at this

variable {φ : E3 → ℂ} (h : RT φ)

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)

/-- `Re tr (A M B* N)` for words `M`, `N` -/
def Ph (s : ℤ) (M N : List Lt) (hs : 2 * s + od M + od N ≤ -2) : Ws s →ₗ[ℝ] Ws s →ₗ[ℝ] ℝ := by
  have hT : ∀ A B : Ws s, KOp.Tc (A.1 * (pt hα he).wd h M * star B.1 * (pt hα he).wd h N) :=
    fun A B => (((KOp.W.mul A.2 ((pt hα he).W_wd h M)).mul (KOp.W.star B.2)).mul
      ((pt hα he).W_wd h N)).tc (by omega)
  refine LinearMap.mk₂ ℝ (fun A B => (KOp.tr (A.1 * (pt hα he).wd h M * star B.1
    * (pt hα he).wd h N) ()).re) ?_ ?_ ?_ ?_
  · intro A A' B
    have h1 := KOp.tr_add (hT A B) (hT A' B) ()
    rw [← add_mul, ← add_mul, ← add_mul] at h1
    change (KOp.tr ((A.1 + A'.1) * _ * star B.1 * _) ()).re = _
    rw [h1, Complex.add_re]
  · intro c A B
    change (KOp.tr ((c • A.1) * _ * star B.1 * _) ()).re = c * _
    rw [← Complex.coe_smul c A.1, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, KOp.tr_smul,
      Complex.re_ofReal_mul]
  · intro A B B'
    have h1 := KOp.tr_add (hT A B) (hT A B') ()
    rw [← add_mul, ← mul_add, ← star_add] at h1
    change (KOp.tr (A.1 * _ * star (B.1 + B'.1) * _) ()).re = _
    rw [h1, Complex.add_re]
  · intro c A B
    change (KOp.tr (A.1 * _ * star (c • B.1) * _) ()).re = c * _
    rw [← Complex.coe_smul c B.1, KOp.star_smul', Complex.conj_ofReal, mul_smul_comm,
      smul_mul_assoc, KOp.tr_smul, Complex.re_ofReal_mul]

theorem Ph_apply (s : ℤ) (M N : List Lt) (hs : 2 * s + od M + od N ≤ -2) (A B : Ws s) :
    Ph h hα he s M N hs A B
      = (KOp.tr (A.1 * (pt hα he).wd h M * star B.1 * (pt hα he).wd h N) ()).re := rfl

end

/-- the forms: `tr A u^r A* u^l`, and `tr A (u - u² + u P_a P_a u) A*` -/
inductive Fm | u (r l : ℕ) | V

/-- the order of the operators on which the form is defined -/
def Fm.s : Fm → ℤ
  | .u r l => r + l - 1
  | .V => 0

/-- allowed forms -/
def Fm.ok : Fm → Bool
  | .u r l => (r == 0 && l == 0) || (r == 1 && l == 0) || (r == 1 && l == 1)
  | .V => true

theorem od_rep (r : ℕ) : od (List.replicate r none) = -2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, od_none, ih]; push_cast; ring

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (E : ℝ)

/-- the bilinear forms, with the powers of `E` -/
def Fm.ph : (F : Fm) → Ws F.s →ₗ[ℝ] Ws F.s →ₗ[ℝ] ℝ
  | .u r l => E ^ (r + l) • Ph h hα he (r + l - 1) (List.replicate r none) (List.replicate l none)
      (by rw [od_rep, od_rep]; omega)
  | .V => E • Ph h hα he 0 [none] [] (by decide) - E ^ 2 • Ph h hα he 0 [none, none] [] (by decide)
      + E • ∑ a : Fin 3, Ph h hα he 0 [none, some a, some a, none] [] (by
          simp only [od, nn, gl]; simp)

theorem od_loop (a : Fin 3) : 2 * (0 : ℤ) + od [none, some a, some a, none] + od [] ≤ -2 := by
  simp only [od, nn, gl]; simp

theorem V_ph (A B : Ws 0) : Fm.ph h hα he E .V A B
    = E * (Ph h hα he 0 [none] [] (by decide) A B
      - E * Ph h hα he 0 [none, none] [] (by decide) A B
      + ∑ a : Fin 3, Ph h hα he 0 [none, some a, some a, none] [] (od_loop a) A B) := by
  change (E • Ph h hα he 0 [none] [] (by decide) - E ^ 2 • Ph h hα he 0 [none, none] [] (by decide)
      + E • ∑ a : Fin 3, Ph h hα he 0 [none, some a, some a, none] [] (od_loop a)) A B = _
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul]
  ring

theorem u_ph (r l : ℕ) (A B : Ws (r + l - 1)) : Fm.ph h hα he E (.u r l) A B
    = E ^ (r + l) * Ph h hα he (r + l - 1) (List.replicate r none) (List.replicate l none)
      (by rw [od_rep, od_rep]; omega) A B := rfl

/-- `G - E G² + ∑ G ∂ₐ∂ₐ G = α G V G + (e - E) G²` -/
theorem V_mid (A : Ws 0) : Ph h hα he 0 [none] [] (by decide) A A
      - E * Ph h hα he 0 [none, none] [] (by decide) A A
      + ∑ a : Fin 3, Ph h hα he 0 [none, some a, some a, none] [] (od_loop a) A A
    = (KOp.tr (A.1 * ((α : ℂ) • ((pt hα he).Gr h * Mr w1 (rtV h) * (pt hα he).Gr h)
      + ((e - E : ℝ) : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)) * star A.1) ()).re := by
  have hT : ∀ X : KOp w1, KOp.W (-2) X → KOp.Tc (A.1 * X * star A.1) := fun X hX =>
    ((KOp.W.mul (KOp.W.mul A.2 hX) (KOp.W.star A.2)).mono (t := -2) (by norm_num)).tc le_rfl
  have hG := (pt hα he).W_Gr h
  have t1 := hT _ hG
  have t2 := hT _ ((hG.mul hG).mono (by norm_num))
  have t3 : ∀ a, KOp.Tc (A.1 * ((pt hα he).Gr h * dj w1 a * dj w1 a * (pt hα he).Gr h) * star A.1) :=
    fun a => hT _ ((((hG.mul (W_dj a)).mul (W_dj a)).mul hG).mono (by norm_num))
  have e1 : A.1 * ((α : ℂ) • ((pt hα he).Gr h * Mr w1 (rtV h) * (pt hα he).Gr h)
      + ((e - E : ℝ) : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)) * star A.1
      = A.1 * (pt hα he).Gr h * star A.1
        + ((-E : ℝ) : ℂ) • (A.1 * ((pt hα he).Gr h * (pt hα he).Gr h) * star A.1)
        + ∑ a, A.1 * ((pt hα he).Gr h * dj w1 a * dj w1 a * (pt hα he).Gr h) * star A.1 := by
    have h1 : (α : ℂ) • ((pt hα he).Gr h * Mr w1 (rtV h) * (pt hα he).Gr h)
        = (pt hα he).Gr h + ((pt hα he).Gr h * dj w1 0 * dj w1 0 * (pt hα he).Gr h
          + (pt hα he).Gr h * dj w1 1 * dj w1 1 * (pt hα he).Gr h
          + (pt hα he).Gr h * dj w1 2 * dj w1 2 * (pt hα he).Gr h)
          - (e : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h) := by
      conv_rhs => enter [1, 1]; rw [Gr_split h hα he]
      abel
    have h2 : ((e - E : ℝ) : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)
        = (e : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h)
          + ((-E : ℝ) : ℂ) • ((pt hα he).Gr h * (pt hα he).Gr h) := by
      rw [← add_smul]; push_cast; rw [sub_eq_add_neg]
    rw [h1, h2, Fin.sum_univ_three]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    abel
  rw [e1, KOp.tr_add (t1.add (t2.smul _)) (KOp.Tc.sum _ _ fun a _ => t3 a),
    KOp.tr_add t1 (t2.smul _), KOp.tr_smul, KOp.tr_sum _ _ fun a _ => t3 a, Complex.add_re,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Ph_apply, Par.wd_cons, Par.wd_nil, mul_one, Par.lt, mul_assoc]
  ring

theorem Fm.pos {F : Fm} (hF : F.ok = true) (hE : 0 ≤ E) (hEe : E ≤ e) (A : Ws F.s)
    (hA : ∀ i p, (A.1.a i).D p = 0) : 0 ≤ F.ph h hα he E A A := by
  cases F with
  | u r l =>
    have h1 : KOp.Kn ((r : ℤ) + l - 1 - 2) A.1 := KOp.W.toKn A.2 hA
    have h2 : Fm.ph h hα he E (.u r l) A A = E ^ (r + l) * (KOp.tr (A.1
        * (pt hα he).wd h (List.replicate r none) * star A.1
        * (pt hα he).wd h (List.replicate l none)) ()).re := rfl
    rw [h2]
    refine mul_nonneg (by positivity) ?_
    simp only [Fm.ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hF
    rcases hF with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · simp only [List.replicate_zero, Par.wd_nil, mul_one]
      exact KOp.tr_mul_star_nonneg (hA ())
    · simp only [List.replicate_zero, List.replicate_one, Par.wd_nil, Par.wd_cons, mul_one]
      exact pos01 h hα he h1 (by norm_num)
    · simp only [List.replicate_one, Par.wd_nil, Par.wd_cons, mul_one]
      exact pos11 h hα he h1 (by norm_num)
  | V =>
    have h1 : KOp.Kn ((0 : ℤ) - 2) A.1 := KOp.W.toKn A.2 hA
    have h2 := posV h hα he h1 (by norm_num) (sub_nonneg.mpr hEe)
    rw [V_ph h hα he E A A, V_mid h hα he E A]
    exact mul_nonneg hE h2

end

end

end BeatLieb.V2
