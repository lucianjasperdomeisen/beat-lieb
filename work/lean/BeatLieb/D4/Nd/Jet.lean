module

public import BeatLieb.D4.Jet
public import BeatLieb.D4.Nd.Word

/-!
# First order expansions for matrices of operators

`IsJet s ε A A₀ A₁`: `A = A₀ + x A₁ + x² R`, where `x` is a small parameter, `A₀` has order `s`, and
`A₁, R` have order `s - ε`, uniformly in `x`. Such expansions can be multiplied, and the trace gives a
derivative at `x = 0`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

variable {ν : ℕ}

/-- `x` as a central element -/
def X : KOp ν wx := KOp.cc (fun i => ((i.1 : ℝ) : ℂ)) ⟨0, od_X⟩

theorem X_comm (A : KOp ν wx) : A * X = X * A := (KOp.cc_comm A).symm
theorem X_left (A B : KOp ν wx) : A * (X * B) = X * (A * B) := by
  rw [← mul_assoc, X_comm, mul_assoc]
theorem W_X : KOp.W 0 (X : KOp ν wx) := KOp.W.cc od_X
theorem tr_X (A : KOp ν wx) (i : Jx) : KOp.tr (X * A) i = (i.1 : ℂ) * KOp.tr A i := KOp.tr_cc A i

/-- `A = A₀ + x A₁ + x² R` -/
def IsJet (s ε : ℤ) (A A₀ A₁ : KOp ν wx) : Prop :=
  KOp.W s A₀ ∧ KOp.W (s - ε) A₁ ∧ ∃ R, KOp.W (s - ε) R ∧ A = A₀ + X * A₁ + X * (X * R)

theorem IsJet.const {s ε : ℤ} {A : KOp ν wx} (h : KOp.W s A) : IsJet s ε A A 0 :=
  ⟨h, KOp.W.zero _, 0, KOp.W.zero _, by simp⟩

theorem IsJet.mul {s t ε : ℤ} (hε : 0 ≤ ε) {A A₀ A₁ B B₀ B₁ : KOp ν wx} (hA : IsJet s ε A A₀ A₁)
    (hB : IsJet t ε B B₀ B₁) : IsJet (s + t) ε (A * B) (A₀ * B₀) (A₁ * B₀ + A₀ * B₁) := by
  obtain ⟨a0, a1, R, r, rfl⟩ := hA
  obtain ⟨b0, b1, S, r', rfl⟩ := hB
  refine ⟨a0.mul b0, ((a1.mul b0).mono (by omega)).add ((a0.mul b1).mono (by omega)),
    A₀ * S + A₁ * B₁ + R * B₀ + X * (A₁ * S + R * B₁) + X * (X * (R * S)), ?_, ?_⟩
  · have x1 : ∀ {C : KOp ν wx} {u : ℤ}, KOp.W u C → u ≤ s + t - ε → KOp.W (s + t - ε) (X * C) :=
      fun hC hu => (W_X.mul hC).mono (by omega)
    refine KOp.W.add (KOp.W.add (KOp.W.add (KOp.W.add ?_ ?_) ?_) ?_) ?_
    · exact (a0.mul r').mono (by omega)
    · exact (a1.mul b1).mono (by omega)
    · exact (r.mul b0).mono (by omega)
    · exact x1 (((a1.mul r').mono (t := s + t - ε) (by omega)).add
        ((r.mul b1).mono (by omega))) le_rfl
    · exact x1 (x1 (r.mul r') (by omega)) le_rfl
  · simp only [mul_add, add_mul, mul_assoc, X_left]
    abel

/-- the expansion of an inverse -/
theorem IsJet.inv {ε : ℤ} (hε : 0 ≤ ε) {H G H' G' Y Y' : KOp ν wx} (h1 : H * G = 1) (h2 : G' * H' = 1)
    (hG : KOp.W (-2) G) (hG' : KOp.W (-2) G') (hH : H' = H + X * Y + X * (X * Y'))
    (hY : KOp.W (2 - ε) Y) (hY' : KOp.W (2 - ε) Y') : IsJet (-2) ε G' G (-(G * Y * G)) := by
  have e1 : G' = G - X * (G' * (Y + X * Y') * G) := by
    have e2 : G' * (H' - H) * G = G - G' := by
      rw [mul_sub, sub_mul, h2, one_mul, mul_assoc, h1, mul_one]
    have e3 : H' - H = X * (Y + X * Y') := by rw [hH, mul_add]; abel
    rw [e3, X_left, mul_assoc] at e2
    rw [e2]; abel
  have hZ : KOp.W (2 - ε) (Y + X * Y') := hY.add ((W_X.mul hY').mono (by omega))
  refine ⟨hG, (((hG.mul hY).mul hG).mono (by omega)).neg,
    -(G * Y' * G) + G' * (Y + X * Y') * G * (Y + X * Y') * G, ?_, ?_⟩
  · exact (((hG.mul hY').mul hG).mono (by omega)).neg.add
      ((((((hG'.mul hZ).mul hG).mul hZ).mul hG)).mono (by omega))
  · conv_lhs => rw [e1, e1]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, X_left]
    abel

/-- **A first order expansion gives the derivative of the trace.** -/
theorem IsJet.deriv {s ε : ℤ} {A A₀ A₁ : KOp ν wx} (hA : IsJet s ε A A₀ A₁) (h0 : KOp.Tc A₀)
    (hs : s - ε ≤ -1) {f : ℝ → ℂ} {c : ℂ} (hf : ∀ i : Jx, f i.1 = KOp.tr A i)
    (hf0 : ∀ i, KOp.tr A₀ i = f 0) (hc : ∀ i, KOp.tr A₁ i = c) : HasDerivAt f c 0 := by
  obtain ⟨-, a1, R, r, rfl⟩ := hA
  obtain ⟨C, hC, hR⟩ := KOp.tr_bdd (r.tc hs)
  refine hasDerivAt_of_sq (C := C) fun x hx => ?_
  have t1 : KOp.Tc (X * A₁) := ((W_X.mul a1).mono (t := s - ε) (by omega)).tc hs
  have t2 : KOp.Tc (X * (X * R)) :=
    ((W_X.mul (W_X.mul r)).mono (t := s - ε) (by omega)).tc hs
  have h1 := hf ⟨x, hx⟩
  rw [KOp.tr_add (h0.add t1) t2, KOp.tr_add h0 t1, tr_X, tr_X, tr_X] at h1
  simp only [hf0, hc] at h1
  rw [h1]
  have h2 : f 0 + x * c + x * (x * KOp.tr R ⟨x, hx⟩) - f 0 - x * c
      = ((x ^ 2 : ℝ) : ℂ) * KOp.tr R ⟨x, hx⟩ := by push_cast; ring
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), mul_comm]
  exact mul_le_mul_of_nonneg_right (hR _) (sq_nonneg x)

theorem IsJet.sub {s ε : ℤ} {A A₀ A₁ B B₀ B₁ : KOp ν wx} (hA : IsJet s ε A A₀ A₁)
    (hB : IsJet s ε B B₀ B₁) : IsJet s ε (A - B) (A₀ - B₀) (A₁ - B₁) := by
  obtain ⟨a0, a1, R, r, rfl⟩ := hA
  obtain ⟨b0, b1, S, r', rfl⟩ := hB
  exact ⟨a0.sub b0, a1.sub b1, R - S, r.sub r', by simp only [mul_sub]; abel⟩

/-! ### Derivatives of words -/

section
variable {J : Type} {w : Wt J}

/-- Leibniz rule: `d` on one letter at a time -/
def dw (l d : Lt → KOp ν w) : List Lt → KOp ν w
  | [] => 0
  | a :: F => d a * (F.map l).prod + l a * dw l d F

theorem dw_add (l d d' : Lt → KOp ν w) (F : List Lt) :
    dw l (fun a => d a + d' a) F = dw l d F + dw l d' F := by
  induction F with
  | nil => simp [dw]
  | cons a F ih => simp only [dw, ih, add_mul, mul_add]; abel

theorem dw_smul (l d : Lt → KOp ν w) (c : ℂ) (F : List Lt) :
    dw l (fun a => c • d a) F = c • dw l d F := by
  induction F with
  | nil => simp [dw]
  | cons a F ih => simp only [dw, ih, smul_add, mul_smul_comm, smul_mul_assoc]

/-- `G ↦ r`, `∂ᵢ ↦ 0` -/
def dI (l : Lt → KOp ν w) (r : List Lt) : Lt → KOp ν w
  | none => (r.map l).prod
  | some _ => 0
/-- `G ↦ 0`, `∂ᵢ ↦ δᵢⱼ` -/
def dD (w : Wt J) (j : Fin 4) : Lt → KOp ν w
  | none => 0
  | some i => if i = j then 1 else 0
/-- `G ↦ G`, `∂ᵢ ↦ 0` -/
def dN (l : Lt → KOp ν w) : Lt → KOp ν w
  | none => l none
  | some _ => 0

theorem mul_sum_map (l : Lt → KOp ν w) (a : Lt) (S : List (List Lt)) :
    l a * (S.map fun F => (F.map l).prod).sum
      = ((S.map (a :: ·)).map fun F => (F.map l).prod).sum := by
  induction S with
  | nil => simp
  | cons F S ih => simp only [List.map_cons, List.sum_cons, mul_add, ih, List.prod_cons]

theorem dw_ins (l : Lt → KOp ν w) (r : List Lt) (F : List Lt) :
    dw l (dI l r) F
      = ((insG r F).map fun F' => (F'.map l).prod).sum := by
  induction F with
  | nil => simp [dw, insG]
  | cons a F ih =>
    rw [dw, ih, mul_sum_map]
    cases a <;> simp [insG, dI]

theorem dw_del (l : Lt → KOp ν w) (j : Fin 4) (F : List Lt) :
    dw l (dD w j) F
      = ((del j F).map fun F' => (F'.map l).prod).sum := by
  induction F with
  | nil => simp [dw, del]
  | cons a F ih =>
    rw [dw, ih, mul_sum_map]
    cases a with
    | none => simp [del, dD]
    | some i => by_cases h : i = j <;> simp [del, dD, h]

theorem dw_G (l : Lt → KOp ν w) (F : List Lt) :
    dw l (dN l) F
      = ((nn F : ℕ) : ℂ) • (F.map l).prod := by
  induction F with
  | nil => simp [dw, nn]
  | cons a F ih =>
    rw [dw, ih]
    cases a with
    | none => simp only [nn, dN, List.map_cons, List.prod_cons, mul_smul_comm]; push_cast; module
    | some i => simp [nn, dN]

theorem tr_sum_map {S : List (List Lt)} {l : List Lt → KOp ν w} (hS : ∀ F ∈ S, KOp.Tc (l F)) (i : J) :
    KOp.Tc (S.map l).sum ∧ KOp.tr (S.map l).sum i = (S.map fun F => KOp.tr (l F) i).sum := by
  induction S with
  | nil => exact ⟨by simpa using KOp.Tc.zero, by simpa using KOp.tr_zero i⟩
  | cons F S ih =>
    obtain ⟨h1, h2⟩ := ih fun F' hF' => hS F' (List.mem_cons_of_mem _ hF')
    have h3 := hS F List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨h3.add h1, by rw [KOp.tr_add h3 h1, h2]⟩

end

theorem IsJet.word {ε : ℤ} (hε : 0 ≤ ε) {l' l d : Lt → KOp ν wx}
    (hl : ∀ a, IsJet (od [a]) ε (l' a) (l a) (d a)) (F : List Lt) :
    IsJet (od F) ε (F.map l').prod (F.map l).prod (dw l d F) := by
  induction F with
  | nil => exact IsJet.const KOp.W.one
  | cons a F ih =>
    have h1 := (hl a).mul hε ih
    have h2 : od [a] + od F = od (a :: F) := by rw [← od_append]; rfl
    rw [h2] at h1
    simpa [dw] using h1

/-! ### Traces of the derivatives -/

variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ) {J : Type} {w : Wt J} {α e : J → ℝ} (P : Par w α e)

theorem tr_ins {D : List (Fin 4)} {F : List Lt} (hF : od F + D.length ≤ 1) (i : J) :
    KOp.Tc (dw (P.lt h) (dI (P.lt h) (loop D)) F) ∧
    (KOp.tr (dw (P.lt h) (dI (P.lt h) (loop D)) F) i).re
      = ∑ g ∈ Finset.range (nn F), La h (α i) (e i) (nn F + 1)
        ((gl F).map (aft g) ++ D.map fun j => (g + 1, j)) := by
  rw [dw_ins]
  have h1 : ∀ F' ∈ insG (loop D) F, KOp.Tc (F'.map (P.lt h)).prod := fun F' hF' =>
    P.tc_wd h (by rw [insG_od D F F' hF']; omega)
  obtain ⟨h2, h3⟩ := tr_sum_map h1 i
  refine ⟨h2, ?_⟩
  rw [h3, re_sum, List.map_map, ← sum_range_list]
  congr 1
  have h4 : ∀ F' g, (nn F' = nn F + 1 ∧
      (gl F').Perm ((gl F).map (aft g) ++ D.map fun j => (g + 1, j))) →
      (KOp.tr (F'.map (P.lt h)).prod i).re = La h (α i) (e i) (nn F + 1)
        ((gl F).map (aft g) ++ D.map fun j => (g + 1, j)) := fun F' g ⟨e1, e2⟩ => by
    have := P.tr_wd h F' i
    rw [Par.wd] at this
    rw [this, tw_re, e1, La_perm h (P.nn i) (P.pos i) _ e2]
  have h5 := (insG_spec D F).imp h4
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h5

theorem tr_del {j : Fin 4} {F : List Lt} (hF : od F ≤ 0) (i : J) :
    KOp.Tc (dw (P.lt h) (dD w j) F) ∧
    (KOp.tr (dw (P.lt h) (dD w j) F) i).re = dl j (gl F) (La h (α i) (e i) (nn F)) := by
  rw [dw_del]
  have h1 : ∀ F' ∈ del j F, KOp.Tc (F'.map (P.lt h)).prod := fun F' hF' =>
    P.tc_wd h (by rw [(del_od j F F' hF').1]; omega)
  obtain ⟨h2, h3⟩ := tr_sum_map h1 i
  refine ⟨h2, ?_⟩
  rw [h3, re_sum, List.map_map]
  refine del_spec j F _ _ fun F' hF' => ?_
  have := P.tr_wd h F' i
  rw [Par.wd] at this
  rw [Function.comp_apply, this, tw_re, (del_od j F F' hF').2]

end

end BeatLieb.D4.Nd
