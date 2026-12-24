module

public import BeatLieb.Mag.Pt

/-!
# Jets and the pointwise inequality

`jt E b A u = (√E u, b u, D₁u, …, D_d u)`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real
open scoped ContDiff

noncomputable section

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the indices of the components of a jet -/
abbrev Kx (d : ℕ) := Option (Option (Fin d))

/-- jets, `F^(2+d)` -/
abbrev Jt (F : Type*) (d : ℕ) := PiLp 2 fun _ : Kx d => F

/-- `(√E u, b u, D₁u, …, D_d u)` -/
def jt (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F) (u : Rd d → F) (x : Rd d) : Jt F d :=
  WithLp.toLp 2 fun k => match k with
    | none => ((√E : ℝ) : ℂ) • u x
    | some none => ((b x : ℝ) : ℂ) • u x
    | some (some j) => Dm A j u x

section
variable (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F) (u : Rd d → F) (x : Rd d)

@[simp] theorem jt_none : jt E b A u x none = ((√E : ℝ) : ℂ) • u x := rfl
@[simp] theorem jt_some_none : jt E b A u x (some none) = ((b x : ℝ) : ℂ) • u x := rfl
@[simp] theorem jt_some_some (j : Fin d) : jt E b A u x (some (some j)) = Dm A j u x := rfl

theorem inner_J (y z : Jt F d) :
    ⟪y, z⟫ = ⟪y none, z none⟫ + (⟪y (some none), z (some none)⟫
      + ∑ j, ⟪y (some (some j)), z (some (some j))⟫) := by
  rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_option]

omit [InnerProductSpace ℂ F] in
theorem norm_J (y : Jt F d) :
    ‖y‖ ^ 2 = ‖y none‖ ^ 2 + (‖y (some none)‖ ^ 2 + ∑ j, ‖y (some (some j))‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_option]

theorem Dm_zero (j : Fin d) : Dm (0 : Fin d → Rd d → F →L[ℂ] F) j u x = pt j u x := by
  simp [Dm]

end

theorem re_smul2 (c : ℝ) (y z : F) : (⟪(c : ℂ) • y, (c : ℂ) • z⟫).re = c ^ 2 * (⟪y, z⟫).re := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, sq]

theorem re_self (y : F) : (⟪y, y⟫).re = ‖y‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem re_smul1 (c : ℝ) (y z : F) : (⟪(c : ℂ) • y, z⟫).re = c * (⟪y, z⟫).re := by
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

theorem re_ofReal (c : ℝ) (z : ℂ) : (⟪(c : ℂ), z⟫).re = c * z.re := by
  have h := re_smul1 (F := ℂ) c 1 z
  rw [smul_eq_mul, mul_one] at h
  rw [h]; simp

section
variable {ε E : ℝ} {b : Rd d → ℝ} {u : Rd d → F} {g : Rd d → ℂ} {A : Fin d → Rd d → F →L[ℂ] F}

omit [InnerProductSpace ℂ F] in
theorem fe_nonneg (x : Rd d) : 0 ≤ fe ε u g x := smoothTransition.nonneg _

omit [InnerProductSpace ℂ F] in
theorem fe_le_one (x : Rd d) : fe ε u g x ≤ 1 := smoothTransition.le_one _

omit [InnerProductSpace ℂ F] in
theorem fw_nonneg (x : Rd d) : 0 ≤ fe ε u g x * we ε u g x := by
  rcases le_total (we ε u g x) 0 with h | h
  · rw [fe, smoothTransition.zero_of_nonpos h, zero_mul]
  · exact mul_nonneg (fe_nonneg x) h

/-- the inequality at a point -/
theorem ineq_pt (hE : 0 ≤ E) (hε : 0 < ε) (hu : Ts u) (hg : Ts g) (hA : Sa A) (x : Rd d) :
    E * (fe ε u g x * we ε u g x) ≤ (⟪jt E b A (pe ε u g) x, jt E b A u x⟫).re
      - (⟪jt E b 0 (fun y => ((fe ε u g y : ℝ) : ℂ)) x, jt E b 0 g x⟫).re := by
  have hq := qe_pos hε u x
  set q := qe ε u x with hqd
  set f := fe ε u g x with hfd
  have hf0 : 0 ≤ f := fe_nonneg x
  -- the terms without derivatives
  have h1 : (⟪pe ε u g x, u x⟫).re = f / q * ‖u x‖ ^ 2 := by
    rw [pe, re_smul1, re_self]
  have h2 : we ε u g x ≤ ‖u x‖ ^ 2 / q - (g x).re := by
    have h3 := qe_sq (ε := ε) u x
    have h4 : ε ≤ q := qe_ge u x
    rw [← hqd] at h3
    rw [we, ← hqd]
    have h5 : q - ε ≤ ‖u x‖ ^ 2 / q := by
      rw [le_div_iff₀ hq]; nlinarith
    linarith
  -- the derivatives
  have h6 : ∀ j, 0 ≤ (⟪Dm A j (pe ε u g) x, Dm A j u x⟫).re - pt j (fe ε u g) x * (pt j g x).re := by
    intro j
    have h7 := kato_pt (u x) (Dm A j u x) (pt j (fe ε u g) x) hq (norm_le_qe u x) hf0
    rw [← Dm_pe hε hu hg hA j x, re_Dm hA] at h7
    have h8 := pt_we hε hu hg j x
    have h9 := pt_fe hε hu hg j x
    obtain ⟨L, -, hL, -⟩ := exists_L
    have h10 : 0 ≤ pt j (fe ε u g) x * pt j (we ε u g) x := by
      rw [h9, mul_assoc]
      exact mul_nonneg (hL _).1 (mul_self_nonneg _)
    rw [h8, mul_sub] at h10
    linarith
  rw [inner_J, inner_J]
  simp only [jt_none, jt_some_none, jt_some_some, Complex.add_re, Complex.re_sum, Dm_zero, re_smul2,
    h1, re_ofReal, pt_ofReal (hu.fe hε hg)]
  have h11 : ∑ j, pt j (fe ε u g) x * (pt j g x).re
      ≤ ∑ j, (⟪Dm A j (pe ε u g) x, Dm A j u x⟫).re :=
    Finset.sum_le_sum fun j _ => by linarith [h6 j]
  have h12 : f * we ε u g x ≤ f / q * ‖u x‖ ^ 2 - f * (g x).re := by
    calc f * we ε u g x ≤ f * (‖u x‖ ^ 2 / q - (g x).re) := mul_le_mul_of_nonneg_left h2 hf0
      _ = _ := by ring
  have h13 : 0 ≤ f * we ε u g x := fw_nonneg x
  have h14 : 0 ≤ b x ^ 2 * (f / q * ‖u x‖ ^ 2 - f * (g x).re) := mul_nonneg (sq_nonneg _) (h13.trans h12)
  have h15 := mul_le_mul_of_nonneg_left h12 hE
  rw [sq_sqrt hE]
  linarith

theorem abs_pt_fe (hε : 0 < ε) (hu : Ts u) (hg : Ts g) (hA : Sa A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t, 0 ≤ deriv smoothTransition t ∧ deriv smoothTransition t ≤ L) (j : Fin d) (x : Rd d) :
    |pt j (fe ε u g) x| ≤ L * (‖Dm A j u x‖ + ‖pt j g x‖) := by
  have hq := qe_pos hε u x
  rw [pt_fe hε hu hg, abs_mul, abs_of_nonneg (hL _).1]
  refine mul_le_mul (hL _).2 ?_ (abs_nonneg _) hL0
  rw [pt_we hε hu hg, ← re_Dm hA]
  refine (abs_sub _ _).trans (add_le_add ?_ (Complex.abs_re_le_norm _))
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq, mul_comm]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_le_qe u x) (norm_nonneg _)))

/-- the bounds for the components -/
theorem jt_pe_le (hε : 0 < ε) (hu : Ts u) (hg : Ts g) (hA : Sa A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t, 0 ≤ deriv smoothTransition t ∧ deriv smoothTransition t ≤ L) (x : Rd d) (k : Kx d) :
    ‖jt E b A (pe ε u g) x k‖ ≤ (L + 2 / ε) * (‖jt E b A u x k‖ + ‖jt E b 0 g x k‖) := by
  have hq := qe_pos hε u x
  have hM : 0 ≤ L + 2 / ε := by positivity
  have h1 : ‖pe ε u g x‖ ≤ (L + 2 / ε) * ‖u x‖ := by
    rw [pe, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (fe_nonneg x) hq.le)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc fe ε u g x / qe ε u x ≤ 1 / ε := div_le_div₀ zero_le_one (fe_le_one x) hε (qe_ge u x)
      _ ≤ 2 / ε := by gcongr; norm_num
      _ ≤ _ := by linarith
  have h2 : ∀ c : ℂ, ‖c • pe ε u g x‖ ≤ (L + 2 / ε) * (‖c • u x‖ + ‖c • g x‖) := fun c => by
    rw [norm_smul, norm_smul]
    calc ‖c‖ * ‖pe ε u g x‖ ≤ ‖c‖ * ((L + 2 / ε) * ‖u x‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (L + 2 / ε) * (‖c‖ * ‖u x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hM
  match k with
  | none => exact h2 _
  | some none => exact h2 _
  | some (some j) =>
    rw [jt_some_some, jt_some_some, jt_some_some, Dm_zero, Dm_pe hε hu hg hA j x]
    have h3 := norm_pt (u x) (Dm A j u x) (pt j (fe ε u g) x) hε (qe_ge u x) (norm_le_qe u x)
      (fe_nonneg (ε := ε) (u := u) (g := g) x) (fe_le_one (ε := ε) (u := u) (g := g) x)
    refine h3.trans ?_
    have h4 := abs_pt_fe hε hu hg hA hL0 hL j x
    have h5 : 0 ≤ 2 / ε * ‖pt j g x‖ := by positivity
    nlinarith

theorem jt_fe_le (hε : 0 < ε) (hu : Ts u) (hg : Ts g) (hA : Sa A) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t, 0 ≤ deriv smoothTransition t ∧ deriv smoothTransition t ≤ L)
    (hL' : ∀ t, smoothTransition t ≤ L * |t|) (x : Rd d) (k : Kx d) :
    ‖jt E b 0 (fun y => ((fe ε u g y : ℝ) : ℂ)) x k‖
      ≤ (L + 2 / ε) * (‖jt E b A u x k‖ + ‖jt E b 0 g x k‖) := by
  have hM : L ≤ L + 2 / ε := le_add_of_nonneg_right (by positivity)
  have h1 : fe ε u g x ≤ (L + 2 / ε) * (‖u x‖ + ‖g x‖) :=
    ((hL' _).trans (mul_le_mul_of_nonneg_left (we_abs hε u g x) hL0)).trans
      (mul_le_mul_of_nonneg_right hM (by positivity))
  have h2 : ∀ c : ℂ, ‖c • ((fe ε u g x : ℝ) : ℂ)‖ ≤ (L + 2 / ε) * (‖c • u x‖ + ‖c • g x‖) := fun c => by
    rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fe_nonneg (u := u) (g := g) x)]
    calc ‖c‖ * fe ε u g x ≤ ‖c‖ * ((L + 2 / ε) * (‖u x‖ + ‖g x‖)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  match k with
  | none => exact h2 _
  | some none => exact h2 _
  | some (some j) =>
    rw [jt_some_some, jt_some_some, jt_some_some, Dm_zero (F := ℂ), Dm_zero (F := ℂ), pt_ofReal (hu.fe hε hg),
      Complex.norm_real, Real.norm_eq_abs]
    exact (abs_pt_fe hε hu hg hA hL0 hL j x).trans (mul_le_mul_of_nonneg_right hM (by positivity))

omit [InnerProductSpace ℂ F] in
/-- from the components to the jet -/
theorem norm_le_of_comp {W : Type*} [NormedAddCommGroup W] {W' : Type*} [NormedAddCommGroup W']
    {y : Jt W d} {z : Jt F d} {z' : Jt W' d} {C : ℝ}
    (h : ∀ k, ‖y k‖ ≤ C * (‖z k‖ + ‖z' k‖)) : ‖y‖ ^ 2 ≤ 2 * C ^ 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ‖y k‖ ^ 2 ≤ (C * (‖z k‖ + ‖z' k‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h k) 2
    _ ≤ _ := by nlinarith [sq_nonneg (C * (‖z k‖ - ‖z' k‖))]

end

end

end BeatLieb.Mag
