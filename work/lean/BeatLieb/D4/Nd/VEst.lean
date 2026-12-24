module

public import BeatLieb.D4.Nd.VDer

/-!
# Estimates for the traces

Comparison with the free resolvent `G₀`: `G₀ - G = a G₀VG = a GVG₀` and `tr G₀ = tr G₀VG₀ = 0`. So
`tr G` and `tr GVG` are `O(a)`, and `tr G = a² tr G₀VG₀VG₀ + O(E⁻²)`. By two squares
`0 ≤ tr G ≤ a² tr G₀VG₀VG₀`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-! ### Operators whose trace vanishes -/

section
variable {J : Type} {w : Wt J}

theorem k2_sum {ι : Type*} (S : Finset ι) (A : ι → D4.KOp w) (i : J) (p q : E4) :
    (∑ c ∈ S, A c).k2 i p q = ∑ c ∈ S, (A c).k2 i p q := by
  simp only [D4.KOp.k2, sum_k, sum_k1, Finset.sum_sub_distrib]

/-- the whole kernel is of first order -/
def K2z (A : KOp ν w) : Prop := ∀ a b i p q, (A a b).k2 i p q = 0

/-- matrices of multipliers -/
def IsDm (A : KOp ν w) : Prop := ∀ a b, D4.KOp.IsD (A a b)

theorem K2z.tr {A : KOp ν w} (hA : K2z A) (i : J) : KOp.tr A i = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  change ∫ p, (A a a).k2 i p p = 0
  simp only [hA a a, integral_zero]

theorem IsDm.k2 {A : KOp ν w} (hA : IsDm A) : K2z A := fun a b i p q => by
  rw [D4.KOp.k2, (hA a b i p q).1, (hA a b i p q).2, sub_zero]

theorem IsDm.mul {A B : KOp ν w} (hA : IsDm A) (hB : K2z B) : K2z (A * B) := fun a b i p q => by
  rw [Matrix.mul_apply, k2_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [D4.KOp.k2_mul, hB c b, hA.k2 a c]
  simp only [(hA a c i _ _).1, zero_mul, mul_zero, add_zero, integral_zero]

theorem K2z.mul {A B : KOp ν w} (hA : K2z A) (hB : IsDm B) : K2z (A * B) := fun a b i p q => by
  rw [Matrix.mul_apply, k2_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [D4.KOp.k2_mul, hA a c, hB.k2 c b]
  simp only [(hB c b i _ _).1, zero_mul, mul_zero, add_zero, integral_zero]

theorem K2z.Vr : K2z (Vr h w) := fun a b i p q => by
  rw [D4.KOp.k2, Vr_co, D4.Vr_k, D4.Vr_k1, sub_self]

variable {α e : J → ℝ} (P : Par w α e) (Z : Par w (fun _ => 0) e)

theorem isDm_G0 : IsDm (Z.Gr h) := fun a b i p q => by
  constructor
  · rw [Z.Gr_k]; simp
  · rw [Z.Gr_k1]; simp

theorem tr_G0 (i : J) : KOp.tr (Z.Gr h) i = 0 := (isDm_G0 h Z).k2.tr i

theorem tr_G0VG0 (i : J) : KOp.tr (Z.Gr h * Vr h w * Z.Gr h) i = 0 :=
  (((isDm_G0 h Z).mul (K2z.Vr h)).mul (isDm_G0 h Z)).tr i

theorem Hr_Z : P.Hr h = Z.Hr h + P.ca ν * Vr h w := by
  have h1 : Z.ca ν = 0 := by
    have h0 : Z.toPar.ca = 0 := D4.KOp.ext' (fun i p => by simp [D4.Par.ca, D4.KOp.cc])
      (fun i p q => by simp [D4.Par.ca, D4.KOp.cc]) fun i p q => by simp [D4.Par.ca, D4.KOp.cc]
    rw [Par.ca, h0, KOp.di_zero]
  have h2 : Z.ce ν = P.ce ν := rfl
  rw [Par.Hr, Par.Hr, h1, h2, zero_mul]
  abel

/-- `G₀ - G = a G₀VG` -/
theorem res1 : P.Gr h = Z.Gr h - P.ca ν * (Z.Gr h * Vr h w * P.Gr h) := by
  have h1 : Z.Gr h * (P.Hr h * P.Gr h) = Z.Gr h := by rw [P.Hr_mul_Gr, mul_one]
  rw [Hr_Z h P Z, add_mul, mul_add, ← mul_assoc, Z.Gr_mul_Hr, one_mul] at h1
  have h2 : Z.Gr h * (P.ca ν * Vr h w * P.Gr h) = P.ca ν * (Z.Gr h * Vr h w * P.Gr h) := by
    simp only [← mul_assoc]; rw [P.ca_comm (Z.Gr h)]
  rw [h2] at h1
  exact eq_sub_of_add_eq h1

/-- `G₀ - G = a GVG₀` -/
theorem res2 : P.Gr h = Z.Gr h - P.ca ν * (P.Gr h * Vr h w * Z.Gr h) := by
  have h1 : P.Gr h * (P.Hr h * Z.Gr h) = Z.Gr h := by rw [← mul_assoc, P.Gr_mul_Hr, one_mul]
  rw [Hr_Z h P Z, add_mul, mul_add, Z.Hr_mul_Gr, mul_one] at h1
  have h2 : P.Gr h * (P.ca ν * Vr h w * Z.Gr h) = P.ca ν * (P.Gr h * Vr h w * Z.Gr h) := by
    simp only [← mul_assoc]; rw [P.ca_comm (P.Gr h)]
  rw [h2] at h1
  exact eq_sub_of_add_eq h1

theorem ca_left (A B : KOp ν w) : A * (P.ca ν * B) = P.ca ν * (A * B) := by
  rw [← mul_assoc, ← P.ca_comm, mul_assoc]

theorem tr_ca (A : KOp ν w) (i : J) : KOp.tr (P.ca ν * A) i = α i * KOp.tr A i := KOp.tr_cc A i

/-- `tr G = -a tr G₀VG` -/
theorem tr_G (i : J) : KOp.tr (P.Gr h) i = -(α i * KOp.tr (Z.Gr h * Vr h w * P.Gr h) i) := by
  have t1 : KOp.Tc (Z.Gr h) := (Z.W_Gr h).tc (by norm_num)
  have t2 : KOp.Tc (P.ca ν * (Z.Gr h * Vr h w * P.Gr h)) :=
    ((P.W_ca.mul (((Z.W_Gr h).mul (W_Vr h)).mul (P.W_Gr h))).tc (by norm_num))
  conv_lhs => rw [res1 h P Z]
  rw [KOp.tr_sub t1 t2, tr_G0, tr_ca, zero_sub]

/-- `tr GVG = -a tr G₀VG₀VG - a tr G₀VGVG` -/
theorem tr_GVG (i : J) : KOp.tr (P.Gr h * Vr h w * P.Gr h) i
    = -(α i * (KOp.tr (Z.Gr h * Vr h w * (Z.Gr h * Vr h w * P.Gr h)) i
      + KOp.tr (Z.Gr h * Vr h w * P.Gr h * Vr h w * P.Gr h) i)) := by
  have hZ := Z.W_Gr h
  have hP := P.W_Gr h
  have hV : KOp.W 2 (Vr h w) := W_Vr h
  have e1 : P.Gr h * Vr h w * P.Gr h = Z.Gr h * Vr h w * Z.Gr h
      - P.ca ν * (Z.Gr h * Vr h w * (Z.Gr h * Vr h w * P.Gr h))
      - P.ca ν * (Z.Gr h * Vr h w * P.Gr h * Vr h w * P.Gr h) := by
    have e2 : Z.Gr h * Vr h w * P.Gr h = Z.Gr h * Vr h w * Z.Gr h
        - P.ca ν * (Z.Gr h * Vr h w * (Z.Gr h * Vr h w * P.Gr h)) := by
      conv_lhs => rw [res1 h P Z]
      rw [mul_sub, ca_left]
    rw [← e2]
    conv_lhs => rw [res1 h P Z]
    rw [sub_mul, sub_mul]
    congr 1
    · conv_rhs => rw [res1 h P Z]
    · rw [← res1 h P Z]; simp only [mul_assoc]
  have t0 : KOp.Tc (Z.Gr h * Vr h w * Z.Gr h) := ((hZ.mul hV).mul hZ).tc (by norm_num)
  have t1 : KOp.Tc (P.ca ν * (Z.Gr h * Vr h w * (Z.Gr h * Vr h w * P.Gr h))) :=
    (P.W_ca.mul ((hZ.mul hV).mul ((hZ.mul hV).mul hP))).tc (by norm_num)
  have t2 : KOp.Tc (P.ca ν * (Z.Gr h * Vr h w * P.Gr h * Vr h w * P.Gr h)) :=
    (P.W_ca.mul ((((hZ.mul hV).mul hP).mul hV).mul hP)).tc (by norm_num)
  rw [e1, KOp.tr_sub (t0.sub t1) t2, KOp.tr_sub t0 t1, tr_G0VG0, tr_ca, tr_ca]
  ring

/-- `tr G = a² tr G₀VG₀VG₀ - a³ tr G₀VG₀VG₀VG` -/
theorem tr_G3 (i : J) : KOp.tr (P.Gr h) i = α i ^ 2 * KOp.tr (Z.vw h [false, true, false, true, false]) i
    - α i ^ 3 * KOp.tr (Z.Gr h * Vr h w * (Z.Gr h * Vr h w) * (Z.Gr h * Vr h w) * P.Gr h) i := by
  have hZ := Z.W_Gr h
  have hP := P.W_Gr h
  have hV : KOp.W 2 (Vr h w) := W_Vr h
  have e1 : Z.Gr h * Vr h w * P.Gr h = Z.Gr h * Vr h w * Z.Gr h
      - P.ca ν * (Z.vw h [false, true, false, true, false]
        - P.ca ν * (Z.Gr h * Vr h w * (Z.Gr h * Vr h w) * (Z.Gr h * Vr h w) * P.Gr h)) := by
    have e2 : Z.vw h [false, true, false, true, false]
        - P.ca ν * (Z.Gr h * Vr h w * (Z.Gr h * Vr h w) * (Z.Gr h * Vr h w) * P.Gr h)
        = Z.Gr h * Vr h w * (Z.Gr h * Vr h w * P.Gr h) := by
      conv_rhs => rw [res1 h P Z]
      simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one, mul_sub, ca_left, mul_assoc]
    rw [e2]
    conv_lhs => rw [res1 h P Z]
    rw [mul_sub, ca_left]
  have t0 : KOp.Tc (Z.Gr h * Vr h w * Z.Gr h) := ((hZ.mul hV).mul hZ).tc (by norm_num)
  have t1 : KOp.Tc (Z.vw h [false, true, false, true, false]) := Z.tc_vw h (by simp [ng, nv])
  have w2 : KOp.W (-2) (Z.Gr h * Vr h w * (Z.Gr h * Vr h w) * (Z.Gr h * Vr h w) * P.Gr h) :=
    ((((hZ.mul hV).mul (hZ.mul hV)).mul (hZ.mul hV)).mul hP).mono (by norm_num)
  have w1 : KOp.W (-2) (Z.vw h [false, true, false, true, false]) :=
    ((Z.vw_cls h [false, true, false, true, false]).1).mono (by simp [ng, nv])
  have t2 : KOp.Tc (P.ca ν * (Z.Gr h * Vr h w * (Z.Gr h * Vr h w) * (Z.Gr h * Vr h w) * P.Gr h)) :=
    (P.W_ca.mul w2).tc (by norm_num)
  have t3 : KOp.Tc (P.ca ν * (Z.vw h [false, true, false, true, false]
      - P.ca ν * (Z.Gr h * Vr h w * (Z.Gr h * Vr h w) * (Z.Gr h * Vr h w) * P.Gr h))) :=
    (P.W_ca.mul (w1.sub ((P.W_ca.mul w2).mono (by norm_num)))).tc (by norm_num)
  rw [tr_G h P Z, e1, KOp.tr_sub t0 t3, tr_G0VG0, tr_ca, KOp.tr_sub t1 t2, tr_ca]
  ring

end

/-! ### Uniform bounds -/

/-- parameters `0 ≤ a ≤ A`, `E ≥ E₀` -/
abbrev Je (A E₀ : ℝ) := {z : ℝ × ℝ // 0 ≤ z.1 ∧ z.1 ≤ A ∧ E₀ ≤ z.2}

/-- the weight `ℓ = √(E/E₀)` -/
def we (A : ℝ) {E₀ : ℝ} (h0 : 0 < E₀) : Wt (Je A E₀) :=
  ⟨fun z => √(z.1.2 / E₀), fun z => Real.one_le_sqrt.mpr ((one_le_div h0).mpr z.2.2.2)⟩

section
variable {A E₀ : ℝ} (hA : 0 ≤ A) (h0 : 0 < E₀)

theorem we_sq (z : Je A E₀) : (we A h0).l z ^ 2 = z.1.2 / E₀ :=
  Real.sq_sqrt (div_nonneg (h0.le.trans z.2.2.2) h0.le)

include hA

theorem par_e : Par (we A h0) (fun z => z.1.1) (fun z => z.1.2) :=
  ⟨⟨fun z => z.2.1, ⟨A, hA, fun z => z.2.2.1⟩,
    ⟨E₀, h0, fun z => by rw [we_sq h0]; exact (mul_div_cancel₀ _ h0.ne').le⟩,
    ⟨E₀, h0.le, fun z => by rw [we_sq h0]; exact (mul_div_cancel₀ _ h0.ne').ge⟩⟩⟩

omit hA in
theorem par_z : Par (we A h0) (fun _ => 0) (fun z => z.1.2) :=
  ⟨⟨fun z => le_rfl, ⟨0, le_rfl, fun z => le_rfl⟩,
    ⟨E₀, h0, fun z => by rw [we_sq h0]; exact (mul_div_cancel₀ _ h0.ne').le⟩,
    ⟨E₀, h0.le, fun z => by rw [we_sq h0]; exact (mul_div_cancel₀ _ h0.ne').ge⟩⟩⟩

include h0

/-- traces of words are bounded -/
theorem vt_bdd {F : List Bool} (hF : (3 ≤ ng F ∧ 2 ≤ nv F) ∨ (nv F : ℤ) < ng F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a E, 0 ≤ a → a ≤ A → E₀ ≤ E → |(vt h a E F).re| ≤ C := by
  obtain ⟨C, hC, h1⟩ := KOp.tr_bdd ((par_e hA h0).tc_vw h hF)
  refine ⟨C, hC, fun a E ha haA hE => ?_⟩
  have h2 := h1 ⟨(a, E), ha, haA, hE⟩
  rw [Par.tr_vw] at h2
  exact (Complex.abs_re_le_norm _).trans h2

theorem tA_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ a E, 0 ≤ a → a ≤ A → E₀ ≤ E → |tA h a E| ≤ C * a := by
  have P := par_e hA h0
  have Z := par_z (A := A) h0
  obtain ⟨C, hC, h1⟩ := KOp.tr_bdd ((((Z.W_Gr h).mul (W_Vr h)).mul (P.W_Gr h)).tc (by norm_num))
  refine ⟨C, hC, fun a E ha haA hE => ?_⟩
  have h2 := tr_G h P Z ⟨(a, E), ha, haA, hE⟩
  have h3 := P.tr_vw h [false] ⟨(a, E), ha, haA, hE⟩
  simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at h3
  rw [h3] at h2
  rw [tA, h2]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (h1 _) ha

theorem tB_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ a E, 0 ≤ a → a ≤ A → E₀ ≤ E → |tB h a E| ≤ C * a := by
  have P := par_e hA h0
  have Z := par_z (A := A) h0
  have hZ := Z.W_Gr h
  have hP := P.W_Gr h
  have hV : KOp.W 2 (Vr h (we A h0)) := W_Vr h
  obtain ⟨C, hC, h1⟩ := KOp.tr_bdd (((hZ.mul hV).mul ((hZ.mul hV).mul hP)).tc (by norm_num))
  obtain ⟨D, hD, h2⟩ := KOp.tr_bdd (((((hZ.mul hV).mul hP).mul hV).mul hP).tc (by norm_num))
  refine ⟨C + D, by positivity, fun a E ha haA hE => ?_⟩
  have h3 := tr_GVG h P Z ⟨(a, E), ha, haA, hE⟩
  have h4 := P.tr_vw h [false, true, false] ⟨(a, E), ha, haA, hE⟩
  simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at h4
  rw [mul_assoc, h4] at h3
  rw [tB, h3]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (h1 _) (h2 _))) ha

theorem tW_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ a E, 0 ≤ a → a ≤ A → E₀ ≤ E → |tW h a E| ≤ C / E := by
  have P := par_e hA h0
  have h1 : KOp.Pn (-6) (P.vw h [false, true, false, true, false, true]) :=
    ((P.vw_cls h [false, true, false, true, false, true]).2.2 (by simp [nv])).mono (by simp [ng])
  obtain ⟨C, hC, h2⟩ := h1.tr_bound (by norm_num)
  refine ⟨C * E₀, by positivity, fun a E ha haA hE => ?_⟩
  have h3 := h2 ⟨(a, E), ha, haA, hE⟩
  rw [Par.tr_vw] at h3
  refine (Complex.abs_re_le_norm _).trans (h3.trans (le_of_eq ?_))
  have h4 : (we A h0).l ⟨(a, E), ha, haA, hE⟩ ^ (-6 + 4 : ℤ) = E₀ / E := by
    have h5 : (we A h0).l ⟨(a, E), ha, haA, hE⟩ ^ (-6 + 4 : ℤ)
        = ((we A h0).l ⟨(a, E), ha, haA, hE⟩ ^ 2)⁻¹ := by
      rw [show (-6 + 4 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [h5, we_sq h0, inv_div]
  rw [h4]; ring

/-- `tr G = a² tr G₀VG₀VG₀ + O(E⁻²)` -/
theorem tA_high : ∃ C : ℝ, 0 ≤ C ∧ ∀ a E, 0 ≤ a → a ≤ A → E₀ ≤ E →
    |tA h a E - a ^ 2 * tU h 0 E| ≤ C / E ^ 2 := by
  have P := par_e hA h0
  have Z := par_z (A := A) h0
  have hZV : KOp.Kn (-2) (Z.Gr h * Vr h (we A h0)) :=
    ((Z.W_Gr h).mul_Kn (kn_Vr h)).mono (by norm_num)
  have h1 : KOp.Pn (-8) (Z.Gr h * Vr h (we A h0) * (Z.Gr h * Vr h (we A h0))
      * (Z.Gr h * Vr h (we A h0)) * P.Gr h) :=
    (((hZV.mul hZV).kn.mul hZV).mul_W (P.W_Gr h)).mono (by norm_num)
  obtain ⟨C, hC, h2⟩ := h1.tr_bound (by norm_num)
  refine ⟨A ^ 3 * (C * E₀ ^ 2), by positivity, fun a E ha haA hE => ?_⟩
  have hEp := h0.trans_le hE
  have h3 := tr_G3 h P Z ⟨(a, E), ha, haA, hE⟩
  have h4 := P.tr_vw h [false] ⟨(a, E), ha, haA, hE⟩
  simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at h4
  rw [h4, Z.tr_vw] at h3
  have h5 : tA h a E - a ^ 2 * tU h 0 E = (vt h a E [false]
      - ((a ^ 2 : ℝ) : ℂ) * vt h 0 E [false, true, false, true, false]).re := by
    rw [Complex.sub_re, Complex.re_ofReal_mul]; rfl
  rw [h5, h3]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h6 : (we A h0).l ⟨(a, E), ha, haA, hE⟩ ^ (-8 + 4 : ℤ) = E₀ ^ 2 / E ^ 2 := by
    have h7 : (we A h0).l ⟨(a, E), ha, haA, hE⟩ ^ (-8 + 4 : ℤ)
        = (((we A h0).l ⟨(a, E), ha, haA, hE⟩ ^ 2) ^ 2)⁻¹ := by
      rw [show (-8 + 4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← pow_mul]
    rw [h7, we_sq h0, div_pow, inv_div]
  have h7 := h2 ⟨(a, E), ha, haA, hE⟩
  rw [h6] at h7
  push_cast
  rw [show ∀ x y : ℂ, x - y - x = -y from fun x y => by ring, norm_neg, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  calc _ ≤ A ^ 3 * (C * (E₀ ^ 2 / E ^ 2)) := by gcongr
    _ = _ := by ring

end

/-! ### Two squares -/

section
variable {a E : ℝ} (ha : 0 ≤ a) (hE : 0 < E)
include ha hE

/-- `G₀VG = GVG₀` -/
theorem res_symm : (pt le_rfl hE).Gr h * Vr h w1 * (pt ha hE).Gr h
    = (pt ha hE).Gr h * Vr h w1 * (pt le_rfl hE).Gr h := by
  rcases ha.eq_or_lt with rfl | h1
  · rfl
  have h2 := res1 h (pt ha hE) (pt le_rfl hE)
  have h3 := res2 h (pt ha hE) (pt le_rfl hE)
  have h4 := h2.symm.trans h3
  rw [sub_right_inj, ca_mul ha hE, ca_mul ha hE] at h4
  exact smul_right_injective _ (by exact_mod_cast h1.ne' : (a : ℂ) ≠ 0) h4

/-- `0 ≤ tr G` -/
theorem tA_nn : 0 ≤ tA h a E := by
  have P := pt ha hE
  have Z := pt (α := 0) le_rfl hE
  have h1 : KOp.Kn (-2) (Z.Gr h * Vr h w1) := ((Z.W_Gr h).mul_Kn (kn_Vr h)).mono (by norm_num)
  have h2 := pos01 h ha hE h1 le_rfl
  have h3 : star (Z.Gr h * Vr h w1) = Vr h w1 * Z.Gr h := by rw [star_mul, star_Vr, Z.star_Gr]
  have h4 : tA h a E = a ^ 2 * (KOp.tr (Z.Gr h * Vr h w1 * P.Gr h * star (Z.Gr h * Vr h w1)) ()).re := by
    have e1 := P.tr_vw h [false] ()
    simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at e1
    have e2 : Z.Gr h * Vr h w1 * P.Gr h = Z.Gr h * Vr h w1 * Z.Gr h
        - P.ca ν * (Z.Gr h * Vr h w1 * (P.Gr h * Vr h w1 * Z.Gr h)) := by
      conv_lhs => rw [res2 h P Z]
      rw [mul_sub, ca_left]
    have t0 : KOp.Tc (Z.Gr h * Vr h w1 * Z.Gr h) :=
      (((Z.W_Gr h).mul (W_Vr h)).mul (Z.W_Gr h)).tc (by norm_num)
    have t1 : KOp.Tc (P.ca ν * (Z.Gr h * Vr h w1 * (P.Gr h * Vr h w1 * Z.Gr h))) :=
      (P.W_ca.mul (((Z.W_Gr h).mul (W_Vr h)).mul
        (((P.W_Gr h).mul (W_Vr h)).mul (Z.W_Gr h)))).tc (by norm_num)
    have e3 := tr_G h P Z ()
    rw [e1, e2, KOp.tr_sub t0 t1, tr_G0VG0, tr_ca] at e3
    rw [tA, e3, h3]
    have e4 : ∀ x : ℂ, -((a : ℂ) * (0 - a * x)) = ((a ^ 2 : ℝ) : ℂ) * x := fun x => by push_cast; ring
    rw [e4, Complex.re_ofReal_mul]
    simp only [mul_assoc]
  rw [h4]
  exact mul_nonneg (sq_nonneg a) h2

/-- `tr G ≤ a² tr G₀VG₀VG₀` -/
theorem tA_le : tA h a E ≤ a ^ 2 * tU h 0 E := by
  have P := pt ha hE
  have Z := pt (α := 0) le_rfl hE
  set S := Z.Gr h * Vr h w1 * P.Gr h with hS
  have hS' : S = P.Gr h * Vr h w1 * Z.Gr h := res_symm h ha hE
  have kS : KOp.Kn (-4) S := (((Z.W_Gr h).mul_Kn (kn_Vr h)).mul_W (P.W_Gr h)).mono (by norm_num)
  have sS : star S = S := by
    conv_rhs => rw [hS']
    rw [hS, star_mul, star_mul, star_Vr, Z.star_Gr, P.star_Gr, mul_assoc]
  -- the two squares
  have q1 : S * Vr h w1 * S = (S * Mr h w1) * star (S * Mr h w1) := by
    rw [(sm_Vr h).mid (fun a b => (kS a b).1) (fun a b => (kS a b).1), ← Mr_sq h, star_mul, star_Mr, sS]
    simp only [mul_assoc]
  have q2 : S * Vr h w1 * Z.Gr h * Vr h w1 * S = (S * Vr h w1) * Z.Gr h * star (S * Vr h w1) := by
    rw [star_mul, star_Vr, sS]; simp only [mul_assoc]
  have kSV : KOp.Kn (-4) (S * Vr h w1) := ((kS.mul (kn_Vr h)).kn).mono (by norm_num)
  have kSM : KOp.Kn (-4) (S * Mr h w1) := ((kS.mul (kn_Mr h)).kn).mono (by norm_num)
  have p1 : 0 ≤ (KOp.tr (S * Vr h w1 * S) ()).re := by
    rw [q1]; exact KOp.tr_mul_star_nonneg kSM (by norm_num)
  have p2 : 0 ≤ (KOp.tr (S * Vr h w1 * Z.Gr h * Vr h w1 * S) ()).re := by
    rw [q2]; exact pos01 h (α := 0) le_rfl hE kSV (by norm_num)
  -- the remainder is their sum
  have e1 : Z.Gr h * Vr h w1 * Z.Gr h = S + (a : ℂ) • (Z.Gr h * Vr h w1 * S) := by
    have h1 : Z.Gr h = P.Gr h + (a : ℂ) • S := by
      have := res1 h P Z
      rw [ca_mul ha hE] at this
      exact (eq_sub_iff_add_eq.mp this).symm
    calc Z.Gr h * Vr h w1 * Z.Gr h = Z.Gr h * Vr h w1 * (P.Gr h + (a : ℂ) • S) := by rw [← h1]
      _ = _ := by rw [mul_add, mul_smul_comm]
  have e2 : star (Z.Gr h * Vr h w1 * (Z.Gr h * Vr h w1) * (Z.Gr h * Vr h w1) * P.Gr h)
      = S * Vr h w1 * S + (a : ℂ) • (S * Vr h w1 * Z.Gr h * Vr h w1 * S) := by
    have h1 : star (Z.Gr h * Vr h w1 * (Z.Gr h * Vr h w1) * (Z.Gr h * Vr h w1) * P.Gr h)
        = S * Vr h w1 * (Z.Gr h * Vr h w1 * Z.Gr h) := by
      rw [hS']
      simp only [star_mul, star_Vr, Z.star_Gr, P.star_Gr, mul_assoc]
    rw [h1, e1, mul_add, mul_smul_comm]
    simp only [mul_assoc]
  have t1 : KOp.Tc (S * Vr h w1 * S) := ((kS.mul (kn_Vr h)).kn.mul kS).tc (by norm_num)
  have t2 : KOp.Tc (S * Vr h w1 * Z.Gr h * Vr h w1 * S) :=
    ((((kSV.mul_W (Z.W_Gr h)).mul (kn_Vr h)).kn.mul kS).mono (t := -5) (by norm_num)).tc le_rfl
  have p3 : 0 ≤ (KOp.tr (Z.Gr h * Vr h w1 * (Z.Gr h * Vr h w1) * (Z.Gr h * Vr h w1) * P.Gr h) ()).re := by
    rw [← Complex.conj_re, ← KOp.tr_star, e2, KOp.tr_add t1 (t2.smul _), KOp.tr_smul, Complex.add_re,
      Complex.re_ofReal_mul]
    exact add_nonneg p1 (mul_nonneg ha p2)
  have h3 := tr_G3 h P Z ()
  have h4 := P.tr_vw h [false] ()
  simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at h4
  rw [h4, Z.tr_vw] at h3
  have h5 := congrArg Complex.re h3
  have e5 : ∀ (n : ℕ) (x : ℂ), ((a : ℂ) ^ n * x).re = a ^ n * x.re := fun n x => by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [Complex.sub_re, e5, e5] at h5
  have h6 : tA h a E = a ^ 2 * tU h 0 E - a ^ 3 * _ := h5
  rw [h6]
  have := mul_nonneg (pow_nonneg ha 3) p3
  linarith

end

end

end BeatLieb.D4.Nd
