module

public import BeatLieb.D4.KTr
public import BeatLieb.D4.Fou

/-!
# Parameters, multiplications and derivatives in the ring

`Mr` is the multiplication by a test function without a first order part, `Vr` the multiplication by
the potential, whose kernel counts as first order.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `V = φ²` is a real test function -/
theorem rtV {φ : E4 → ℂ} (h : RT φ) : RT (VV φ) := ⟨h.scV, h.realV⟩

/-! ### Parameters -/

variable {J : Type} {w : Wt J}

/-- admissible parameters: `0 ≤ α ≤ A` and `e ≍ ℓ²` -/
structure Par (w : Wt J) (α e : J → ℝ) : Prop where
  nn : ∀ i, 0 ≤ α i
  le : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, α i ≤ A
  lo : ∃ c : ℝ, 0 < c ∧ ∀ i, c * w.l i ^ 2 ≤ e i
  hi : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, e i ≤ C * w.l i ^ 2

namespace Par
variable {α e : J → ℝ} (P : Par w α e)
include P

theorem pos (i : J) : 0 < e i := by
  obtain ⟨c, hc, h⟩ := P.lo
  have := w.l_pos i
  exact (by positivity : 0 < c * w.l i ^ 2).trans_le (h i)

theorem pos_le : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ e i := by
  obtain ⟨c, hc, h⟩ := P.lo
  refine ⟨c, hc, fun i => le_trans ?_ (h i)⟩
  exact le_mul_of_one_le_right hc.le (one_le_pow₀ (w.one_le i))

/-- `g₀` has order `-2` -/
theorem od_gs : w.OD (-2) fun i p => gs (e i) p := by
  obtain ⟨c, hc, h⟩ := P.lo
  refine ⟨2 / c + 1, by positivity, fun i p => ?_⟩
  have h0 := P.pos i
  have hl := w.l_pos i
  have hd : 0 < (2 * π * ‖p‖) ^ 2 + e i := by positivity
  change ‖gs (e i) p‖ ≤ _
  rw [gs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), zpow_neg,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hd (w.zpow_pos 2 i p), one_mul]
  have h1 : w.lam i p ^ (2 : ℤ) = (w.l i + ‖p‖) ^ 2 := by unfold Wt.lam; norm_cast
  rw [h1]
  have h2 : w.l i ^ 2 ≤ e i / c := by rw [le_div_iff₀ hc, mul_comm]; exact h i
  have h3 : 2 * ‖p‖ ^ 2 ≤ (2 * π * ‖p‖) ^ 2 := by
    have : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
    have h4 : (1 : ℝ) ≤ π ^ 2 := one_le_pow₀ this
    have h5 := sq_nonneg ‖p‖
    calc 2 * ‖p‖ ^ 2 ≤ 4 * π ^ 2 * ‖p‖ ^ 2 := by nlinarith
      _ = _ := by ring
  have h4 : (w.l i + ‖p‖) ^ 2 ≤ 2 * w.l i ^ 2 + 2 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg (w.l i - ‖p‖)]
  have h5 : 0 ≤ 2 / c * (2 * π * ‖p‖) ^ 2 := by positivity
  calc (w.l i + ‖p‖) ^ 2 ≤ 2 * (e i / c) + (2 * π * ‖p‖) ^ 2 := by linarith
    _ = 2 / c * e i + (2 * π * ‖p‖) ^ 2 := by ring
    _ ≤ (2 / c + 1) * ((2 * π * ‖p‖) ^ 2 + e i) := by nlinarith

theorem gs_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ i p, (1 + ‖p‖) * ‖gs (e i) p‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := P.od_gs
  refine ⟨C, hC, fun i p => ?_⟩
  have h1 : 1 + ‖p‖ ≤ w.lam i p := by have := w.one_le i; unfold Wt.lam; linarith
  have h2 := w.lam_pos i p
  have h3 := w.one_le_lam i p
  calc (1 + ‖p‖) * ‖gs (e i) p‖ ≤ w.lam i p * (C * w.lam i p ^ (-2 : ℤ)) := by
        have := h i p; gcongr
    _ = C * (w.lam i p)⁻¹ := by
        rw [zpow_neg]
        have : w.lam i p ^ (2 : ℤ) = w.lam i p * w.lam i p := by rw [zpow_two]
        rw [this]; field_simp
    _ ≤ C := mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ h3)

theorem od_α : w.OD 0 fun i _ => ((α i : ℝ) : ℂ) := by
  obtain ⟨A, hA, h⟩ := P.le
  refine KOp.OD_bdd (C := A) fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nn i)]; exact h i

theorem od_e : w.OD 2 fun i _ => ((e i : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := P.hi
  refine ⟨C, hC, fun i p => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.pos i)]
  refine (h i).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h1 : w.lam i p ^ (2 : ℤ) = w.lam i p ^ 2 := by norm_cast
  rw [h1]
  exact pow_le_pow_left₀ (w.l_pos i).le (w.l_le_lam i p) 2

end Par

/-! ### The elements of the ring -/

/-- multiplication by a real test function `f`: the kernel `f̂(p-q)`, without first order part -/
def Mr (w : Wt J) {f : E4 → ℂ} (hf : RT f) : KOp w :=
  ⟨fun _ => ⟨fun _ => 0, fun p q => ft hf (p - q), fun _ _ => 0⟩, fun _ => stronglyMeasurable_const,
    fun _ => ((continuous_ft hf).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable,
    fun _ => stronglyMeasurable_const,
    0, Wt.OD.zero 0, fun N => by
      obtain ⟨C, hC, h⟩ := ft_decay hf N
      exact ⟨C, hC, fun i p q => by rw [zpow_zero, mul_one]; exact h _⟩⟩

/-- multiplication by the potential: the kernel `f̂(p-q)` counts as first order -/
def Vr (w : Wt J) {f : E4 → ℂ} (hf : RT f) : KOp w :=
  ⟨fun _ => ⟨fun _ => 0, fun p q => ft hf (p - q), fun p q => ft hf (p - q)⟩,
    fun _ => stronglyMeasurable_const,
    fun _ => ((continuous_ft hf).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable,
    fun _ => ((continuous_ft hf).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable,
    0, Wt.OD.zero 0, fun N => by
      obtain ⟨C, hC, h⟩ := ft_decay hf N
      exact ⟨C, hC, fun i p q => by rw [zpow_zero, mul_one]; exact h _⟩⟩

section Mr
variable {f g : E4 → ℂ} (hf : RT f)

@[simp] theorem Mr_D (i : J) (p : E4) : ((Mr w hf).a i).D p = 0 := rfl
@[simp] theorem Mr_k (i : J) (p q : E4) : ((Mr w hf).a i).k p q = ft hf (p - q) := rfl
@[simp] theorem Mr_k1 (i : J) (p q : E4) : ((Mr w hf).a i).k1 p q = 0 := rfl
@[simp] theorem Vr_D (i : J) (p : E4) : ((Vr w hf).a i).D p = 0 := rfl
@[simp] theorem Vr_k (i : J) (p q : E4) : ((Vr w hf).a i).k p q = ft hf (p - q) := rfl
@[simp] theorem Vr_k1 (i : J) (p q : E4) : ((Vr w hf).a i).k1 p q = ft hf (p - q) := rfl

theorem kn_Mr : KOp.Kn 0 (Mr w hf) := ⟨fun _ _ => rfl, fun N => by
  obtain ⟨C, hC, h⟩ := ft_decay hf N
  exact ⟨C, hC, fun i p q => by rw [zpow_zero, mul_one]; exact h _⟩⟩

theorem pn_Mr : KOp.Pn 0 (Mr w hf) := ⟨kn_Mr hf, fun _ _ _ => rfl⟩

theorem kn_Vr : KOp.Kn 0 (Vr w hf) := ⟨fun _ _ => rfl, (kn_Mr (w := w) hf).2⟩

theorem W_Vr : KOp.W 2 (Vr w hf) :=
  ⟨(kn_Vr hf).od _, (kn_Vr (w := w) hf).2, KOp.OK_zero' fun i p q => by simp [KOp.k2]⟩

theorem star_Mr : star (Mr w hf) = Mr w hf :=
  KOp.ext' (fun i p => by simp) (fun i p q => by simp [conj_ft_sub]) fun i p q => by simp

theorem star_Vr : star (Vr w hf) = Vr w hf :=
  KOp.ext' (fun i p => by simp) (fun i p q => by simp [conj_ft_sub])
    fun i p q => by simp [conj_ft_sub]

end Mr

theorem norm_coord_le (p : E4) (j : Fin 4) : ‖p j‖ ≤ ‖p‖ :=
  EuclideanSpace.norm_eq p ▸ PiLp.norm_apply_le p j

theorem od_dj (j : Fin 4) : w.OD 1 fun _ p => 2 * π * I * (p j : ℂ) := by
  refine ⟨2 * π, by positivity, fun i p => ?_⟩
  have h1 : ‖(2 * π * I * (p j : ℂ) : ℂ)‖ = 2 * π * ‖p j‖ := by
    simp [abs_of_pos pi_pos]
  rw [h1, zpow_one]
  exact mul_le_mul_of_nonneg_left ((norm_coord_le p j).trans (w.norm_le_lam i p)) (by positivity)

/-- `∂ⱼ` -/
def dj (w : Wt J) (j : Fin 4) : KOp w :=
  KOp.dg (fun _ p => 2 * π * I * (p j : ℂ))
    (fun _ => (Continuous.mul continuous_const (Complex.continuous_ofReal.comp
      (by fun_prop))).stronglyMeasurable) ⟨1, od_dj j⟩

theorem W_dj (j : Fin 4) : KOp.W 1 (dj w j) := KOp.W.dg (od_dj j)

theorem isD_dj (j : Fin 4) : KOp.IsD (dj w j) := fun _ _ _ => ⟨rfl, rfl⟩

theorem star_dj (j : Fin 4) : star (dj w j) = -dj w j :=
  KOp.ext' (fun i p => by
    simp only [dj, KOp.star_D, KOp.neg_D, KOp.dg_D, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring) (fun i p q => by simp [dj]) fun i p q => by simp [dj]

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

/-- the coupling as a central element -/
def ca : KOp w := KOp.cc (fun i => ((α i : ℝ) : ℂ)) ⟨0, P.od_α⟩
/-- the energy as a central element -/
def ce : KOp w := KOp.cc (fun i => ((e i : ℝ) : ℂ)) ⟨2, P.od_e⟩

theorem ca_comm (A : KOp w) : P.ca * A = A * P.ca := KOp.cc_comm A
theorem ce_comm (A : KOp w) : P.ce * A = A * P.ce := KOp.cc_comm A

theorem W_ca : KOp.W 0 P.ca := KOp.W.cc P.od_α
theorem W_ce : KOp.W 2 P.ce := KOp.W.cc P.od_e

theorem sum_dj_D (i : J) (p : E4) :
    ((∑ j, dj w j * dj w j).a i).D p = -(((2 * π * ‖p‖) ^ 2 : ℝ) : ℂ) := by
  rw [Fin.sum_univ_four, mul_pow, norm_sq_E4]
  simp only [KOp.add_D, KOp.mul_D, dj, KOp.dg_D]
  push_cast
  linear_combination (4 * π ^ 2 * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 + (p 3 : ℂ) ^ 2))
    * Complex.I_sq

theorem isD_sum_dj : KOp.IsD (∑ j, dj w j * dj w j) := by
  rw [Fin.sum_univ_four]
  exact ((((isD_dj 0).mul (isD_dj 0)).add ((isD_dj 1).mul (isD_dj 1))).add
    ((isD_dj 2).mul (isD_dj 2))).add ((isD_dj 3).mul (isD_dj 3))

theorem star_ca : star P.ca = P.ca :=
  KOp.ext' (fun i p => by simp [ca, KOp.cc]) (fun i p q => by simp [ca, KOp.cc])
    fun i p q => by simp [ca, KOp.cc]

theorem star_ce : star P.ce = P.ce :=
  KOp.ext' (fun i p => by simp [ce, KOp.cc]) (fun i p q => by simp [ce, KOp.cc])
    fun i p q => by simp [ce, KOp.cc]

end Par

end

end BeatLieb.D4
