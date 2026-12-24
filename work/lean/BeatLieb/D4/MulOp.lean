module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Multiplication operators on `L²(ℝ⁴; ℂ)`
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section

/-- `ℝ⁴` with the Euclidean norm -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)
/-- `L²(ℝ⁴; ℂ)` -/
abbrev L2 := Lp ℂ 2 (volume : Measure E4)

/-- bounded and continuous -/
structure BC (m : E4 → ℂ) : Prop where
  cont : Continuous m
  bdd : ∃ C : ℝ, ∀ x, ‖m x‖ ≤ C

namespace BC
variable {m n : E4 → ℂ}

theorem const (c : ℂ) : BC fun _ => c := ⟨continuous_const, ‖c‖, fun _ => le_rfl⟩

theorem add (hm : BC m) (hn : BC n) : BC fun x => m x + n x := by
  obtain ⟨C, hC⟩ := hm.bdd; obtain ⟨D, hD⟩ := hn.bdd
  exact ⟨hm.cont.add hn.cont, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem neg (hm : BC m) : BC fun x => -m x := by
  obtain ⟨C, hC⟩ := hm.bdd
  exact ⟨hm.cont.neg, C, fun x => by rw [norm_neg]; exact hC x⟩

theorem sub (hm : BC m) (hn : BC n) : BC fun x => m x - n x := by
  simpa only [sub_eq_add_neg] using hm.add hn.neg

theorem mul (hm : BC m) (hn : BC n) : BC fun x => m x * n x := by
  obtain ⟨C, hC⟩ := hm.bdd; obtain ⟨D, hD⟩ := hn.bdd
  refine ⟨hm.cont.mul hn.cont, C * D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem smul (c : ℂ) (hm : BC m) : BC fun x => c * m x := (const c).mul hm

theorem star' (hm : BC m) : BC fun x => conj (m x) := by
  obtain ⟨C, hC⟩ := hm.bdd
  exact ⟨Complex.continuous_conj.comp hm.cont, C, fun x => by rw [RCLike.norm_conj]; exact hC x⟩

theorem comp (hm : BC m) {f : E4 → E4} (hf : Continuous f) : BC fun x => m (f x) := by
  obtain ⟨C, hC⟩ := hm.bdd
  exact ⟨hm.cont.comp hf, C, fun x => hC _⟩

theorem memLp_top (hm : BC m) : MemLp m ∞ (volume : Measure E4) := by
  obtain ⟨C, hC⟩ := hm.bdd
  exact memLp_top_of_bound hm.cont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem memLp_mul (hm : BC m) {f : E4 → ℂ} (hf : MemLp f 2 (volume : Measure E4)) :
    MemLp (fun x => m x * f x) 2 (volume : Measure E4) := by
  have h : MemLp (m * f) 2 (volume : Measure E4) := MemLp.mul (p := ∞) (q := 2) hm.memLp_top hf
  exact h

end BC

/-- multiplication by a bounded continuous function, as a linear map -/
def mulLin (m : E4 → ℂ) (hm : BC m) : L2 →ₗ[ℂ] L2 where
  toFun f := (hm.memLp_mul (Lp.memLp f)).toLp
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(hm.memLp_mul (Lp.memLp (f + g))).coeFn_toLp, Lp.coeFn_add f g,
      (hm.memLp_mul (Lp.memLp f)).coeFn_toLp, (hm.memLp_mul (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add (hm.memLp_mul (Lp.memLp f)).toLp (hm.memLp_mul (Lp.memLp g)).toLp]
      with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h3, h4, h2, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(hm.memLp_mul (Lp.memLp (c • f))).coeFn_toLp, Lp.coeFn_smul c f,
      (hm.memLp_mul (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c (hm.memLp_mul (Lp.memLp f)).toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h3, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem mulLin_bound (m : E4 → ℂ) (hm : BC m) (C : ℝ) (hC : ∀ x, ‖m x‖ ≤ C) (f : L2) :
    ‖mulLin m hm f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(hm.memLp_mul (Lp.memLp f)).coeFn_toLp] with x h1
  change ‖(hm.memLp_mul (Lp.memLp f)).toLp _ x‖ ≤ _
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

open Classical in
/-- multiplication by `m` on `L²(ℝ⁴)` (for bounded continuous `m`; otherwise `0`) -/
def mulOp (m : E4 → ℂ) : L2 →L[ℂ] L2 :=
  if hm : BC m then (mulLin m hm).mkContinuous hm.bdd.choose
    (mulLin_bound m hm _ hm.bdd.choose_spec) else 0

section
variable {m n : E4 → ℂ}

theorem coeFn_mulOp (hm : BC m) (f : L2) : mulOp m f =ᵐ[volume] fun x => m x * f x := by
  rw [mulOp, dite_eq_left hm]
  exact (hm.memLp_mul (Lp.memLp f)).coeFn_toLp

theorem norm_mulOp_le (hm : BC m) {C : ℝ} (hC : ∀ x, ‖m x‖ ≤ C) : ‖mulOp m‖ ≤ C := by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun f => ?_
  rw [mulOp, dite_eq_left hm]
  exact mulLin_bound m hm C hC f

theorem mulOp_mul (hm : BC m) (hn : BC n) : mulOp m * mulOp n = mulOp fun x => m x * n x := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_mulOp hm (mulOp n f), coeFn_mulOp hn f, coeFn_mulOp (hm.mul hn) f]
    with x h1 h2 h3
  change mulOp m (mulOp n f) x = _
  rw [h1, h2, h3, mul_assoc]

theorem mulOp_add (hm : BC m) (hn : BC n) : mulOp m + mulOp n = mulOp fun x => m x + n x := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_mulOp hm f, coeFn_mulOp hn f, coeFn_mulOp (hm.add hn) f,
    Lp.coeFn_add (mulOp m f) (mulOp n f)] with x h1 h2 h3 h4
  change (mulOp m f + mulOp n f : L2) x = _
  rw [h4, Pi.add_apply, h1, h2, h3, add_mul]

theorem mulOp_sub (hm : BC m) (hn : BC n) : mulOp m - mulOp n = mulOp fun x => m x - n x := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_mulOp hm f, coeFn_mulOp hn f, coeFn_mulOp (hm.sub hn) f,
    Lp.coeFn_sub (mulOp m f) (mulOp n f)] with x h1 h2 h3 h4
  change (mulOp m f - mulOp n f : L2) x = _
  rw [h4, Pi.sub_apply, h1, h2, h3, sub_mul]

theorem mulOp_smul (c : ℂ) (hm : BC m) : c • mulOp m = mulOp fun x => c * m x := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_mulOp hm f, coeFn_mulOp (hm.smul c) f, Lp.coeFn_smul c (mulOp m f)]
    with x h1 h2 h3
  change (c • mulOp m f : L2) x = _
  rw [h3, Pi.smul_apply, h1, h2, smul_eq_mul, mul_assoc]

theorem mulOp_one : mulOp (fun _ => 1) = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_mulOp (BC.const 1) f] with x h1
  rw [h1, one_mul]; rfl

theorem star_mulOp (hm : BC m) : star (mulOp m) = mulOp fun x => conj (m x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp hm.star' f, coeFn_mulOp hm g] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

end

end

end BeatLieb.D4
