module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Hilbert–Schmidt operators, trace class operators and the trace

Mathlib has no trace class theory, so the few facts that are needed (Fact V of `proof.tex`) are proved
here from scratch, for bounded operators on a complex Hilbert space `H`.

* `hs A` is the squared Hilbert–Schmidt norm, `IsHS A` says that it is finite.
* `TC H` is the linear span of products of two Hilbert–Schmidt operators.
* `Tr` is a linear functional on *all* bounded operators which on `TC H` is the trace
  `∑ᵢ ⟪bᵢ, W bᵢ⟫` (in any Hilbert basis). Outside `TC H` its value has no meaning. All rules
  below other than linearity have the hypothesis `W ∈ TC H`.
-/

@[expose] public section

namespace BeatLieb

open scoped ENNReal ComplexConjugate
open Filter Topology

noncomputable section

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ## The Hilbert–Schmidt norm -/

/-- The squared Hilbert–Schmidt norm, computed in the Hilbert basis `b`. -/
def hsSq (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : ℝ≥0∞ := ∑' i, ‖A (b i)‖ₑ ^ 2

theorem inner_star_left (A : H →L[ℂ] H) (x y : H) : ⟪(star A) x, y⟫ = ⟪x, A y⟫ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem inner_star_right (A : H →L[ℂ] H) (x y : H) : ⟪x, (star A) y⟫ = ⟪A x, y⟫ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem hsSq_star (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (A : H →L[ℂ] H) :
    hsSq b A = hsSq c (star A) := by
  unfold hsSq
  calc ∑' i, ‖A (b i)‖ₑ ^ 2 = ∑' i, ∑' j, ‖⟪c j, A (b i)⟫‖ₑ ^ 2 := by
        simp_rw [c.tsum_eNorm_inner_sq]
    _ = ∑' j, ∑' i, ‖⟪c j, A (b i)⟫‖ₑ ^ 2 := tsum_comm
    _ = ∑' j, ∑' i, ‖⟪b i, (star A) (c j)⟫‖ₑ ^ 2 := by
        refine tsum_congr fun j => tsum_congr fun i => ?_
        rw [inner_star_right, ← inner_conj_symm (c j), RCLike.eNorm_conj]
    _ = ∑' j, ‖(star A) (c j)‖ₑ ^ 2 := by simp_rw [b.tsum_eNorm_inner_sq]

variable (H) in
/-- index set of a fixed Hilbert basis of `H` -/
def stdIdx : Set H := (exists_hilbertBasis ℂ H).choose

variable (H) in
/-- a fixed Hilbert basis of `H` -/
def stdB : HilbertBasis (stdIdx H) ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose

/-- The squared Hilbert–Schmidt norm. -/
def hs (A : H →L[ℂ] H) : ℝ≥0∞ := hsSq (stdB H) A

/-- It does not depend on the basis. -/
theorem hsSq_eq_hs (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : hsSq b A = hs A := by
  rw [hsSq_star b (stdB H), hs, hsSq_star (stdB H) (stdB H) (star A), star_star]

theorem hs_star (A : H →L[ℂ] H) : hs (star A) = hs A := by
  rw [hs, hs, ← hsSq_star (stdB H) (stdB H) A]

/-- `A` is a Hilbert–Schmidt operator. -/
def IsHS (A : H →L[ℂ] H) : Prop := hs A ≠ ∞

theorem hs_mul_left (X A : H →L[ℂ] H) : hs (X * A) ≤ ‖X‖ₑ ^ 2 * hs A := by
  unfold hs hsSq
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← mul_pow]
  gcongr
  exact X.le_opENorm _

theorem hs_mul_right (A X : H →L[ℂ] H) : hs (A * X) ≤ ‖X‖ₑ ^ 2 * hs A := by
  have h : ‖star X‖ = ‖X‖ := norm_star X
  rw [← hs_star (A * X), star_mul, ← hs_star A]
  refine (hs_mul_left _ _).trans ?_
  rw [← ofReal_norm, ← ofReal_norm, h]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem eNorm_add_sq_le (x y : H) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h : ‖x + y‖₊ ^ 2 ≤ 2 * ‖x‖₊ ^ 2 + 2 * ‖y‖₊ ^ 2 := by
    rw [← mul_add]
    exact (pow_le_pow_left₀ zero_le (nnNorm_add_le x y) 2).trans add_sq_le
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast h

theorem hs_add_le (A B : H →L[ℂ] H) : hs (A + B) ≤ 2 * hs A + 2 * hs B := by
  unfold hs hsSq
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_le_tsum fun i => eNorm_add_sq_le _ _

theorem IsHS.mul_left {A : H →L[ℂ] H} (hA : IsHS A) (X : H →L[ℂ] H) : IsHS (X * A) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hA) (hs_mul_left X A)

theorem IsHS.mul_right {A : H →L[ℂ] H} (hA : IsHS A) (X : H →L[ℂ] H) : IsHS (A * X) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hA) (hs_mul_right A X)

theorem IsHS.star {A : H →L[ℂ] H} (hA : IsHS A) : IsHS (star A) := by
  unfold IsHS; rwa [hs_star]

theorem IsHS.add {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) : IsHS (A + B) :=
  ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, show hs A ≠ ∞ from hA,
    show hs B ≠ ∞ from hB]) (hs_add_le A B)

/-! ## Exchange of the order of summation: `Tr AB = Tr BA` -/

theorem summable_inner_sq (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) {A : H →L[ℂ] H}
    (hA : IsHS A) : Summable fun p : ι × κ => ‖⟪c p.2, A (b p.1)⟫‖ ^ 2 := by
  have h : ∑' p : ι × κ, ((‖⟪c p.2, A (b p.1)⟫‖₊ ^ 2 : NNReal) : ℝ≥0∞) ≠ ∞ := by
    have h1 : ∀ i, ∑' j, ((‖⟪c j, A (b i)⟫‖₊ ^ 2 : NNReal) : ℝ≥0∞) = ‖A (b i)‖ₑ ^ 2 := fun i => by
      simpa [eNorm_eq_nnNorm] using c.tsum_eNorm_inner_sq (A (b i))
    rw [tsum_prod (f := fun i j => ((‖⟪c j, A (b i)⟫‖₊ ^ 2 : NNReal) : ℝ≥0∞))]
    simp_rw [h1]
    exact (hsSq_eq_hs b A).trans_ne hA
  have h2 := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h)
  simpa only [NNReal.coe_pow, coe_nnNorm] using h2

theorem exists_swap (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) {A B : H →L[ℂ] H}
    (hA : IsHS A) (hB : IsHS B) :
    ∃ s : ℂ, HasSum (fun i => ⟪b i, (A * B) (b i)⟫) s ∧
      HasSum (fun j => ⟪c j, (B * A) (c j)⟫) s := by
  let F : ι × κ → ℂ := fun p => ⟪(star A) (b p.1), c p.2⟫ * ⟪c p.2, B (b p.1)⟫
  have hsum : Summable F := by
    refine Summable.of_norm_bounded
      ((summable_inner_sq b c hA.star).add (summable_inner_sq b c hB)) fun p => ?_
    have h1 : ‖F p‖ = ‖⟪c p.2, (star A) (b p.1)⟫‖ * ‖⟪c p.2, B (b p.1)⟫‖ := by
      simp only [F, norm_mul]; rw [norm_inner_symm]
    rw [h1]
    nlinarith [sq_nonneg (‖⟪c p.2, (star A) (b p.1)⟫‖ - ‖⟪c p.2, B (b p.1)⟫‖),
      norm_nonneg ⟪c p.2, (star A) (b p.1)⟫, norm_nonneg ⟪c p.2, B (b p.1)⟫]
  refine ⟨∑' p, F p, ?_, ?_⟩
  · refine hsum.hasSum.prod_fiberwise fun i => ?_
    have h := c.hasSum_inner_mul_inner ((star A) (b i)) (B (b i))
    rwa [inner_star_left] at h
  · have h2 : HasSum (fun q : κ × ι => F q.swap) (∑' p, F p) :=
      (Equiv.prodComm κ ι).hasSum_iff.mpr hsum.hasSum
    refine h2.prod_fiberwise fun j => ?_
    have h := b.hasSum_inner_mul_inner ((star B) (c j)) (A (c j))
    rw [inner_star_left] at h
    have h3 : (fun i => F (j, i).swap) = fun i => ⟪(star B) (c j), b i⟫ * ⟪b i, A (c j)⟫ := by
      funext i
      simp only [F, Prod.swap, inner_star_left]
      ring
    rw [h3]
    exact h

/-! ## Trace class operators and the trace -/

variable (H) in
/-- Trace class: the span of products of two Hilbert–Schmidt operators. -/
def TC : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ {W | ∃ A B : H →L[ℂ] H, IsHS A ∧ IsHS B ∧ A * B = W}

theorem mul_mem_TC {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) : A * B ∈ TC H :=
  Submodule.subset_span ⟨A, B, hA, hB, rfl⟩

theorem TC_induction {p : (H →L[ℂ] H) → Prop} (h1 : ∀ A B, IsHS A → IsHS B → p (A * B))
    (h0 : p 0) (ha : ∀ V W, V ∈ TC H → W ∈ TC H → p V → p W → p (V + W))
    (hs : ∀ (c : ℂ) W, W ∈ TC H → p W → p (c • W)) {W : H →L[ℂ] H} (hW : W ∈ TC H) : p W := by
  refine Submodule.span_induction (p := fun W _ => p W) ?_ h0 ?_ ?_ hW
  · rintro _ ⟨A, B, hA, hB, rfl⟩; exact h1 A B hA hB
  · exact fun V W hV hW => ha V W hV hW
  · exact fun c W hW => hs c W hW

theorem exists_trace {W : H →L[ℂ] H} (hW : W ∈ TC H) :
    ∃ s : ℂ, ∀ (ι : Type v) (b : HilbertBasis ι ℂ H), HasSum (fun i => ⟪b i, W (b i)⟫) s := by
  refine TC_induction (p := fun W => ∃ s : ℂ, ∀ (ι : Type v) (b : HilbertBasis ι ℂ H),
    HasSum (fun i => ⟪b i, W (b i)⟫) s) ?_ ?_ ?_ ?_ hW
  · intro A B hA hB
    obtain ⟨s, -, hs⟩ := exists_swap (stdB H) (stdB H) hA hB
    refine ⟨s, fun ι b => ?_⟩
    obtain ⟨s', h1, h2⟩ := exists_swap b (stdB H) hA hB
    rwa [hs.unique h2]
  · exact ⟨0, fun ι b => by simp⟩
  · rintro V W - - ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, fun ι b => ?_⟩
    simpa [inner_add_right] using (hs ι b).add (ht ι b)
  · rintro c W - ⟨s, hs⟩
    refine ⟨c * s, fun ι b => ?_⟩
    simpa [inner_smul_right] using (hs ι b).mul_left c

theorem summable_trace {W : H →L[ℂ] H} (hW : W ∈ TC H) :
    Summable fun i => ⟪stdB H i, W (stdB H i)⟫ :=
  (exists_trace hW).choose_spec _ (stdB H) |>.summable

variable (H) in
/-- the trace on trace class operators -/
def Tr₀ : TC H →ₗ[ℂ] ℂ where
  toFun W := ∑' i, ⟪stdB H i, W.1 (stdB H i)⟫
  map_add' V W := by
    simpa [inner_add_right] using (summable_trace V.2).tsum_add (summable_trace W.2)
  map_smul' c W := by
    simp [inner_smul_right, tsum_mul_left]

/-- A linear functional on all bounded operators that is the trace on `TC H`. -/
def Tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ := (LinearMap.exists_extend (Tr₀ H)).choose

theorem Tr_eq_tsum {W : H →L[ℂ] H} (hW : W ∈ TC H) :
    Tr W = ∑' i, ⟪stdB H i, W (stdB H i)⟫ :=
  LinearMap.congr_fun (LinearMap.exists_extend (Tr₀ H)).choose_spec ⟨W, hW⟩

/-- On `TC H` the functional `Tr` is `∑ᵢ ⟪bᵢ, W bᵢ⟫` for every Hilbert basis `b`. -/
theorem hasSum_Tr {ι : Type v} {W : H →L[ℂ] H} (hW : W ∈ TC H) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i => ⟪b i, W (b i)⟫) (Tr W) := by
  refine TC_induction (p := fun W => HasSum (fun i => ⟪b i, W (b i)⟫) (Tr W)) ?_ ?_ ?_ ?_ hW
  · intro A B hA hB
    obtain ⟨s', h1, h2⟩ := exists_swap b (stdB H) hA hB
    obtain ⟨s, h3, h4⟩ := exists_swap (stdB H) (stdB H) hA hB
    rw [Tr_eq_tsum (mul_mem_TC hA hB), h3.tsum_eq, h4.unique h2]
    exact h1
  · simp
  · intro V W _ _ h1 h2
    simpa [inner_add_right] using h1.add h2
  · intro c W _ h
    simpa [inner_smul_right] using h.mul_left c

theorem Tr_mul_comm_hs {A B : H →L[ℂ] H} (hA : IsHS A) (hB : IsHS B) : Tr (A * B) = Tr (B * A) := by
  obtain ⟨s, h1, h2⟩ := exists_swap (stdB H) (stdB H) hA hB
  rw [Tr_eq_tsum (mul_mem_TC hA hB), Tr_eq_tsum (mul_mem_TC hB hA), h1.tsum_eq, h2.tsum_eq]

theorem TC_mul_left (X : H →L[ℂ] H) {W : H →L[ℂ] H} (hW : W ∈ TC H) : X * W ∈ TC H := by
  refine TC_induction (p := fun W => X * W ∈ TC H) ?_ ?_ ?_ ?_ hW
  · intro A B hA hB; rw [← mul_assoc]; exact mul_mem_TC (hA.mul_left X) hB
  · simp
  · intro V W _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro c W _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem TC_mul_right (X : H →L[ℂ] H) {W : H →L[ℂ] H} (hW : W ∈ TC H) : W * X ∈ TC H := by
  refine TC_induction (p := fun W => W * X ∈ TC H) ?_ ?_ ?_ ?_ hW
  · intro A B hA hB; rw [mul_assoc]; exact mul_mem_TC hA (hB.mul_right X)
  · simp
  · intro V W _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro c W _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem TC_star {W : H →L[ℂ] H} (hW : W ∈ TC H) : star W ∈ TC H := by
  refine TC_induction (p := fun W => star W ∈ TC H) ?_ ?_ ?_ ?_ hW
  · intro A B hA hB; rw [star_mul]; exact mul_mem_TC hB.star hA.star
  · simp
  · intro V W _ _ h1 h2; rw [star_add]; exact add_mem h1 h2
  · intro c W _ h; rw [star_smul]; exact Submodule.smul_mem _ _ h

/-- Cyclicity. -/
theorem Tr_comm {W : H →L[ℂ] H} (hW : W ∈ TC H) (X : H →L[ℂ] H) : Tr (W * X) = Tr (X * W) := by
  refine TC_induction (p := fun W => Tr (W * X) = Tr (X * W)) ?_ ?_ ?_ ?_ hW
  · intro A B hA hB
    rw [mul_assoc, Tr_mul_comm_hs hA (hB.mul_right X), mul_assoc,
      Tr_mul_comm_hs hB (hA.mul_left X), mul_assoc]
  · simp
  · intro V W _ _ h1 h2; rw [add_mul, mul_add, map_add, map_add, h1, h2]
  · intro c W _ h; rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h]

theorem Tr_star {W : H →L[ℂ] H} (hW : W ∈ TC H) : Tr (star W) = conj (Tr W) := by
  have h1 := hasSum_Tr (TC_star hW) (stdB H)
  have h2 := (hasSum_Tr hW (stdB H)).star
  have h3 : (fun i => ⟪stdB H i, (star W) (stdB H i)⟫)
      = fun i => star ⟪stdB H i, W (stdB H i)⟫ := by
    funext i
    rw [inner_star_right, ← inner_conj_symm]; rfl
  rw [h3] at h1
  exact h1.unique h2

/-- The trace of a nonnegative trace class operator is nonnegative. -/
theorem Tr_re_nonneg {W : H →L[ℂ] H} (hW : W ∈ TC H) (h : ∀ x, 0 ≤ (⟪x, W x⟫).re) :
    0 ≤ (Tr W).re :=
  (Complex.hasSum_re (hasSum_Tr hW (stdB H))).nonneg fun _ => h _

theorem hasSum_norm_sq (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H} (hA : IsHS A) :
    HasSum (fun i => ‖A (b i)‖ ^ 2) (hs A).toReal := by
  have h0 : ∑' i, ‖A (b i)‖ₑ ^ 2 ≠ ∞ := (hsSq_eq_hs b A).trans_ne hA
  have h1 := ENNReal.hasSum_toReal h0
  rw [← ENNReal.tsum_toReal_eq (fun i => ne_top_of_tsum_ne_top h0 i)] at h1
  have h2 : (∑' i, ‖A (b i)‖ₑ ^ 2) = hs A := hsSq_eq_hs b A
  rw [h2] at h1
  simpa using h1

theorem Tr_star_mul_self {A : H →L[ℂ] H} (hA : IsHS A) :
    Tr (star A * A) = ((hs A).toReal : ℂ) := by
  have h1 := hasSum_Tr (mul_mem_TC hA.star hA) (stdB H)
  have h2 := Complex.hasSum_ofReal.mpr (hasSum_norm_sq (stdB H) hA)
  have h3 : (fun i => ⟪stdB H i, (star A * A) (stdB H i)⟫)
      = fun i => ((‖A (stdB H i)‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    have : (star A * A) (stdB H i) = (star A) (A (stdB H i)) := rfl
    rw [this, inner_star_right, inner_self_eq_norm_sq_to_K]
    simp
  rw [h3] at h1
  exact h1.unique h2

/-- `X ↦ Tr (W X)` is bounded if `W` is trace class. -/
theorem exists_Tr_bound {W : H →L[ℂ] H} (hW : W ∈ TC H) :
    ∃ c : ℝ, ∀ X : H →L[ℂ] H, ‖Tr (W * X)‖ ≤ c * ‖X‖ := by
  refine TC_induction (p := fun W => ∃ c : ℝ, ∀ X : H →L[ℂ] H, ‖Tr (W * X)‖ ≤ c * ‖X‖)
    ?_ ?_ ?_ ?_ hW
  · intro A B hA hB
    have hs : Summable fun i => ‖(star B) (stdB H i)‖ * ‖A (stdB H i)‖ := by
      refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
        ((hasSum_norm_sq (stdB H) hB.star).summable.add (hasSum_norm_sq (stdB H) hA).summable)
      nlinarith [sq_nonneg (‖(star B) (stdB H i)‖ - ‖A (stdB H i)‖),
        norm_nonneg ((star B) (stdB H i)), norm_nonneg (A (stdB H i))]
    refine ⟨∑' i, ‖(star B) (stdB H i)‖ * ‖A (stdB H i)‖, fun X => ?_⟩
    rw [mul_assoc, Tr_mul_comm_hs hA (hB.mul_right X)]
    have h1 := hasSum_Tr (mul_mem_TC (hB.mul_right X) hA) (stdB H)
    refine h1.norm_le_of_bounded (hs.hasSum.mul_right ‖X‖) fun i => ?_
    have h2 : ⟪stdB H i, (B * X * A) (stdB H i)⟫
        = ⟪(star B) (stdB H i), X (A (stdB H i))⟫ := by rw [inner_star_left]; rfl
    rw [h2]
    calc _ ≤ ‖(star B) (stdB H i)‖ * ‖X (A (stdB H i))‖ := norm_inner_le_norm _ _
      _ ≤ ‖(star B) (stdB H i)‖ * (‖X‖ * ‖A (stdB H i)‖) := by gcongr; exact X.le_opNorm _
      _ = _ := by ring
  · exact ⟨0, fun X => by simp⟩
  · rintro V W - - ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, fun X => ?_⟩
    rw [add_mul, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hc X) (hd X))
  · rintro a W - ⟨c, hc⟩
    refine ⟨‖a‖ * c, fun X => ?_⟩
    rw [smul_mul_assoc, map_smul, smul_eq_mul, norm_mul, mul_assoc]
    gcongr
    exact hc X

/-- the functional `X ↦ Tr (W X)` -/
def trL {W : H →L[ℂ] H} (hW : W ∈ TC H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound (Tr ∘ₗ LinearMap.mulLeft ℂ W) (exists_Tr_bound hW)

theorem trL_apply {W : H →L[ℂ] H} (hW : W ∈ TC H) (X : H →L[ℂ] H) : trL hW X = Tr (W * X) := rfl

/-! ## Differentiating traces -/

/-- `W` is a curve of trace class operators, differentiable in operator norm at `t₀` with trace class
derivative `W'`, and `t ↦ Tr (W t * Q t)` obeys the product rule for every differentiable `Q`. -/
structure TrDiff (W : ℝ → H →L[ℂ] H) (W' : H →L[ℂ] H) (t₀ : ℝ) : Prop where
  mem : ∀ᶠ t in 𝓝 t₀, W t ∈ TC H
  mem' : W' ∈ TC H
  der : HasDerivAt W W' t₀
  tr : ∀ (Q : ℝ → H →L[ℂ] H) (Q' : H →L[ℂ] H), HasDerivAt Q Q' t₀ →
    HasDerivAt (fun t => Tr (W t * Q t)) (Tr (W' * Q t₀ + W t₀ * Q')) t₀

namespace TrDiff

variable {W V Y : ℝ → H →L[ℂ] H} {W' V' Y' : H →L[ℂ] H} {t₀ : ℝ}

theorem const {W₀ : H →L[ℂ] H} (hW : W₀ ∈ TC H) (t₀ : ℝ) : TrDiff (fun _ => W₀) 0 t₀ where
  mem := Eventually.of_forall fun _ => hW
  mem' := zero_mem _
  der := hasDerivAt_const _ _
  tr Q Q' hQ := by
    have h := ((trL hW).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hQ
    simpa [trL_apply, Function.comp_def] using h

theorem mul_left (hW : TrDiff W W' t₀) (hY : HasDerivAt Y Y' t₀) :
    TrDiff (fun t => Y t * W t) (Y' * W t₀ + Y t₀ * W') t₀ where
  mem := hW.mem.mono fun t ht => TC_mul_left _ ht
  mem' := add_mem (TC_mul_left _ hW.mem.self_of_nhds) (TC_mul_left _ hW.mem')
  der := hY.mul hW.der
  tr Q Q' hQ := by
    have h := hW.tr _ _ (hQ.mul hY)
    have h1 : Tr (W' * (Q t₀ * Y t₀) + W t₀ * (Q' * Y t₀ + Q t₀ * Y'))
        = Tr ((Y' * W t₀ + Y t₀ * W') * Q t₀ + Y t₀ * W t₀ * Q') := by
      have m := hW.mem.self_of_nhds
      have e1 := Tr_comm (TC_mul_right (Q t₀) hW.mem') (Y t₀)
      have e2 := Tr_comm (TC_mul_right Q' m) (Y t₀)
      have e3 := Tr_comm (TC_mul_right (Q t₀) m) Y'
      simp only [mul_add, add_mul, map_add, mul_assoc] at *
      rw [e1, e2, e3]; ring
    rw [← h1]
    refine h.congr_of_eventuallyEq (hW.mem.mono fun t ht => ?_)
    have e := Tr_comm (TC_mul_right (Q t) ht) (Y t)
    simp only [mul_assoc] at *
    exact e.symm

theorem mul_right (hW : TrDiff W W' t₀) (hY : HasDerivAt Y Y' t₀) :
    TrDiff (fun t => W t * Y t) (W' * Y t₀ + W t₀ * Y') t₀ where
  mem := hW.mem.mono fun t ht => TC_mul_right _ ht
  mem' := add_mem (TC_mul_right _ hW.mem') (TC_mul_right _ hW.mem.self_of_nhds)
  der := hW.der.mul hY
  tr Q Q' hQ := by
    have h := hW.tr _ _ (hY.mul hQ)
    simp only [mul_add, add_mul, mul_assoc, ← add_assoc] at *
    exact h

theorem add (hW : TrDiff W W' t₀) (hV : TrDiff V V' t₀) :
    TrDiff (fun t => W t + V t) (W' + V') t₀ where
  mem := (hW.mem.and hV.mem).mono fun t ht => add_mem ht.1 ht.2
  mem' := add_mem hW.mem' hV.mem'
  der := hW.der.add hV.der
  tr Q Q' hQ := by
    have h := (hW.tr Q Q' hQ).add (hV.tr Q Q' hQ)
    simp only [add_mul, map_add] at *
    convert h using 1
    ring

/-- the derivative of the trace itself -/
theorem hasDerivAt_Tr (hW : TrDiff W W' t₀) : HasDerivAt (fun t => Tr (W t)) (Tr W') t₀ := by
  simpa using hW.tr (fun _ => 1) 0 (hasDerivAt_const _ _)

theorem congr_deriv (hW : TrDiff W W' t₀) (h : HasDerivAt W V' t₀) : TrDiff W V' t₀ := by
  rwa [← hW.der.unique h]

theorem congr_fun (hW : TrDiff W W' t₀) (h : ∀ t, V t = W t) : TrDiff V W' t₀ := by
  rwa [show V = W from funext h]

end TrDiff

end

end BeatLieb
