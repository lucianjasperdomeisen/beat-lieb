module

public import BeatLieb.Nd.FinP
public import BeatLieb.Nd.Tr
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Potentials with values in the operators on a complex Hilbert space

A complex Hilbert space is a real one with twice the dimension. The dimension of `M` and the trace are both
multiplied by two, so the bound for real Hilbert spaces gives the one for complex Hilbert spaces.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-! ### Definitions -/

/-- `M` is one of the spaces in the definition of `N(V)` for a function `V` whose values are operators
on the complex space `G`: a complex linear space of functions in `C_c^∞(ℝ^d; G)` with
`∫|∇u|² < ∫⟨u, Vu⟩` for all `0 ≠ u ∈ M`. Here `|∇u|² = ∑ⱼ |∂ⱼu|²`. -/
def AdmissibleOpC (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G)
    (M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → G)) : Prop :=
  (∀ u ∈ M, ContDiff ℝ ∞ u ∧ HasCompactSupport u) ∧
    ∀ u ∈ M, u ≠ 0 → ∫ x, ∑ j, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2
      < ∫ x, (inner ℂ (u x) (V x (u x))).re

/-- `N(V)`: the largest complex dimension of such a space (`⊤ = ∞` if the dimensions are unbounded). -/
def NOpC (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G) : ℕ∞ :=
  ⨆ (M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → G)) (_ : AdmissibleOpC V M),
    Cardinal.toENat (Module.rank ℂ M)

/-- `tr A^p` for an operator `A ≥ 0` on a complex Hilbert space and `p ≥ 1`: the supremum of
`∑ᵢ ⟨eᵢ, A eᵢ⟩^p` over all finite orthonormal families. -/
def trpC (p : ℝ) (A : G →L[ℂ] G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → G) (_ : Orthonormal ℂ e),
    ∑ i, ENNReal.ofReal ((inner ℂ (e i) (A (e i))).re ^ p)

/-- **The trace is the sum over the eigenvalues.** -/
theorem trpC_eq {ι : Type*} {A : G →L[ℂ] G} (hA : A.IsPositive) (b : HilbertBasis ι ℂ G) {l : ι → ℝ}
    (hl : ∀ i, A (b i) = ((l i : ℝ) : ℂ) • b i) {p : ℝ} (hp : 1 ≤ p) :
    trpC p A = ∑' i, ENNReal.ofReal (l i ^ p) := by
  have h0 : ∀ i, (inner ℂ (b i) (A (b i))).re = l i := fun i => by
    rw [hl, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    rw [← h0, ← hA.inner_left_eq_inner_right]; exact hA.re_inner_nonneg_left _
  have hlp : ∀ i, 0 ≤ l i ^ p := fun i => Real.rpow_nonneg (hl0 i) p
  refine le_antisymm (iSup_le fun n => iSup₂_le fun e he => ?_) ?_
  · let t : ι → Fin n → ℝ := fun i k => ‖(inner ℂ (b i) (e k) : ℂ)‖ ^ 2
    have ht : ∀ i k, 0 ≤ t i k := fun i k => sq_nonneg _
    have h1 : ∀ k, ENNReal.ofReal ((inner ℂ (e k) (A (e k))).re ^ p)
        ≤ ∑' i, ENNReal.ofReal (t i k) * ENNReal.ofReal (l i ^ p) := fun k => by
      have e1 : HasSum (fun i => t i k * l i) (inner ℂ (e k) (A (e k))).re := by
        have e0 : (fun i => inner ℂ (e k) (b i) * inner ℂ (b i) (A (e k)))
            = fun i => ((t i k * l i : ℝ) : ℂ) := by
          funext i
          rw [← hA.inner_left_eq_inner_right, hl, inner_smul_left, Complex.conj_ofReal,
            ← inner_conj_symm (e k) (b i)]
          have h7 : (starRingEnd ℂ) (inner ℂ (b i) (e k)) * inner ℂ (b i) (e k) = ((t i k : ℝ) : ℂ) := by
            rw [Complex.conj_mul']
            change _ = ((‖(inner ℂ (b i) (e k) : ℂ)‖ ^ 2 : ℝ) : ℂ)
            rw [Complex.ofReal_pow]
          rw [Complex.ofReal_mul, ← h7]
          ring
        have e2 := b.hasSum_inner_mul_inner (e k) (A (e k))
        rw [e0] at e2
        exact Complex.reCLM.hasSum e2
      have e2 : ∀ s : Finset ι, ∑ i ∈ s, t i k ≤ 1 := fun s => by
        have := b.orthonormal.sum_inner_products_le (x := e k) (s := s)
        rwa [he.1 k, one_pow] at this
      have e3 : Tendsto (fun s : Finset ι => ENNReal.ofReal ((∑ i ∈ s, t i k * l i) ^ p))
          atTop (𝓝 (ENNReal.ofReal ((inner ℂ (e k) (A (e k))).re ^ p))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          (((Real.continuous_rpow_const (by linarith : 0 ≤ p)).tendsto _).comp e1)
      refine le_of_tendsto e3 (Eventually.of_forall fun s => ?_)
      calc _ ≤ ENNReal.ofReal (∑ i ∈ s, t i k * l i ^ p) :=
            ENNReal.ofReal_le_ofReal (jensen_sub s _ _ (fun i => ht i k) hl0 (e2 s) hp)
        _ = ∑ i ∈ s, ENNReal.ofReal (t i k) * ENNReal.ofReal (l i ^ p) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ht i k) (hlp i)]
            exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (ht i k)
        _ ≤ _ := sum_le_tsum s
    calc _ ≤ ∑ k, ∑' i, ENNReal.ofReal (t i k) * ENNReal.ofReal (l i ^ p) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = ∑' i, ∑ k, ENNReal.ofReal (t i k) * ENNReal.ofReal (l i ^ p) :=
          (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
      _ ≤ _ := tsum_le_tsum fun i => by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => ht i k]
          have e1 : ∑ k, t i k ≤ 1 := by
            have := he.sum_inner_products_le (x := b i) (s := Finset.univ)
            rw [b.orthonormal.1 i, one_pow] at this
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
            exact congrArg (· ^ 2) (norm_inner_symm _ _)
          calc _ ≤ 1 * ENNReal.ofReal (l i ^ p) :=
                mul_le_mul_left (ENNReal.ofReal_le_one.mpr e1) _
            _ = _ := one_mul _
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have he : Orthonormal ℂ fun a => b (nu s a) :=
      b.orthonormal.comp (nu s) fun a a' h => (nu_inj s a a').mp h
    refine le_trans (le_of_eq ?_) (le_iSup₂_of_le s.card (fun a => b (nu s a))
      (le_iSup_of_le he le_rfl))
    simp only [h0]
    exact (sum_nu s fun i => ENNReal.ofReal (l i ^ p)).symm

/-! ### The real operator of a complex one -/

attribute [local instance] InnerProductSpace.complexToReal

theorem inner_real (x y : G) : inner ℝ x y = (inner ℂ x y).re := rfl

/-- the operator, regarded as real linear -/
abbrev rlO (A : G →L[ℂ] G) : G →L[ℝ] G := A.restrictScalars ℝ

theorem rlO_pos {A : G →L[ℂ] G} (hA : A.IsPositive) : (rlO A).IsPositive :=
  ⟨fun x y => congrArg Complex.re (hA.isSymmetric x y), fun x => hA.2 x⟩

/-- the trace is multiplied by two (here `≤` is enough) -/
theorem trp_rlO_le {A : G →L[ℂ] G} (hA : A.IsPositive) {p : ℝ} (hp : 1 ≤ p) :
    trp p (rlO A) ≤ 2 * trpC p A := by
  refine iSup_le fun n => iSup₂_le fun e he => ?_
  -- the compression of `A` to the span of the `eᵢ`
  let W : Submodule ℂ G := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have heW : ∀ i, e i ∈ W := fun i => Submodule.subset_span (Set.mem_range_self i)
  let T : W →ₗ[ℂ] W := (W.orthogonalProjectionOnto ∘L A ∘L W.subtypeL : W →L[ℂ] W)
  have hT1 : ∀ x y : W, inner ℂ x (T y) = inner ℂ (x : G) (A y) := fun x y =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (A y)
  have hT2 : ∀ x y : W, inner ℂ (T x) y = inner ℂ (A x) (y : G) := fun x y =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y (A x)
  have hT : T.IsSymmetric := fun x y => by rw [hT1, hT2]; exact hA.isSymmetric x y
  let f := hT.eigenvectorBasis rfl
  let l := hT.eigenvalues rfl
  have hf : ∀ c, T (f c) = ((l c : ℝ) : ℂ) • f c := fun c => hT.apply_eigenvectorBasis rfl c
  have hlf : ∀ c, (inner ℂ (f c : G) (A (f c))).re = l c := fun c => by
    rw [← hT1, hf, inner_smul_right, inner_self_eq_norm_sq_to_K, f.orthonormal.1 c]
    simp
  have hl0 : ∀ c, 0 ≤ l c := fun c => by
    rw [← hlf, ← hA.inner_left_eq_inner_right]; exact hA.re_inner_nonneg_left _
  -- the weights
  let t : Fin n → Fin (Module.finrank ℂ W) → ℝ := fun i c => ‖(inner ℂ (f c : G) (e i) : ℂ)‖ ^ 2
  have ht1 : ∀ i, ∑ c, t i c = 1 := fun i => by
    have h1 := f.sum_sq_norm_inner_right ⟨e i, heW i⟩
    have h2 : ‖(⟨e i, heW i⟩ : W)‖ = 1 := he.1 i
    rw [h2, one_pow] at h1
    exact h1
  have hfn : ∀ c, ‖(f c : G)‖ = 1 := fun c => f.orthonormal.1 c
  have ht2 : ∀ c, ∑ i, t i c ≤ 2 := fun c => by
    have h1 : ∀ i, t i c = ‖(inner ℝ (e i) (f c : G) : ℝ)‖ ^ 2
        + ‖(inner ℝ (e i) (Complex.I • (f c : G)) : ℝ)‖ ^ 2 := fun i => by
      have h2 : inner ℂ (f c : G) (e i) = (starRingEnd ℂ) (inner ℂ (e i) (f c : G)) :=
        (inner_conj_symm _ _).symm
      simp only [t, inner_real, inner_smul_right, h2, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
        Complex.normSq_apply, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    have h3 := he.sum_inner_products_le (x := (f c : G)) (s := Finset.univ)
    have h4 := he.sum_inner_products_le (x := Complex.I • (f c : G)) (s := Finset.univ)
    rw [norm_smul, Complex.norm_I, hfn] at h4
    rw [hfn] at h3
    simp only [h1, Finset.sum_add_distrib]
    linarith
  have h5 : ∀ i, inner ℝ (e i) (rlO A (e i)) = ∑ c, t i c * l c := fun i => by
    let w : W := ⟨e i, heW i⟩
    have h6 : inner ℂ (e i) (A (e i)) = ∑ c, ((t i c * l c : ℝ) : ℂ) := by
      rw [← hT1 w w, ← f.sum_inner_mul_inner w (T w)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hT (f c) w, hf, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm w (f c)]
      have h7 : (starRingEnd ℂ) (inner ℂ (f c) w) * inner ℂ (f c) w = ((t i c : ℝ) : ℂ) := by
        rw [Complex.conj_mul']
        change _ = ((‖(inner ℂ (f c) w : ℂ)‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_pow]
      calc _ = ((starRingEnd ℂ) (inner ℂ (f c) w) * inner ℂ (f c) w) * ((l c : ℝ) : ℂ) := by ring
        _ = _ := by rw [h7]; push_cast; rfl
    change (inner ℂ (e i) (A (e i))).re = _
    rw [h6, ← Complex.ofReal_sum, Complex.ofReal_re]
  have h8 : ∀ i, inner ℝ (e i) (rlO A (e i)) ^ p ≤ ∑ c, t i c * l c ^ p := fun i => by
    rw [h5]
    exact Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (t i) l (fun c _ => sq_nonneg _) (ht1 i)
      (fun c _ => hl0 c) hp
  have h9 : ∑ i, inner ℝ (e i) (rlO A (e i)) ^ p ≤ 2 * ∑ c, l c ^ p := by
    calc _ ≤ ∑ i, ∑ c, t i c * l c ^ p := Finset.sum_le_sum fun i _ => h8 i
      _ = ∑ c, (∑ i, t i c) * l c ^ p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ c, 2 * l c ^ p := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_right (ht2 c) (Real.rpow_nonneg (hl0 c) p)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h10 : ∀ i, 0 ≤ inner ℝ (e i) (rlO A (e i)) ^ p := fun i =>
    Real.rpow_nonneg ((rlO_pos hA).inner_nonneg_right _) p
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h10 i]
  refine (ENNReal.ofReal_le_ofReal h9).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun c _ => Real.rpow_nonneg (hl0 c) p]
  gcongr
  refine le_trans (le_of_eq ?_) (le_iSup_of_le _ (le_iSup₂_of_le (fun c => (f c : G))
    (f.orthonormal.comp_linearIsometry W.subtypeₗᵢ) le_rfl))
  exact Finset.sum_congr rfl fun c _ => by rw [hlf]

/-! ### The bound -/

/-- the dimension is multiplied by two -/
theorem two_mul_NOpC_le (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G) :
    2 * NOpC V ≤ NOp fun x => rlO (V x) := by
  rw [NOpC, ENat.mul_iSup]
  refine iSup_le fun M => ?_
  rw [ENat.mul_iSup]
  refine iSup_le fun hM => ?_
  have h1 : AdmissibleOp (fun x => rlO (V x)) (M.restrictScalars ℝ) := ⟨hM.1, hM.2⟩
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (M.restrictScalars ℝ) h1 le_rfl)
  have h2 : Module.rank ℝ (M.restrictScalars ℝ) = 2 * Module.rank ℂ M := rank_real_of_complex M
  rw [h2, map_mul, map_ofNat]

/-- **Operator-valued potentials on a separable complex Hilbert space.** -/
theorem opC_of_bdG [CompleteSpace G] [TopologicalSpace.SeparableSpace G] (hd : 3 ≤ d) {κ : ℝ}
    (hκ : 0 < κ) (hB : BdG d κ) (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => inner ℂ f (V x g)) volume) :
    (NOpC V : ℝ≥0∞) ≤ ENNReal.ofReal κ * ∫⁻ x, trpC (d / 2) (V x) := by
  have hp : (1 : ℝ) ≤ d / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 2 ≤ d)
  have h1 := op_of_bdG hd hκ hB (fun x => rlO (V x)) (fun x => rlO_pos (hV x)) fun f g =>
    Complex.continuous_re.comp_aestronglyMeasurable (hm f g)
  have h2 : ∫⁻ x, trp (d / 2) (rlO (V x)) ≤ 2 * ∫⁻ x, trpC (d / 2) (V x) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono fun x => trp_rlO_le (hV x) hp
  have h3 : (2 : ℝ≥0∞) * NOpC V ≤ NOp fun x => rlO (V x) := by
    exact_mod_cast two_mul_NOpC_le V
  have h4 : (2 : ℝ≥0∞) * NOpC V ≤ 2 * (ENNReal.ofReal κ * ∫⁻ x, trpC (d / 2) (V x)) := by
    refine h3.trans (h1.trans ?_)
    rw [mul_left_comm]
    gcongr
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h4

end

end BeatLieb.V2.Nd
