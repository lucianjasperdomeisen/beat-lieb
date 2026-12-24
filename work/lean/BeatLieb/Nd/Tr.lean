module

public import BeatLieb.Nd.FinO
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The trace `trp` is the sum of the powers of the eigenvalues

`trp_eq`: if `A ≥ 0` has an orthonormal basis of eigenvectors, then `trp p A = ∑ λᵢ^p`.
`trp_matrix`: the same for a symmetric matrix.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Jensen's inequality for weights with sum at most `1` -/
theorem jensen_sub {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (h1 : ∑ i ∈ s, w i ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * z i) ^ p ≤ ∑ i ∈ s, w i * z i ^ p := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.insertNone s)
    (fun o => o.elim (1 - ∑ i ∈ s, w i) w) (fun o => o.elim 0 z)
    (fun o _ => by cases o with
      | none => simpa using h1
      | some i => exact hw i)
    (by simp [Finset.sum_insertNone])
    (fun o _ => by cases o with
      | none => exact le_rfl
      | some i => exact hz i) hp
  simpa [Finset.sum_insertNone, Real.zero_rpow (by linarith : p ≠ 0)] using h

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **The trace is the sum over the eigenvalues.** -/
theorem trp_eq {ι : Type*} {A : G →L[ℝ] G} (hA : A.IsPositive) (b : HilbertBasis ι ℝ G) {l : ι → ℝ}
    (hl : ∀ i, A (b i) = l i • b i) {p : ℝ} (hp : 1 ≤ p) :
    trp p A = ∑' i, ENNReal.ofReal (l i ^ p) := by
  have h0 : ∀ i, ⟪b i, A (b i)⟫_ℝ = l i := fun i => by
    rw [hl, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
  have hl0 : ∀ i, 0 ≤ l i := fun i => by rw [← h0]; exact hA.inner_nonneg_right _
  have hlp : ∀ i, 0 ≤ l i ^ p := fun i => Real.rpow_nonneg (hl0 i) p
  refine le_antisymm (iSup_le fun n => iSup₂_le fun e he => ?_) ?_
  · have h1 : ∀ k, ENNReal.ofReal (⟪e k, A (e k)⟫_ℝ ^ p)
        ≤ ∑' i, ENNReal.ofReal (⟪b i, e k⟫_ℝ ^ 2) * ENNReal.ofReal (l i ^ p) := fun k => by
      have e1 : HasSum (fun i => ⟪b i, e k⟫_ℝ ^ 2 * l i) ⟪e k, A (e k)⟫_ℝ := by
        have e0 : (fun i => ⟪e k, b i⟫_ℝ * ⟪b i, A (e k)⟫_ℝ) = fun i => ⟪b i, e k⟫_ℝ ^ 2 * l i := by
          funext i
          rw [← hA.inner_left_eq_inner_right, hl, inner_smul_left, conj_trivial,
            real_inner_comm (e k) (b i)]
          ring
        rw [← e0]
        exact b.hasSum_inner_mul_inner (e k) (A (e k))
      have e2 : ∀ s : Finset ι, ∑ i ∈ s, ⟪b i, e k⟫_ℝ ^ 2 ≤ 1 := fun s => by
        have := b.orthonormal.sum_inner_products_le (x := e k) (s := s)
        rw [he.1 k, one_pow] at this
        simpa only [Real.norm_eq_abs, sq_abs] using this
      have e3 : Tendsto (fun s : Finset ι => ENNReal.ofReal ((∑ i ∈ s, ⟪b i, e k⟫_ℝ ^ 2 * l i) ^ p))
          atTop (𝓝 (ENNReal.ofReal (⟪e k, A (e k)⟫_ℝ ^ p))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          (((Real.continuous_rpow_const (by linarith : 0 ≤ p)).tendsto _).comp e1)
      refine le_of_tendsto e3 (Eventually.of_forall fun s => ?_)
      calc _ ≤ ENNReal.ofReal (∑ i ∈ s, ⟪b i, e k⟫_ℝ ^ 2 * l i ^ p) :=
            ENNReal.ofReal_le_ofReal (jensen_sub s _ _ (fun i => sq_nonneg _) hl0 (e2 s) hp)
        _ = ∑ i ∈ s, ENNReal.ofReal (⟪b i, e k⟫_ℝ ^ 2) * ENNReal.ofReal (l i ^ p) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hlp i)]
            exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (sq_nonneg _)
        _ ≤ _ := sum_le_tsum s
    calc _ ≤ ∑ k, ∑' i, ENNReal.ofReal (⟪b i, e k⟫_ℝ ^ 2) * ENNReal.ofReal (l i ^ p) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = ∑' i, ∑ k, ENNReal.ofReal (⟪b i, e k⟫_ℝ ^ 2) * ENNReal.ofReal (l i ^ p) :=
          (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
      _ ≤ _ := tsum_le_tsum fun i => by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
          have e1 : ∑ k, ⟪b i, e k⟫_ℝ ^ 2 ≤ 1 := by
            have := he.sum_inner_products_le (x := b i) (s := Finset.univ)
            rw [b.orthonormal.1 i, one_pow] at this
            simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using this
          calc _ ≤ 1 * ENNReal.ofReal (l i ^ p) :=
                mul_le_mul_left (ENNReal.ofReal_le_one.mpr e1) _
            _ = _ := one_mul _
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have he : Orthonormal ℝ fun a => b (nu s a) :=
      b.orthonormal.comp (nu s) fun a a' h => (nu_inj s a a').mp h
    refine le_trans (le_of_eq ?_) (le_iSup₂_of_le s.card (fun a => b (nu s a))
      (le_iSup_of_le he le_rfl))
    simp only [h0]
    exact (sum_nu s fun i => ENNReal.ofReal (l i ^ p)).symm

/-- the operator of a matrix `A ≥ 0` is `≥ 0` -/
theorem isPositive_matrix {ν : ℕ} {A : Matrix (Fin ν) (Fin ν) ℝ} (hA : A.PosSemidef) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
    (Matrix.isPositive_toEuclideanLin_iff.mpr hA)

theorem trp_matrix {ν : ℕ} {A : Matrix (Fin ν) (Fin ν) ℝ} (hA : A.PosSemidef) {p : ℝ}
    (hp : 1 ≤ p) : trp p (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      = ENNReal.ofReal (∑ c, hA.isHermitian.eigenvalues c ^ p) := by
  have h1 : ∀ c, Matrix.toEuclideanCLM (𝕜 := ℝ) A (hA.isHermitian.eigenvectorBasis.toHilbertBasis c)
      = hA.isHermitian.eigenvalues c • hA.isHermitian.eigenvectorBasis.toHilbertBasis c := fun c => by
    rw [OrthonormalBasis.coe_toHilbertBasis]
    ext a
    exact congrFun (hA.isHermitian.mulVec_eigenvectorBasis c) a
  rw [trp_eq (isPositive_matrix hA) _ h1 hp, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun c _ => Real.rpow_nonneg (hA.eigenvalues_nonneg c) p]

end

end BeatLieb.V2.Nd
