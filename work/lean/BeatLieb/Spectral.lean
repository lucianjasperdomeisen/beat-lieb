module

public import BeatLieb.OpEnergy
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Eigenvalues of the Birman–Schwinger operator

A Hilbert–Schmidt operator is compact. So the self-adjoint operator `Q_E = φ(T+E)⁻¹φ` has an
orthonormal eigenbasis with eigenvalues `μⱼ ≥ 0`, and `S(α,E) = ∑ⱼ αμⱼ²/(1+αμⱼ)`.
-/

@[expose] public section

namespace BeatLieb

open scoped ENNReal ComplexConjugate
open Filter Topology

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem eNorm_sq_le_hs (A : H →L[ℂ] H) (x : H) : ‖A x‖ₑ ^ 2 ≤ hs A * ‖x‖ₑ ^ 2 := by
  have key : ∀ (B : H →L[ℂ] H) (y : H), ‖(star B) y‖ₑ ^ 2 ≤ hs B * ‖y‖ₑ ^ 2 := by
    intro B y
    rw [← (stdB H).tsum_eNorm_inner_sq ((star B) y), hs, hsSq, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i => ?_
    rw [inner_star_right, ← mul_pow]
    gcongr
    exact eNorm_inner_le_eNorm _ _
  have h := key (star A) x
  rwa [star_star, hs_star] at h

theorem isCompact_rankOne (x y : H) :
    IsCompactOperator ((innerSL ℂ x).smulRight y : H →L[ℂ] H) := by
  have h1 : IsCompactOperator (innerSL ℂ x : H →L[ℂ] ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ x)
  exact h1.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight y)

theorem IsHS.isCompact {A : H →L[ℂ] H} (hA : IsHS A) : IsCompactOperator A := by
  classical
  set b := stdB H with hb
  let F : Finset (stdIdx H) → H →L[ℂ] H := fun s =>
    ∑ i ∈ s, (innerSL ℂ (b i)).smulRight (A (b i))
  have hF : ∀ s, IsCompactOperator (F s) := fun s => by
    refine Finset.sum_induction (fun i => (innerSL ℂ (b i)).smulRight (A (b i)))
      (fun B : H →L[ℂ] H => IsCompactOperator B) (fun _ _ h1 h2 => h1.add h2) ?_
      (fun i _ => isCompact_rankOne _ _)
    exact isCompactOperator_zero
  have hs1 : ∀ s : Finset (stdIdx H), hs (A - F s) = ∑' i : { i // i ∉ s }, ‖A (b i)‖ₑ ^ 2 := by
    intro s
    have h1 : ∀ j, (A - F s) (b j) = if j ∈ s then 0 else A (b j) := by
      intro j
      have h2 : F s (b j) = ∑ i ∈ s, ⟪b i, b j⟫ • A (b i) := sum_ap _ _ _
      rw [sub_ap, h2]
      simp only [orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' s j]
      split_ifs <;> simp
    have h3 : (fun j => ‖(A - F s) (b j)‖ₑ ^ 2)
        = Set.indicator {i | i ∉ s} (fun j => ‖A (b j)‖ₑ ^ 2) := by
      funext j
      rw [h1]
      by_cases hj : j ∈ s
      · simp [hj]
      · simp [hj]
    rw [hs, hsSq, ← hb, h3, ← tsum_subtype]
    rfl
  have h0 : Tendsto (fun s => hs (A - F s)) atTop (𝓝 0) := by
    simp only [hs1]
    exact ENNReal.tendsto_tsum_compl_atTop_zero (f := fun i => ‖A (b i)‖ₑ ^ 2) hA
  have h1 : Tendsto (fun s => ‖A - F s‖) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    have h2 : Tendsto (fun s => Real.sqrt (hs (A - F s)).toReal) atTop (𝓝 0) := by
      have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0).sqrt
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    have h4 : ∀ᶠ s in atTop, hs (A - F s) < 1 := h0.eventually_lt_const one_pos
    filter_upwards [h4] with s hs4
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h5 := eNorm_sq_le_hs (A - F s) x
    have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ne_top_of_lt hs4) (by simp)) h5
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eNorm, toReal_eNorm]
      at h6
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall hF)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev] using h1

/-- orthonormal eigenbasis of a self-adjoint Hilbert–Schmidt operator -/
theorem exists_eigenbasis {A : H →L[ℂ] H} (hA : IsHS A) (hs : star A = A) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ), ∀ i, A (b i) = (μ i : ℂ) • b i := by
  have hsym : (A : H →ₗ[ℂ] H).IsSymmetric := fun x y => by
    change ⟪A x, y⟫ = ⟪x, A y⟫
    rw [← inner_star_left, hs]
  let V : ℂ → Submodule ℂ H := fun μ => Module.End.eigenspace (A : Module.End ℂ H) μ
  have hclosed : ∀ μ, IsClosed (V μ : Set H) := fun μ => by
    have : (V μ : Set H) = {x | A x = μ • x} := by
      ext x; exact Module.End.mem_eigenspace_iff
    rw [this]
    exact isClosed_eq A.continuous (continuous_const_smul μ)
  have : ∀ μ, CompleteSpace (V μ) := fun μ => (hclosed μ).completeSpace_coe
  choose w c hc using fun μ => exists_hilbertBasis ℂ (V μ)
  have hV : OrthogonalFamily ℂ (fun μ => V μ) fun μ => (V μ).subtypeₗᵢ :=
    hsym.orthogonalFamily_eigenspaces
  have horth : Orthonormal ℂ fun a : Σ μ, w μ => ((c a.1 a.2 : V a.1) : H) :=
    hV.orthonormal_sigma_orthonormal fun μ => (c μ).orthonormal
  have hbot : (Submodule.span ℂ (Set.range fun a : Σ μ, w μ => ((c a.1 a.2 : V a.1) : H)))ᗮ
      = ⊥ := by
    have h1 : (⨆ μ, V μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hA.isCompact hsym
    rw [eq_bot_iff, ← h1]
    intro x hx
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ
    rw [Submodule.mem_orthogonal']
    intro v hv
    have h2 := ((c μ).hasSum_repr ⟨v, hv⟩).mapL ((innerSL ℂ x).comp (V μ).subtypeL)
    have h3 : (fun i => ((innerSL ℂ x).comp (V μ).subtypeL)
        ((c μ).repr ⟨v, hv⟩ i • c μ i)) = fun _ => 0 := by
      funext i
      rw [map_smul]
      have : ⟪x, ((c μ i : V μ) : H)⟫ = 0 :=
        Submodule.mem_orthogonal' _ _ |>.mp hx _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
      change _ • ⟪x, ((c μ i : V μ) : H)⟫ = 0
      rw [this, smul_zero]
    rw [h3] at h2
    exact h2.unique hasSum_zero
  refine ⟨Σ μ, w μ, HilbertBasis.mkOfOrthogonalEqBot horth hbot, fun a => a.1.re, fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have h1 : A ((c a.1 a.2 : V a.1) : H) = a.1 • ((c a.1 a.2 : V a.1) : H) :=
    Module.End.mem_eigenspace_iff.mp (c a.1 a.2).2
  have h2 : ((c a.1 a.2 : V a.1) : H) ≠ 0 := horth.ne_zero a
  have h3 : conj a.1 = a.1 := hsym.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨(c a.1 a.2).2, h2⟩)
  rw [h1, Complex.conj_eq_iff_re.mp h3]

namespace OpData

variable (O : OpData H)

theorem hs_Q {E : ℝ} (hE : 0 < E) : IsHS (O.Q E) := (O.hs_φ hE).mul_right _

theorem star_Q {E : ℝ} (hE : 0 < E) : star (O.Q E) = O.Q E := by
  simp only [Q, star_mul, O.star_φ, O.star_G0 hE, mul_assoc]

/-- The eigenvalues `μⱼ` of `Q_E`, and `S(α,E) = ∑ αμⱼ²/(1+αμⱼ)`. -/
theorem exists_eigen {E : ℝ} (hE : 0 < E) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧
      (∀ i, O.Q E (b i) = (μ i : ℂ) • b i) ∧ (HasSum (fun i => μ i ^ 2) (hs (O.Q E)).toReal) ∧
      ∀ α, 0 ≤ α → HasSum (fun i => α * μ i ^ 2 / (1 + α * μ i)) (O.Sf α E) := by
  obtain ⟨ι, b, μ, hb⟩ := exists_eigenbasis (O.hs_Q hE) (O.star_Q hE)
  have hn : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
  have hμ : ∀ i, 0 ≤ μ i := fun i => by
    have h1 := O.re_inner_Q hE (b i)
    rw [hb, inner_smul_right, Complex.re_ofReal_mul, re_inner_self, hn] at h1
    simpa using h1
  refine ⟨ι, b, μ, hμ, hb, ?_, fun α hα => ?_⟩
  · refine (hasSum_norm_sq b (O.hs_Q hE)).congr_fun fun i => ?_
    rw [hb, norm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have hpos : ∀ i, 0 < 1 + α * μ i := fun i => by
      have := mul_nonneg hα (hμ i); linarith
    set A := O.φ * O.G α E * O.φ with hA
    have h1 : A + (α : ℂ) • (A * O.Q E) = O.Q E := by
      have h := O.G_eq' hα hE
      have h2 : A = O.Q E - (α : ℂ) • (A * O.Q E) := by
        rw [hA]
        conv_lhs => rw [h]
        simp only [Q, V, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      exact eq_sub_iff_add_eq.mp h2
    have h3 : ∀ i, A (b i) = ((μ i / (1 + α * μ i) : ℝ) : ℂ) • b i := fun i => by
      have h4 := congrArg (fun B : H →L[ℂ] H => B (b i)) h1
      simp only [add_ap, smul_ap, mul_ap, hb, map_smul] at h4
      have h5 : ((1 + α * μ i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos i).ne'
      have h6 : ((1 + α * μ i : ℝ) : ℂ) • A (b i) = (μ i : ℂ) • b i := by
        rw [← h4]; push_cast; module
      have h7 : A (b i) = ((1 + α * μ i : ℝ) : ℂ)⁻¹ • ((μ i : ℂ) • b i) := by
        rw [← h6, inv_smul_smul₀ h5]
      rw [h7, smul_smul]; congr 1; push_cast; ring
    have hφG := O.hs_φG hα hE
    have hA' : IsHS (O.G0 E * O.φ) := by
      have := (O.hs_φ hE).star
      rwa [star_mul, O.star_φ, O.star_G0 hE] at this
    have h8 : Tr (O.G0 E * O.V * O.G α E * O.V) = Tr (A * O.Q E) := by
      have e1 : O.G0 E * O.V * O.G α E * O.V
          = (O.G0 E * O.φ) * ((O.φ * O.G α E) * (O.φ * O.φ)) := by simp only [V, mul_assoc]
      have e2 : A * O.Q E = ((O.φ * O.G α E) * (O.φ * O.φ)) * (O.G0 E * O.φ) := by
        simp only [hA, Q, mul_assoc]
      rw [e1, e2, Tr_mul_comm_hs hA' (hφG.mul_right _)]
    have hTC : A * O.Q E ∈ TC H := mul_mem_TC (hφG.mul_right _) (O.hs_Q hE)
    have h9 := (Complex.hasSum_re (hasSum_Tr hTC b)).mul_left α
    rw [Sf, h8]
    refine h9.congr_fun fun i => ?_
    rw [mul_ap, hb, map_smul, h3, smul_smul, ← Complex.ofReal_mul, inner_smul_right,
      Complex.re_ofReal_mul, re_inner_self, hn]
    ring

end OpData

end

end BeatLieb
