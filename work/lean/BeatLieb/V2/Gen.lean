module

public import BeatLieb.V2.CntR
public import BeatLieb.Theorem1

/-!
# From test functions to general potentials

The same argument as in `General.lean` and `Main.lean`, for a bound with an arbitrary constant.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory SchwartzMap Real Filter Topology Set
open scoped ComplexConjugate ENNReal LineDeriv ContDiff Gradient
open Complex (I)

noncomputable section

/-- the bound with constant `κ` for `V = φ²` with a test function `φ` -/
def Bd (κ : ℝ) : Prop := ∀ {φ : E3 → ℂ}, RT φ → ∀ {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] 𝓢(E3, ℂ)) {E₀ : ℝ},
  0 < E₀ → (∀ c, c ≠ 0 → ∑ j, ‖em (∂_{ej j} (u c))‖ ^ 2 + E₀ * ‖em (u c)‖ ^ 2
    < ‖mulOp φ (em (u c))‖ ^ 2) → (n : ℝ) ≤ κ * intV32 φ

variable {ψ : E3 → ℝ} (hψ : MemLp ψ 3 (volume : Measure E3))

/-- **The bound for `V = ψ²`, `ψ ∈ L³`**, on spaces of Schwartz functions with
`∫|∇u|² < ∫V|u|²`. -/
theorem count_L3' {κ : ℝ} (hκ : 0 ≤ κ) (hB : Bd κ) {n : ℕ}
    (U : (Fin n → ℂ) →ₗ[ℂ] 𝓢(E3, ℂ))
    (hU : ∀ c, c ≠ 0 → ∑ j, ‖em (∂_{ej j} (U c))‖ ^ 2 < ‖Wlin hψ (U c)‖ ^ 2) :
    (n : ℝ) ≤ κ * ∫ x, ‖ψ x‖ ^ 3 := by
  obtain ⟨ε, hε, E, hE, hst⟩ := stab (Wlin hψ ∘ₗ U) (emL ∘ₗ U)
    (fun j => emL ∘ₗ (LineDeriv.lineDerivOpCLM ℂ 𝓢(E3, ℂ) (ej j)).toLinearMap ∘ₗ U) hU
  -- `‖U c‖₆ ≤ κ‖c‖`
  let T : (Fin n → ℂ) →L[ℂ] Lp ℂ 6 (volume : Measure E3) := LinearMap.toContinuousLinearMap
    ((toLpCLM ℂ (E := E3) ℂ 6 volume).toLinearMap ∘ₗ U)
  have hT : ∀ c, (eLpNorm (U c) 6 volume).toReal ≤ ‖T‖ * ‖c‖ := fun c => by
    have h1 := T.le_opNorm c
    have h2 : ‖T c‖ = (eLpNorm (U c) 6 volume).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae ((U c).coeFn_toLp (p := 6) (by norm_num) volume)
    rwa [h2] at h1
  set a := (eLpNorm ψ 3 volume).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ κ := hκ
  -- the bound for a test function close to `ψ`
  have key : ∀ η : ℝ, 0 < η → η * ‖T‖ ≤ ε → (n : ℝ) ≤ κ * (a + η) ^ 3 := by
    intro η hη hηT
    obtain ⟨g, hg1, hg2, hg3⟩ := hψ.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hη
    let φ : E3 → ℂ := fun x => (g x : ℂ)
    have hφ : RT φ := by
      refine ⟨⟨Complex.ofRealCLM.contDiff.comp hg2, ?_⟩, fun x => Complex.conj_ofReal _⟩
      exact hg1.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have hgm : MemLp g 3 (volume : Measure E3) := hg2.continuous.memLp_of_hasCompactSupport hg1
    have hdiff : (eLpNorm (fun x => φ x - ψ x) 3 volume).toReal ≤ η := by
      have h1 : eLpNorm (fun x => φ x - ψ x) 3 (volume : Measure E3) = eLpNorm (ψ - g) 3 volume := by
        refine eLpNorm_congr_norm_ae ((hφ.sc.memLp 3).sub hψ.ofReal).aestronglyMeasurable
          (hψ.sub hgm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        simp only [φ, Pi.sub_apply]
        rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      rw [h1]
      exact ENNReal.toReal_le_of_le_ofReal hη.le hg3
    have h2 := hst ((mulOp φ).toLinearMap ∘ₗ emL ∘ₗ U) (fun c => by
      refine (norm_Wlin_sub hψ hφ (U c)).trans ?_
      calc _ ≤ η * (‖T‖ * ‖c‖) := mul_le_mul hdiff (hT c) ENNReal.toReal_nonneg hη.le
        _ = η * ‖T‖ * ‖c‖ := by ring
        _ ≤ ε * ‖c‖ := by gcongr)
    have h3 := hB hφ U hE h2
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have h4 : intV32 φ = (eLpNorm g 3 volume).toReal ^ 3 := by
      rw [cube_norm hgm, intV32]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [φ, Complex.norm_real]
    rw [h4]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 3
    have h5 : eLpNorm g 3 (volume : Measure E3) ≤ eLpNorm ψ 3 volume + eLpNorm (ψ - g) 3 volume := by
      have h6 : g = ψ - (ψ - g) := by abel
      nth_rewrite 1 [h6]
      exact eLpNorm_sub_le (by norm_num)
    have h7 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hψ.eLpNorm_ne_top, (hψ.sub hgm).eLpNorm_ne_top⟩) h5
    rw [ENNReal.toReal_add hψ.eLpNorm_ne_top (hψ.sub hgm).eLpNorm_ne_top] at h7
    exact h7.trans (add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal hη.le hg3))
  rw [← cube_norm hψ, ← ha]
  have hlim : Tendsto (fun η : ℝ => κ * (a + η) ^ 3) (𝓝[>] 0)
      (𝓝 (κ * (a + 0) ^ 3)) := by
    have : Continuous fun η : ℝ => κ * (a + η) ^ 3 := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  have h8 : 0 < ε / (‖T‖ + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT h8] with η hη
  refine key η hη.1 ?_
  calc η * ‖T‖ ≤ ε / (‖T‖ + 1) * (‖T‖ + 1) := by
        refine mul_le_mul hη.2 (by linarith) (norm_nonneg _) h8.le
    _ = ε := by field_simp

/-- Let `V₋ ∈ L¹_loc`, `∫V₊^(3/2) < ∞`. Every space `S` of real test functions on which
`∫|∇u|² < ∫Vu²` (`u ≠ 0`) is finite-dimensional, with `dim S ≤ κ ∫V₊^(3/2)`. -/
theorem clr_of_bd {κ : ℝ} (hκ : 0 ≤ κ) (hB : Bd κ) {V : E3 → ℝ}
    (hV : LocallyIntegrable V volume)
    (hVp : Integrable (fun x => max (V x) 0 ^ (3 / 2 : ℝ)) (volume : Measure E3))
    (S : Submodule ℝ (E3 → ℝ)) (hS : ∀ u ∈ S, ContDiff ℝ ∞ u ∧ HasCompactSupport u)
    (hlt : ∀ u ∈ S, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, V x * u x ^ 2) :
    FiniteDimensional ℝ S ∧ (Module.finrank ℝ S : ℝ)
      ≤ κ * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) := by
  -- `ψ = √V₊ ∈ L³`
  let ψ : E3 → ℝ := fun x => √(max (V x) 0)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => sqrt_nonneg _
  have hψ2 : ∀ x, ψ x ^ 2 = max (V x) 0 := fun x => sq_sqrt (le_max_right _ _)
  have hVm : AEStronglyMeasurable V (volume : Measure E3) := hV.aestronglyMeasurable
  have hψm : AEStronglyMeasurable ψ (volume : Measure E3) :=
    continuous_sqrt.comp_aestronglyMeasurable (hVm.sup aestronglyMeasurable_const)
  have hψ3 : ∀ x, ‖ψ x‖ ^ 3 = max (V x) 0 ^ (3 / 2 : ℝ) := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 x), ← rpow_natCast]
    simp only [ψ]
    rw [sqrt_eq_rpow, ← rpow_mul (le_max_right _ _)]
    norm_num
  have hψ : MemLp ψ 3 (volume : Measure E3) := by
    rw [← integrable_norm_rpow_iff hψm (by norm_num) (by norm_num)]
    refine hVp.congr (Eventually.of_forall fun x => ?_)
    simp only [← hψ3 x, ← rpow_natCast]
    norm_num
  have hloc : LocallyIntegrable (fun x => ψ x ^ 2) (volume : Measure E3) := by
    refine hV.mono (hψm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [hψ2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  -- the inequality with `V₊`
  have hTR : ∀ u ∈ S, TR u := fun u hu => ⟨(hS u hu).1, (hS u hu).2⟩
  have hle : ∀ u ∈ S, u ≠ 0 → ∫ x, ‖∇ u x‖ ^ 2 < ∫ x, ψ x ^ 2 * u x ^ 2 := fun u hu h0 => by
    refine (hlt u hu h0).trans_le (integral_mono ((hTR u hu).int_weight hV)
      ((hTR u hu).int_weight hloc) fun x => ?_)
    simp only [hψ2]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hle' : ∀ u ∈ S, ∫ x, ‖∇ u x‖ ^ 2 ≤ ∫ x, ψ x ^ 2 * u x ^ 2 := fun u hu => by
    by_cases h0 : u = 0
    · have h1 : ∇ (0 : E3 → ℝ) = 0 := by
        funext x; simp [gradient]
      rw [h0, h1]; simp
    · exact (hle u hu h0).le
  have hconst : 0 ≤ κ * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) :=
    mul_nonneg hκ
      (integral_nonneg fun x => rpow_nonneg (le_max_right _ _) _)
  -- linearly independent families
  have key : ∀ s : Finset S, (LinearIndependent ℝ fun i : s => (i : S)) →
      (s.card : ℝ) ≤ κ * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ) := by
    intro s hs
    let e := s.equivFin.symm
    let v : Fin s.card → S := fun i => (e i : S)
    have hv : LinearIndependent ℝ v := hs.comp e e.injective
    have hcs : ∀ i, HasCompactSupport fun x => (((v i : E3 → ℝ) x : ℝ) : ℂ) := fun i =>
      (hTR _ (v i).2).supp.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    let w : Fin s.card → 𝓢(E3, ℂ) := fun i =>
      (hcs i).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hTR _ (v i).2).smooth)
    have h1 := count_L3' hψ hκ hB (Fintype.linearCombination ℂ w) (fun c hc => by
      let p : S := ∑ i, (c i).re • v i
      let q : S := ∑ i, (c i).im • v i
      have hf : ∀ x, Fintype.linearCombination ℂ w c x
          = (((p : E3 → ℝ) x : ℝ) : ℂ) + (((q : E3 → ℝ) x : ℝ) : ℂ) * I := fun x => by
        have e1 : Fintype.linearCombination ℂ w c x = ∑ i, c i * (((v i : E3 → ℝ) x : ℝ) : ℂ) := by
          rw [Fintype.linearCombination_apply]
          simp only [sum_apply]
          rfl
        have e2 : ∀ d : Fin s.card → ℝ, ((∑ i, d i • v i : S) : E3 → ℝ) x
            = ∑ i, d i * (v i : E3 → ℝ) x := fun d => by
          simp [Finset.sum_apply]
        rw [e1, e2, e2]
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        nth_rewrite 1 [← Complex.re_add_im (c i)]
        ring
      have hpq : (p : E3 → ℝ) ≠ 0 ∨ (q : E3 → ℝ) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hp0 : p = 0 := Subtype.ext hcon.1
        have hq0 : q = 0 := Subtype.ext hcon.2
        have h2 := Fintype.linearIndependent_iff.mp hv _ hp0
        have h3 := Fintype.linearIndependent_iff.mp hv _ hq0
        exact hc (funext fun i => Complex.ext (h2 i) (h3 i))
      rw [(hTR _ p.2).dir_combo (hTR _ q.2) hf, (hTR _ p.2).pot_combo (hTR _ q.2) hψ hloc hf]
      rcases hpq with h2 | h2
      · exact add_lt_add_of_lt_of_le (hle _ p.2 h2) (hle' _ q.2)
      · exact add_lt_add_of_le_of_lt (hle' _ p.2) (hle _ q.2 h2))
    refine h1.trans (le_of_eq ?_)
    congr 1
    exact integral_congr_ae (Eventually.of_forall hψ3)
  have hrank : Module.rank ℝ S
      ≤ (⌊κ * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)⌋₊ : ℕ) :=
    rank_le fun s hs => Nat.le_floor (key s hs)
  refine ⟨Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0), ?_⟩
  have h2 := Module.finrank_le_of_rank_le hrank
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le hconst)

/-- the final form, with `N(V)` from `Theorem1.lean` -/
theorem N_of_bd {κ : ℝ} (hκ : 0 ≤ κ) (hB : Bd κ) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (κ * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) :=
  N_le (mul_nonneg hκ (int_nonneg V)) fun M hM =>
    clr_of_bd hκ hB (hyp hplus hminus).1 (hyp hplus hminus).2 M hM.1 hM.2

end

end BeatLieb.V2
