module

public import BeatLieb.Mag.Sm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Domination of Hilbert–Schmidt norms

If `|f| ≤ Re h` implies `|B f| ≤ Re (P h)`, then `∑ ‖B w_k‖² ≤ (dim F) ∑ ‖P e_i‖²` for every orthonormal
family `w` in `L²(ℝ^d; F)` and every Hilbert basis `e` of `L²(ℝ^d; ℂ)`. No integral kernels are used.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory
open scoped InnerProduct ENNReal

noncomputable section

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the scalar space -/
abbrev Ls (d : ℕ) := Lp ℂ 2 (volume : Measure (Rd d))

omit [InnerProductSpace ℂ F] in
theorem eNorm_sq_Lp (f : Lp F 2 (volume : Measure (Rd d))) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem eNorm_sq_eq {W : Type*} [NormedAddCommGroup W] (y : W) : ‖y‖ₑ ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem norm_sum_smul_sq {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (s : Finset ι)
    (c : ι → ℂ) (y : ι → W) : ‖∑ i ∈ s, c i • y i‖ ^ 2 ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, c i • y i‖ ≤ ∑ i ∈ s, ‖c i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_smul _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- the bound at a point for a scalar operator -/
theorem ptw {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Ls d)) (P : Ls d →L[ℂ] Ls d) (g : Ls d) :
    ∀ᵐ x, ‖P g x‖ₑ ^ 2 ≤ ENNReal.ofReal (‖g‖ ^ 2) * ∑' i, ‖P (e i) x‖ₑ ^ 2 := by
  have h1 : HasSum (fun i => e.repr g i • P (e i)) (P g) := by
    have := (e.hasSum_repr g).mapL P
    simpa only [map_smul] using this
  have h2 : Tendsto (fun s : Finset ι => ∑ i ∈ s, e.repr g i • P (e i)) atTop (𝓝 (P g)) := h1
  obtain ⟨ns, -, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae'
  have h4 : ∀ᵐ x, ∀ s : Finset ι, (∑ i ∈ s, e.repr g i • P (e i) : Ls d) x
      = ∑ i ∈ s, e.repr g i • P (e i) x := by
    refine ae_all_iff.2 fun s => ?_
    have h5 : ∀ᵐ x, ∀ i, (e.repr g i • P (e i) : Ls d) x = e.repr g i • P (e i) x :=
      ae_all_iff.2 fun i => Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_finsetSum s fun i => e.repr g i • P (e i), h5] with x h6 h7
    rw [h6, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h7 i
  filter_upwards [h3, h4] with x h5 h6
  have h7 : Tendsto (fun k => ‖(∑ i ∈ ns k, e.repr g i • P (e i) : Ls d) x‖ₑ ^ 2) atTop (𝓝 (‖P g x‖ₑ ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp h5)
  refine le_of_tendsto' h7 fun k => ?_
  rw [h6, eNorm_sq_eq]
  have h8 : ∑ i ∈ ns k, ‖e.repr g i‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have := e.orthonormal.sum_inner_products_le g (s := ns k)
    simpa only [e.repr_apply_apply] using this
  calc _ ≤ ENNReal.ofReal ((∑ i ∈ ns k, ‖e.repr g i‖ ^ 2) * ∑ i ∈ ns k, ‖P (e i) x‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (norm_sum_smul_sq _ _ _)
    _ ≤ ENNReal.ofReal (‖g‖ ^ 2 * ∑ i ∈ ns k, ‖P (e i) x‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h8 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = ENNReal.ofReal (‖g‖ ^ 2) * ∑ i ∈ ns k, ‖P (e i) x‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        simp_rw [eNorm_sq_eq]
    _ ≤ _ := by gcongr; exact sum_le_tsum _

/-- the Hilbert–Schmidt norm in finite dimensions -/
theorem hs_fin [FiniteDimensional ℂ F] {n : ℕ} (y : Fin n → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ c : Fin n → ℂ, ‖∑ k, c k • y k‖ ^ 2 ≤ r * ∑ k, ‖c k‖ ^ 2) :
    ∑ k, ‖y k‖ ^ 2 ≤ Module.finrank ℂ F * r := by
  set f := stdOrthonormalBasis ℂ F
  have h1 : ∀ j, ∑ k, ‖⟪f j, y k⟫‖ ^ 2 ≤ r := by
    intro j
    set s := ∑ k, ‖⟪f j, y k⟫‖ ^ 2 with hs
    have h0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 := h fun k => (starRingEnd ℂ) ⟪f j, y k⟫
    simp only [RCLike.norm_conj] at h2
    rw [← hs] at h2
    have h3 : ⟪f j, ∑ k, (starRingEnd ℂ) ⟪f j, y k⟫ • y k⟫ = ((s : ℝ) : ℂ) := by
      rw [inner_sum, hs, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h4 : s ≤ ‖∑ k, (starRingEnd ℂ) ⟪f j, y k⟫ • y k‖ := by
      have h5 := norm_inner_le_norm (𝕜 := ℂ) (f j) (∑ k, (starRingEnd ℂ) ⟪f j, y k⟫ • y k)
      rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, f.norm_eq_one, one_mul] at h5
      exact h5
    have h6 : s ^ 2 ≤ r * s := (pow_le_pow_left₀ h0 h4 2).trans h2
    rcases h0.eq_or_lt with h7 | h7
    · rw [← h7]; exact hr
    · nlinarith
  calc ∑ k, ‖y k‖ ^ 2 = ∑ k, ∑ j, ‖⟪f j, y k⟫‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ => (f.sum_sq_norm_inner_right (y k)).symm
    _ = ∑ j, ∑ k, ‖⟪f j, y k⟫‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : Fin (Module.finrank ℂ F), r := Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by simp

/-- **domination of the Hilbert–Schmidt norms** -/
theorem hs_dom [FiniteDimensional ℂ F] {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Ls d))
    {B : Lp F 2 (volume : Measure (Rd d)) →L[ℂ] Lp F 2 (volume : Measure (Rd d))} {P : Ls d →L[ℂ] Ls d}
    (hBP : ∀ f h, Le f h → Le (B f) (P h)) (hP : ∑' i, ‖P (e i)‖ₑ ^ 2 ≠ ∞) {n : ℕ}
    {w : Fin n → Lp F 2 (volume : Measure (Rd d))} (hw : Orthonormal ℂ w) :
    ∑ k, ‖B (w k)‖ₑ ^ 2 ≤ (Module.finrank ℂ F : ℝ≥0∞) * ∑' i, ‖P (e i)‖ₑ ^ 2 := by
  set ρ : Rd d → ℝ≥0∞ := fun x => ∑' i, ‖P (e i) x‖ₑ ^ 2 with hρ
  have hm : ∀ i, AEMeasurable (fun x => ‖P (e i) x‖ₑ ^ 2) volume := fun i =>
    (Lp.aestronglyMeasurable (P (e i))).eNorm.pow_const 2
  have h1 : ∫⁻ x, ρ x = ∑' i, ‖P (e i)‖ₑ ^ 2 := by
    rw [hρ, lintegral_tsum hm]
    exact tsum_congr fun i => (eNorm_sq_Lp _).symm
  have hρm : AEMeasurable ρ volume := AEMeasurable.tsum hm
  have h2 : ∀ᵐ x, ρ x < ∞ := ae_lt_top' hρm (by rw [h1]; exact hP)
  -- the bound for the linear combinations
  have h3 : ∀ c : Fin n → ℂ, ∀ᵐ x, ‖∑ k, c k • B (w k) x‖ₑ ^ 2
      ≤ ENNReal.ofReal (∑ k, ‖c k‖ ^ 2) * ρ x := by
    intro c
    set f := ∑ k, c k • w k with hf
    have h4 : ‖ab f‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 := by
      rw [norm_ab, ← re_self, hf, hw.inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h5 : B f = ∑ k, c k • B (w k) := by rw [hf, map_sum]; simp_rw [map_smul]
    have h6 : ∀ᵐ x, ∀ k, (c k • B (w k) : Lp F 2 (volume : Measure (Rd d))) x = c k • B (w k) x :=
      ae_all_iff.2 fun k => Lp.coeFn_smul _ _
    have h7 := hBP f (ab f) (le_ab f)
    filter_upwards [ptw e P (ab f), h7, h6,
      Lp.coeFn_finsetSum Finset.univ fun k => c k • B (w k)] with x h8 h9 h10 h11
    have h12 : B f x = ∑ k, c k • B (w k) x := by
      rw [h5, h11, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => h10 k
    rw [← h12, ← h4]
    refine le_trans ?_ h8
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h9.trans (Complex.re_le_norm _))
  have h4 : ∀ᵐ x, ∀ m : ℕ, ‖∑ k, TopologicalSpace.denseSeq (Fin n → ℂ) m k • B (w k) x‖ₑ ^ 2
      ≤ ENNReal.ofReal (∑ k, ‖TopologicalSpace.denseSeq (Fin n → ℂ) m k‖ ^ 2) * ρ x :=
    ae_all_iff.2 fun m => h3 _
  -- the bound at a point
  have h5 : ∀ᵐ x, ∑ k, ‖B (w k) x‖ₑ ^ 2 ≤ (Module.finrank ℂ F : ℝ≥0∞) * ρ x := by
    filter_upwards [h2, h4] with x h6 h7
    have h8 : ∀ c : Fin n → ℂ, ‖∑ k, c k • B (w k) x‖ ^ 2 ≤ (ρ x).toReal * ∑ k, ‖c k‖ ^ 2 := by
      refine isClosed_property (TopologicalSpace.denseRange_denseSeq (Fin n → ℂ)) ?_ fun m => ?_
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · have h9 := h7 m
        rw [eNorm_sq_eq, ← ENNReal.ofReal_toReal h6.ne, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm] at h9
        exact h9
    have h10 := hs_fin (fun k => B (w k) x) ENNReal.toReal_nonneg h8
    have h11 := ENNReal.ofReal_le_ofReal h10
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal h6.ne, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at h11
    simpa only [eNorm_sq_eq] using h11
  calc ∑ k, ‖B (w k)‖ₑ ^ 2 = ∑ k, ∫⁻ x, ‖B (w k) x‖ₑ ^ 2 := Finset.sum_congr rfl fun k _ => eNorm_sq_Lp _
    _ = ∫⁻ x, ∑ k, ‖B (w k) x‖ₑ ^ 2 := (lintegral_finsetSum' _ fun k _ =>
        (Lp.aestronglyMeasurable (B (w k))).eNorm.pow_const 2).symm
    _ ≤ ∫⁻ x, (Module.finrank ℂ F : ℝ≥0∞) * ρ x := lintegral_mono_ae h5
    _ = _ := by rw [lintegral_const_mul'' _ hρm, h1]

end

end BeatLieb.Mag
