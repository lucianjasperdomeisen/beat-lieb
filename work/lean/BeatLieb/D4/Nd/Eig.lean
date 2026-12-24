module

public import BeatLieb.D4.Nd.KRep
public import BeatLieb.D4.Cube

/-!
# The eigenvalues of the Birman–Schwinger operator in four dimensions

`Q_E = φ(-Δ+E)⁻¹φ` is not a Hilbert–Schmidt operator, but `Q_E³` is. If `μ_i` are its eigenvalues, then
`tr (GV)³ = ∑_i (μ_i/(1+aμ_i))³` for `G = (-Δ+aV+E)⁻¹`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate ENNReal
open BeatLieb.V2.Nd (dia dia_apply norm_sq_co)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ}

theorem eNorm_Fo (x : L2) : ‖Fo x‖ₑ = ‖x‖ₑ := by
  have : ‖Fo x‖ = ‖x‖ := (Lp.fourierTransformₗᵢ E4 ℂ).norm_map x
  rw [← ofReal_norm, this, ofReal_norm]

/-- the Fourier transform does not change the Hilbert–Schmidt norm -/
theorem hs_dia_Fo (A : H ν →L[ℂ] H ν) : hs (dia Fo * A) = hs A := by
  unfold hs hsSq
  refine tsum_congr fun i => ?_
  rw [mul_ap, eNorm_sq_co, eNorm_sq_co (A _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dia_apply, eNorm_Fo]

variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

section
variable {a E : ℝ} (ha : 0 ≤ a) (hE : 0 < E)
include ha hE

theorem hs_ZB (c : Option (Option (Fin 4))) : hs (h.op.Zc a E c * (h.op.φ * h.op.Ba a E))
    = ∑ b, ∫⁻ p, ‖h.op.Zc a E c (h.op.V (h.op.G a E (exV h b p)))‖ₑ ^ 2 := by
  rw [← hs_star, ← hs_dia_Fo]
  refine hs_kernelV fun u b => ?_
  have h1 : star (h.op.Zc a E c * (h.op.φ * h.op.Ba a E))
      = mF φ * (h.op.G a E * (h.op.V * star (h.op.Zc a E c))) := by
    simp only [star_mul, h.op.star_G ha hE, h.op.star_φ, OpD.Ba, OpD.V, mul_assoc]; rfl
  rw [h1, mul_ap, dia_apply, mul_ap]
  filter_upwards [Fo_mF_rep h ((h.op.G a E * (h.op.V * star (h.op.Zc a E c))) u) b] with p hp
  rw [hp, mul_ap, mul_ap, ← inner_star_left, h.op.star_G ha hE, ← inner_star_left, h.op.star_V,
    inner_star_right]

theorem sum_ZG (y : H ν) : ∑ c, ‖h.op.Zc a E c (h.op.V (h.op.G a E y))‖ ^ 2
    = (⟪y, g5 h a E y⟫).re := by
  rw [h.op.sum_norm_Zc ha hE]
  congr 1
  have h1 : g5 h a E y = h.op.G a E (h.op.V (h.op.G a E (h.op.V (h.op.G a E y)))) := rfl
  rw [h1]
  conv_rhs => rw [← inner_star_left, h.op.star_G ha hE, ← inner_star_left, h.op.star_V]

theorem sum_hs : ∑ c, hs (h.op.Zc a E c * (h.op.φ * h.op.Ba a E)) = ENNReal.ofReal (tW h a E) := by
  obtain ⟨hi, hW⟩ := tW_int_eq h ha hE
  have hn : ∀ b p, 0 ≤ (⟪exV h b p, g5 h a E (exV h b p)⟫).re := fun b p => by
    rw [← sum_ZG h ha hE]; exact Finset.sum_nonneg fun _ _ => by positivity
  simp only [hs_ZB h ha hE]
  rw [Finset.sum_comm, hW, ENNReal.ofReal_sum_of_nonneg fun b _ => integral_nonneg (hn b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm : ∀ c, Measurable fun p =>
      ‖h.op.Zc a E c (h.op.V (h.op.G a E (exV h b p)))‖ₑ ^ 2 := fun c => by
    have h1 : Continuous fun p => h.op.Zc a E c (h.op.V (h.op.G a E (exV h b p))) :=
      (h.op.Zc a E c).continuous.comp (h.op.V.continuous.comp
        ((h.op.G a E).continuous.comp (continuous_exV h b)))
    exact h1.eNorm.measurable.pow_const 2
  rw [← lintegral_finsetSum _ fun c _ => hm c,
    ofReal_integral_eq_lintegral_ofReal (hi b) (ae_of_all _ (hn b))]
  refine lintegral_congr fun p => ?_
  rw [← sum_ZG h ha hE, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem isHS_ZB (c : Option (Option (Fin 4))) : IsHS (h.op.Zc a E c * (h.op.φ * h.op.Ba a E)) := by
  have h1 : hs (h.op.Zc a E c * (h.op.φ * h.op.Ba a E)) ≤ ENNReal.ofReal (tW h a E) := by
    rw [← sum_hs h ha hE]
    exact Finset.single_le_sum (f := fun c => hs (h.op.Zc a E c * (h.op.φ * h.op.Ba a E)))
      (fun _ _ => zero_le) (Finset.mem_univ c)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1

end

theorem isHS_cube {E : ℝ} (hE : 0 < E) : IsHS (h.op.Q E * (h.op.Q E * h.op.Q E)) := by
  rw [h.op.Q_cube hE]
  refine Finset.sum_induction _ (fun A : H ν →L[ℂ] H ν => IsHS A) (fun _ _ h1 h2 => h1.add h2) ?_
    fun c _ => (isHS_ZB h le_rfl hE c).mul_left _
  simp [IsHS, hs, hsSq]

/-- **The eigenvalues of the Birman–Schwinger operator**: `tr (GV)³ = ∑ (μ_i/(1+aμ_i))³` -/
theorem exists_eig {E : ℝ} (hE : 0 < E) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (H ν)) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧
      (∀ i, h.op.Q E (b i) = (μ i : ℂ) • b i) ∧
      ∀ a, 0 ≤ a → HasSum (fun i => (μ i / (1 + a * μ i)) ^ 3) (tW h a E) := by
  obtain ⟨ι, b, μ, hμ, hb⟩ := exists_eigenbasis3 (h.op.star_Q hE) (h.op.re_inner_Q hE) (isHS_cube h hE)
  refine ⟨ι, b, μ, hμ, hb, fun a ha => ?_⟩
  have h1 := hasSum_sum (s := Finset.univ) fun c (_ : c ∈ Finset.univ) =>
    hasSum_norm_sq b (isHS_ZB h ha hE c)
  have h2 : ∑ c, (hs (h.op.Zc a E c * (h.op.φ * h.op.Ba a E))).toReal = tW h a E := by
    rw [← ENNReal.toReal_sum fun c _ => isHS_ZB h ha hE c, sum_hs h ha hE,
      ENNReal.toReal_ofReal (tW_nn h ha hE)]
  rw [h2] at h1
  refine h1.congr_fun fun i => ?_
  exact (h.op.sum_norm_ZB ha hE (b.orthonormal.1 i) (h.op.Ba_eig ha hE (hμ i) (hb i))).symm

end

end BeatLieb.D4.Nd
