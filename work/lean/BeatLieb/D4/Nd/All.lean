module

public import BeatLieb.D4.Nd.Four
public import BeatLieb.D4.Nd.LWG
public import BeatLieb.D4.Nd.Cplx

/-!
# The bound without a field in all dimensions `d ≥ 4`

**Theorem 2 of `proof6.tex`.** `N(V) ≤ β₀ L_cl(d) ∫ tr V^(d/2)` with `β₀ = 197649938375553/(5·10¹³) = 3.95299…` for
scalar and operator-valued potentials. For `d ≥ 5` the sharp Lieb–Thirring inequality of Laptev and Weidl for the
exponent `2` in dimension `d - 4` is assumed (`LaptevWeidlAt` in `D4/Nd/StatG.lean`). For `d = 4` nothing is
assumed (`D4/Nd/Four.lean`).
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real
open BeatLieb.V2.Nd (NOp trp Lcl Lcl_nonneg BdG BdS bdG_of_bdS scalar_of_bdG op_of_bdG LaptevWeidlAt lwg liftg
  four_pi_pos NOpC trpC opC_of_bdG)
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

/-- `L_cl(0,m) L_cl(m/2,k) = L_cl(0,m+k)` -/
theorem Lcl_mulg (m k : ℕ) : Lcl 0 m * Lcl (m / 2) k = Lcl 0 (m + k) := by
  have h1 : (4 * π) ^ (((m + k : ℕ) : ℝ) / 2) = (4 * π) ^ (m / 2 : ℝ) * (4 * π) ^ (k / 2 : ℝ) := by
    rw [← rpow_add four_pi_pos]; congr 1; push_cast; ring
  have h2 : (0 : ℝ) + 1 + m / 2 = m / 2 + 1 := by ring
  have h4 : (0 : ℝ) + 1 + ((m + k : ℕ) : ℝ) / 2 = m / 2 + 1 + k / 2 := by push_cast; ring
  have h5 : Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h6 : Gamma ((m : ℝ) / 2 + 1 + k / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h7 : (4 * π) ^ (m / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos four_pi_pos _).ne'
  have h8 : (4 * π) ^ (k / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos four_pi_pos _).ne'
  rw [Lcl, Lcl, Lcl, h1, h2, h4]
  field_simp

/-- **Lifting.** A bound with the factor `b` in dimension `m` gives the bound with the same factor in every
dimension `d ≥ m`, if the inequality of Laptev and Weidl holds for the exponent `m/2`. -/
theorem bdG_lift {m d : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : 0 ≤ b) (h0 : BdG m (b * Lcl 0 m)) (hd : m ≤ d)
    (h : m + 1 ≤ d → LaptevWeidlAt (m / 2) (d - m)) : BdG d (b * Lcl 0 d) := by
  rcases Nat.eq_or_lt_of_le hd with h1 | h1
  · subst h1; exact h0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have h2 := h h1
    rw [Nat.add_sub_cancel_left] at h2
    have hκ : 0 ≤ b * Lcl 0 m := mul_nonneg hb (Lcl_nonneg le_rfl m)
    have h4 : BdS (m + k) (b * Lcl 0 m * Lcl (m / 2) k) :=
      liftg (by omega) hκ h0 (lwg (by omega) h2)
    rw [mul_assoc, Lcl_mulg] at h4
    exact bdG_of_bdS (by omega) (mul_nonneg hb (Lcl_nonneg le_rfl _)) h4

theorem beta0_pos : 0 < beta0 := by norm_num [beta0]

theorem beta0_Lcl_pos (d : ℕ) : 0 < beta0 * Lcl 0 d := by
  have h1 : 0 < Gamma (0 + 1 + (d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have h2 := beta0_pos
  rw [Lcl, zero_add, Gamma_one]
  rw [zero_add] at h1
  positivity

variable {d : ℕ}

/-- matrix-valued potentials -/
theorem bdG_all (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidlAt 2 (d - 4)) : BdG d (beta0 * Lcl 0 d) := by
  refine bdG_lift (by norm_num) beta0_pos.le bdG4 hd fun h => ?_
  rw [show (((4 : ℕ) : ℝ) / 2) = 2 by norm_num]
  exact hLW h

/-- **Theorem 2 of `proof6.tex`, scalar potentials**: `N(V) ≤ β₀ L_cl(d) ∫ V₊^(d/2)` if `d ≥ 4`,
`V₊ ∈ L^(d/2)` and `V₋ ∈ L¹_loc`. -/
theorem theorem2a (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidlAt 2 (d - 4))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (V2.Nd.N V : ℝ≥0∞) ≤ ENNReal.ofReal (beta0 * Lcl 0 d * ∫ x, max (V x) 0 ^ (d / 2 : ℝ)) :=
  scalar_of_bdG (by omega) (beta0_Lcl_pos d).le (bdG_all hd hLW) V hplus hminus

/-- **Theorem 2 of `proof6.tex`, operator-valued potentials**: `N(V) ≤ β₀ L_cl(d) ∫ tr V(x)^(d/2) dx` if `d ≥ 4`,
the values of `V` are operators `≥ 0` on a separable real Hilbert space `G` and `V` is weakly measurable. (If the
integral is infinite, the bound says nothing.) -/
theorem theorem2b (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidlAt 2 (d - 4))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (V : EuclideanSpace ℝ (Fin d) → G →L[ℝ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => ⟪f, V x g⟫_ℝ) volume) :
    (NOp V : ℝ≥0∞) ≤ ENNReal.ofReal (beta0 * Lcl 0 d) * ∫⁻ x, trp (d / 2) (V x) :=
  op_of_bdG (by omega) (beta0_Lcl_pos d) (bdG_all hd hLW) V hV hm

/-- **Theorem 2 of `proof6.tex`, operator-valued potentials, complex Hilbert spaces** -/
theorem theorem2b_complex (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidlAt 2 (d - 4))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (V : EuclideanSpace ℝ (Fin d) → G →L[ℂ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => inner ℂ f (V x g)) volume) :
    (NOpC V : ℝ≥0∞) ≤ ENNReal.ofReal (beta0 * Lcl 0 d) * ∫⁻ x, trpC (d / 2) (V x) :=
  opC_of_bdG (by omega) (beta0_Lcl_pos d) (bdG_all hd hLW) V hV hm

end

end BeatLieb.D4.Nd
