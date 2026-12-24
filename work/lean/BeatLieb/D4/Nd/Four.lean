module

public import BeatLieb.D4.Nd.Smooth4
public import BeatLieb.Nd.FinP
public import BeatLieb.Nd.BdAll
public import BeatLieb.Nd.Tr

/-!
# The bound without a field in four dimensions

`N(V) ≤ β₀ L_cl(4) ∫ tr V²` with `β₀ = 3.95300…` and `L_cl(4) = 1/(32π²)`, for scalar, matrix-valued and
operator-valued potentials. Nothing is assumed. The notions `N`, `NOp`, `trp` and `Lcl` are defined in
`Nd/Stat.lean`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real
open BeatLieb.V2.Nd (NOp trp Lcl BdG bdG_of_bdS scalar_of_bdG op_of_bdG tp tp_eq ev ev_nonneg
  isPositive_matrix trp_matrix integrable_tp tp_nonneg)
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

/-- `β₀ = 197649938375553/(5·10¹³) = 3.95299…` -/
def beta0 : ℝ := 197649938375553 / 50000000000000

theorem beta0_bounds : 3.95299 < beta0 ∧ beta0 < 3.953 := by constructor <;> norm_num [beta0]

/-- `L_cl(4) = 1/(32π²)` -/
theorem Lcl_four : Lcl 0 4 = 1 / (32 * π ^ 2) := by
  have h1 : (4 * π) ^ (((4 : ℕ) : ℝ) / 2) = 16 * π ^ 2 := by
    rw [show (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
  have h2 : Gamma ((0 : ℝ) + 1 + ((4 : ℕ) : ℝ) / 2) = 2 := by
    have := Gamma_nat_eq_factorial 2
    rw [show ((0 : ℝ) + 1 + ((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) + 1 by norm_num, this]
    norm_num [Nat.factorial]
  rw [Lcl, h1, h2, zero_add, Gamma_one]
  ring

/-- the bound for matrix-valued `V = S²`, `S ∈ L⁴` -/
theorem bdG4 : BdG 4 (beta0 * Lcl 0 4) := by
  have e : beta0 * Lcl 0 4 = One.beta0 / (32 * π ^ 2) := by rw [Lcl_four, beta0, One.beta0]; ring
  rw [e]
  exact bdG_of_bdS (by norm_num) (by rw [One.beta0]; positivity) bdS4

/-- **Theorem 2 of `proof6.tex` for `d = 4`**: `N(V) ≤ β₀/(32π²) ∫ V₊²` if `V₊ ∈ L²(ℝ⁴)` and
`V₋ ∈ L¹_loc`. -/
theorem theorem2_four (V : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) 2 volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (V2.Nd.N V : ℝ≥0∞) ≤ ENNReal.ofReal (beta0 / (32 * π ^ 2) * ∫ x, max (V x) 0 ^ 2) := by
  have e1 : (((4 : ℕ) : ℝ≥0∞) / 2) = 2 := by
    rw [show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num)
      (by norm_num)]
  have h := scalar_of_bdG (d := 4) (by norm_num)
    (by rw [Lcl_four, beta0]; positivity) bdG4 V (by rw [e1]; exact hplus) hminus
  have e2 : (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [e2, rpow_natCast] at h
  rwa [Lcl_four, mul_one_div] at h

/-- **Theorem 2 of `proof6.tex` for `d = 4`, operator-valued potentials**: `N(V) ≤ β₀/(32π²) ∫ tr V(x)² dx`
if the values of `V` are operators `≥ 0` on a separable real Hilbert space `G` and `V` is weakly
measurable. (If the integral is infinite, the bound says nothing.) -/
theorem theorem2_four_op {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (V : EuclideanSpace ℝ (Fin 4) → G →L[ℝ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => ⟪f, V x g⟫_ℝ) volume) :
    (NOp V : ℝ≥0∞) ≤ ENNReal.ofReal (beta0 / (32 * π ^ 2)) * ∫⁻ x, trp 2 (V x) := by
  have h := op_of_bdG (d := 4) (by norm_num) (by rw [Lcl_four, beta0]; positivity) bdG4 V hV hm
  have e2 : (((4 : ℕ) : ℝ) / 2) = 2 := by norm_num
  rwa [Lcl_four, mul_one_div, e2] at h

end

end BeatLieb.D4.Nd
