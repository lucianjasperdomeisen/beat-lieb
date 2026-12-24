module

public import BeatLieb.Nd.FinP
public import BeatLieb.Nd.Tr

/-!
# The theorems of `proof4.tex`

* `theorem1a`, `theorem1b`: Theorem 1. For `d ≥ 4` they assume the sharp Lieb–Thirring inequality of
  Laptev and Weidl in dimension `d - 3` (`LaptevWeidl` in `Nd/Stat.lean`). Everything else is proved.
* `theorem1a_three`, `theorem1b_three`: Theorem 1 for `d = 3`. Here nothing is assumed.
* `theorem2`: Theorem 2. Nothing is assumed.

The notions `N`, `NOp`, `trp`, `Lcl` and `LaptevWeidl` are defined in `Nd/Stat.lean`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

/-! ### The constants -/

/-- `β = 31653π/20000 = 4.97204…` -/
def beta : ℝ := 31653 * π / 20000

theorem beta_bounds : 4.97204 < beta ∧ beta < 4.97205 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor <;> rw [beta] <;> linarith

/-- `L_cl(d) = L_cl(0,d) = 1 / ((4π)^(d/2) Γ(1+d/2))` -/
theorem Lcl_zero (d : ℕ) : Lcl 0 d = 1 / ((4 * π) ^ (d / 2 : ℝ) * Gamma (1 + d / 2)) := by
  rw [Lcl, zero_add, Gamma_one]

/-- `L_cl(3) = 1/(6π²)` -/
theorem Lcl_zero_three : Lcl 0 3 = 1 / (6 * π ^ 2) := by
  have h := beta_Lcl
  have hp := pi_pos
  have h2 : 31653 * π / 20000 * (1 / (6 * π ^ 2)) = 1.0551 / (4 * π) := by
    field_simp; norm_num
  exact mul_left_cancel₀ (by positivity : 31653 * π / 20000 ≠ 0) (h.trans h2.symm)

/-- `β L_cl(3) = 10551/(40000π)` -/
theorem beta_Lcl_three : beta * Lcl 0 3 = 10551 / (40000 * π) := by
  have hp := pi_pos
  rw [beta, Lcl_zero_three]
  field_simp; norm_num

theorem beta_Lcl_pos (d : ℕ) : 0 < beta * Lcl 0 d := by
  rw [beta, Lcl_zero]
  have h1 : 0 < Gamma (1 + d / 2) := Gamma_pos_of_pos (by positivity)
  positivity

/-! ### Theorem 1 -/

variable {d : ℕ}

/-- **Theorem 1(a)**: `N(V) ≤ β L_cl(d) ∫ V₊^(d/2)` if `V₊ ∈ L^(d/2)` and `V₋ ∈ L¹_loc`. -/
theorem theorem1a (hd : 3 ≤ d) (hLW : 4 ≤ d → LaptevWeidl (d - 3))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (beta * Lcl 0 d * ∫ x, max (V x) 0 ^ (d / 2 : ℝ)) :=
  scalar_of_bdG hd (beta_Lcl_pos d).le (bdG_all hd hLW) V hplus hminus

/-- **Theorem 1(b)**: `N(V) ≤ β L_cl(d) ∫ tr V(x)^(d/2) dx` if the values of `V` are operators `≥ 0` on
a separable real Hilbert space `G` and `V` is weakly measurable. (If the integral is infinite, the
bound says nothing.) -/
theorem theorem1b (hd : 3 ≤ d) (hLW : 4 ≤ d → LaptevWeidl (d - 3))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (V : EuclideanSpace ℝ (Fin d) → G →L[ℝ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => ⟪f, V x g⟫_ℝ) volume) :
    (NOp V : ℝ≥0∞) ≤ ENNReal.ofReal (beta * Lcl 0 d) * ∫⁻ x, trp (d / 2) (V x) :=
  op_of_bdG hd (beta_Lcl_pos d) (bdG_all hd hLW) V hV hm

/-! ### Three dimensions: no assumption -/

/-- **Theorem 1(a) for `d = 3`** -/
theorem theorem1a_three (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (10551 / (40000 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) := by
  have h := theorem1a le_rfl (fun h => absurd h (by norm_num)) V (by simpa using hplus) hminus
  simpa only [beta_Lcl_three, Nat.cast_ofNat] using h

/-- **Theorem 1(b) for `d = 3`** -/
theorem theorem1b_three {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace G] (V : EuclideanSpace ℝ (Fin 3) → G →L[ℝ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => ⟪f, V x g⟫_ℝ) volume) :
    (NOp V : ℝ≥0∞) ≤ ENNReal.ofReal (10551 / (40000 * π)) * ∫⁻ x, trp (3 / 2) (V x) := by
  have h := theorem1b le_rfl (fun h => absurd h (by norm_num)) V hV hm
  simpa only [beta_Lcl_three, Nat.cast_ofNat] using h

/-! ### Theorem 2 -/

/-- **Theorem 2**: `N(V) ≤ 10551/(40000π) ∫ tr V^(3/2)` for `0 ≤ V ∈ C_c^∞(ℝ³; Sym_ν)`. -/
theorem theorem2 {ν : ℕ} (V : EuclideanSpace ℝ (Fin 3) → Matrix (Fin ν) (Fin ν) ℝ)
    (hV : ∀ x, (V x).PosSemidef)
    (hs : ∀ a b, ContDiff ℝ ∞ (fun x => V x a b) ∧ HasCompactSupport fun x => V x a b) :
    (NOp fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (V x) : ℝ≥0∞)
      ≤ ENNReal.ofReal
        (10551 / (40000 * π) * ∫ x, ∑ c, (hV x).isHermitian.eigenvalues c ^ (3 / 2 : ℝ)) := by
  have hc : 0 ≤ 10551 / (40000 * π) := by positivity
  have h1 := theorem1b_three (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (V x))
    (fun x => isPositive_matrix (hV x)) fun f g => by
      simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec]
      refine Continuous.aestronglyMeasurable ?_
      exact continuous_finsetSum _ fun a _ => continuous_const.mul
        (continuous_finsetSum _ fun b _ => (hs a b).1.continuous.mul continuous_const)
  have h2 : ∀ x, tp (3 / 2) (V x) = ∑ c, (hV x).isHermitian.eigenvalues c ^ (3 / 2 : ℝ) := fun x => by
    rw [tp_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [abs_of_nonneg (ev_nonneg (hV x) c), ev, dite_eq_left (hV x).isHermitian]
  have h3 : Integrable (fun x => tp (3 / 2) (V x)) volume :=
    integrable_tp (by norm_num) (fun a b => TF.memLp ⟨(hs a b).1, (hs a b).2⟩ _)
      fun x => (hV x).isHermitian
  refine h1.trans (le_of_eq ?_)
  simp only [trp_matrix (hV _) (by norm_num : (1 : ℝ) ≤ 3 / 2), ← h2]
  rw [ENNReal.ofReal_mul hc,
    ofReal_integral_eq_lintegral_ofReal h3 (Filter.Eventually.of_forall fun x => tp_nonneg _ _)]

end

end BeatLieb.V2.Nd
