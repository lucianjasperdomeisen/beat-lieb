module

public import BeatLieb.D4.TwD
public import BeatLieb.D4.Nd.TwG

/-!
# Derivatives of the functional on words

In the coordinates `α = e^s`, `E = e^(s+σ)` and resolvent energy `E + δα` one has
`∂_s τ(w) = τ(Θw)` and `∂_σ τ(w) = τ(Ωw)`. The functional is jointly continuous in `(s, σ)`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- `τ(m; ps)` at `α = e^s`, `E = e^(s+σ)`, resolvent energy `e^s (e^σ + δ)` -/
def TT (δ s σ : ℝ) (m : ℕ) (ps : List (ℕ × ℕ)) : ℝ :=
  Tw h (exp s) (exp (s + σ)) (exp s * (exp σ + δ)) m ps

section
variable {δ : ℝ} (hδ : 0 ≤ δ)
include hδ

theorem PI_TT (s σ : ℝ) (m : ℕ) : PI (La h (exp s) (exp s * (exp σ + δ)) m) :=
  PI_La h (exp_pos s).le (en_pos hδ s σ) m

theorem La_ds {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m) (s σ : ℝ) :
    HasDerivAt (fun s => La h (exp s) (exp s * (exp σ + δ)) m L)
      (-(m * La h (exp s) (exp s * (exp σ + δ)) m L) - ∑ a : Fin 4, ∑ g ∈ Finset.range m,
        La h (exp s) (exp s * (exp σ + δ)) (m + 1) (L.map (aft g) ++ [(g + 1, a), (g + 1, a)])) s := by
  have h1 := La_ray h (exp_pos s).le (en_pos hδ s σ) hm hL
  have h2 : HasDerivAt (fun t => exp (t - s) - 1) 1 s := by
    have := (((hasDerivAt_id s).sub_const s).exp).sub_const 1
    simpa using this
  have h3 : (fun t => exp (t - s) - 1) s = 0 := by simp
  rw [← h3] at h1
  have h4 := h1.comp s h2
  rw [mul_one] at h4
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have h5 : (1 + (exp (t - s) - 1)) * exp s = exp t := by
    rw [add_sub_cancel, ← exp_add]; congr 1; ring
  simp only [Function.comp_apply]
  rw [h5, ← mul_assoc, h5]

theorem La_dσ {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m) (s σ : ℝ) :
    HasDerivAt (fun σ => La h (exp s) (exp s * (exp σ + δ)) m L)
      (-(exp (s + σ) * ∑ g ∈ Finset.range m,
        La h (exp s) (exp s * (exp σ + δ)) (m + 1) (L.map (aft g)))) σ := by
  have h0 := en_pos hδ s σ
  have h1 := La_en h (exp_pos s).le h0 hm hL
  have h2 : HasDerivAt (fun t => exp s * (exp t + δ) / (exp s * (exp σ + δ)) - 1)
      (exp (s + σ) / (exp s * (exp σ + δ))) σ := by
    have := ((((Real.hasDerivAt_exp σ).add_const δ).const_mul (exp s)).div_const
      (exp s * (exp σ + δ))).sub_const 1
    rwa [← exp_add] at this
  have h3 : (fun t => exp s * (exp t + δ) / (exp s * (exp σ + δ)) - 1) σ = 0 := by
    simp [div_self h0.ne']
  rw [← h3] at h1
  have h4 := h1.comp σ h2
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Function.comp_apply]
    rw [add_sub_cancel, div_mul_cancel₀ _ h0.ne']
  · field_simp

theorem TT_ds {m : ℕ} {ps : List (ℕ × ℕ)} (hm : ps.length + 1 ≤ m)
    (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) (s σ : ℝ) :
    HasDerivAt (fun s => TT h δ s σ m ps) (thT (TT h δ s σ) m ps) s := by
  have h1 : HasDerivAt (fun s => sA ps (La h (exp s) (exp s * (exp σ + δ)) m)) _ s :=
    sA_deriv fun L h1 h2 => La_ds h hδ (by omega) (gaps_le hp h2) s σ
  have h2 : HasDerivAt (fun s => exp (s + σ) ^ m * (exp (s + σ))⁻¹ ^ ps.length) _ s :=
    (deriv_pw m ps.length (s + σ)).comp_add_const s σ
  refine (h2.mul h1).congr_deriv ?_
  have h3 : ∀ g, TT h δ s σ (m + 1) ((g + 1, g + 1) :: ps.map (afp g))
      = exp (s + σ) ^ m * (exp (s + σ))⁻¹ ^ ps.length * ∑ a : Fin 4, sA ps (fun L =>
        La h (exp s) (exp s * (exp σ + δ)) (m + 1) (L.map (aft g) ++ [(g + 1, a), (g + 1, a)])) :=
    fun g => by
      have h4 : exp (s + σ) * (exp (s + σ))⁻¹ = 1 := mul_inv_cancel₀ (exp_pos _).ne'
      rw [sA_ins2 (PI_TT h hδ s σ (m + 1)), TT, Tw, List.length_cons, List.length_map]
      linear_combination (exp (s + σ) ^ m * (exp (s + σ))⁻¹ ^ ps.length
        * sA ((g + 1, g + 1) :: ps.map (afp g)) (La h (exp s) (exp s * (exp σ + δ)) (m + 1))) * h4
  rw [thT, Finset.sum_congr rfl fun g _ => h3 g, ← Finset.mul_sum, Finset.sum_comm]
  simp only [sub_eq_add_neg, sA_add, sA_neg, sA_mul, sA_sum]
  rw [TT, Tw]
  ring

theorem TT_dσ {m : ℕ} {ps : List (ℕ × ℕ)} (hm : ps.length + 1 ≤ m)
    (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) (s σ : ℝ) :
    HasDerivAt (fun σ => TT h δ s σ m ps) (omT (TT h δ s σ) m ps) σ := by
  have h1 : HasDerivAt (fun σ => sA ps (La h (exp s) (exp s * (exp σ + δ)) m)) _ σ :=
    sA_deriv fun L h1 h2 => La_dσ h hδ (by omega) (gaps_le hp h2) s σ
  have h2 : HasDerivAt (fun σ => exp (s + σ) ^ m * (exp (s + σ))⁻¹ ^ ps.length) _ σ :=
    (deriv_pw m ps.length (s + σ)).comp_const_add s σ
  refine (h2.mul h1).congr_deriv ?_
  have h3 : ∀ g, TT h δ s σ (m + 1) (ps.map (afp g))
      = exp (s + σ) ^ m * (exp (s + σ))⁻¹ ^ ps.length * exp (s + σ) * sA ps (fun L =>
        La h (exp s) (exp s * (exp σ + δ)) (m + 1) (L.map (aft g))) := fun g => by
      rw [sA_ins0, TT, Tw, List.length_map]; ring
  rw [omT, Finset.sum_congr rfl fun g _ => h3 g, ← Finset.mul_sum]
  simp only [sA_neg, sA_mul, sA_sum]
  rw [TT, Tw]
  ring

end

end

end BeatLieb.D4.Nd
