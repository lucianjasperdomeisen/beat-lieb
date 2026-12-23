module

public import BeatLieb.V2.TwG
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivatives of the functional on words

In the coordinates `α = e^s`, `E = e^(s+σ)` and resolvent energy `E + δα` one has
`∂_s τ(w) = τ(Θw)` and `∂_σ τ(w) = τ(Ωw)`. The functional is jointly continuous in `(s, σ)`.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology

noncomputable section

variable {φ : E3 → ℂ} (h : RT φ)

/-- `τ(m; ps)` at `α = e^s`, `E = e^(s+σ)`, resolvent energy `e^s (e^σ + δ)` -/
def TT (δ s σ : ℝ) (m : ℕ) (ps : List (ℕ × ℕ)) : ℝ :=
  Tw h (exp s) (exp (s + σ)) (exp s * (exp σ + δ)) m ps

/-- `T ∘ Θ` -/
def thT (T : ℕ → List (ℕ × ℕ) → ℝ) (m : ℕ) (ps : List (ℕ × ℕ)) : ℝ :=
  -(ps.length * T m ps) - ∑ g ∈ Finset.range m, T (m + 1) ((g + 1, g + 1) :: ps.map (afp g))

/-- `T ∘ Ω` -/
def omT (T : ℕ → List (ℕ × ℕ) → ℝ) (m : ℕ) (ps : List (ℕ × ℕ)) : ℝ :=
  (m - ps.length) * T m ps - ∑ g ∈ Finset.range m, T (m + 1) (ps.map (afp g))

theorem sA_deriv {ps : List (ℕ × ℕ)} {F : ℝ → Gl → ℝ} {F' : Gl → ℝ} {x : ℝ}
    (hF : ∀ L : Gl, L.length = 2 * ps.length → (∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) →
      HasDerivAt (fun y => F y L) (F' L) x) :
    HasDerivAt (fun y => sA ps (F y)) (sA ps F') x := by
  induction ps generalizing F F' with
  | nil => exact hF [] rfl (by simp)
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [sA]
    refine HasDerivAt.fun_sum fun j _ => ih fun L h1 h2 => ?_
    refine hF _ (by simp [h1]; ring) fun x hx => ?_
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨(a, b), by simp, Or.inl rfl⟩
    · exact ⟨(a, b), by simp, Or.inr rfl⟩
    · obtain ⟨p, hp, hp'⟩ := h2 x hx
      exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩

theorem sA_ins2 {f : Gl → ℝ} (hf : PI f) (g : ℕ) (ps : List (ℕ × ℕ)) :
    ∑ a : Fin 3, sA ps (fun L => f (L.map (aft g) ++ [(g + 1, a), (g + 1, a)]))
      = sA ((g + 1, g + 1) :: ps.map (afp g)) f := by
  rw [sA]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show ps.map (afp g) = ps.map (fun p => (af g p.1, af g p.2)) from rfl, sA_map (af g)]
  exact congrArg (sA ps) (funext fun L => hf _ _ (List.perm_append_comm (l₁ := L.map (aft g))
    (l₂ := [(g + 1, a), (g + 1, a)])))

theorem sA_ins0 (f : Gl → ℝ) (g : ℕ) (ps : List (ℕ × ℕ)) :
    sA ps (fun L => f (L.map (aft g))) = sA (ps.map (afp g)) f :=
  (sA_map (af g) ps f).symm

theorem sA_neg (ps : List (ℕ × ℕ)) (f : Gl → ℝ) : sA ps (fun L => -f L) = -sA ps f := by
  have := sA_mul ps (-1) f
  simpa using this

theorem gaps_le {m : ℕ} {ps : List (ℕ × ℕ)} (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) {L : Gl}
    (hL : ∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) : ∀ x ∈ L, x.1 ≤ m := by
  intro x hx
  obtain ⟨p, hp', h1 | h1⟩ := hL x hx
  · rw [h1]; exact (hp p hp').1
  · rw [h1]; exact (hp p hp').2

theorem deriv_pw (m e : ℕ) (t : ℝ) :
    HasDerivAt (fun t => exp t ^ m * (exp t)⁻¹ ^ e) ((m - e) * (exp t ^ m * (exp t)⁻¹ ^ e)) t := by
  have h1 : ∀ t, exp t ^ m * (exp t)⁻¹ ^ e = exp ((m - e) * t) := fun t => by
    rw [← exp_neg, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]; congr 1; ring
  simp only [h1]
  have h2 : HasDerivAt (fun t : ℝ => ((m : ℝ) - e) * t) (m - e) t := by
    simpa using (hasDerivAt_id t).const_mul ((m : ℝ) - e)
  simpa [mul_comm] using h2.exp

section
variable {δ : ℝ} (hδ : 0 ≤ δ)
include hδ

theorem en_pos (s σ : ℝ) : 0 < exp s * (exp σ + δ) := by positivity

theorem PI_TT (s σ : ℝ) (m : ℕ) : PI (La h (exp s) (exp s * (exp σ + δ)) m) :=
  PI_La h (exp_pos s).le (en_pos hδ s σ) m

theorem La_ds {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m) (s σ : ℝ) :
    HasDerivAt (fun s => La h (exp s) (exp s * (exp σ + δ)) m L)
      (-(m * La h (exp s) (exp s * (exp σ + δ)) m L) - ∑ a : Fin 3, ∑ g ∈ Finset.range m,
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
      = exp (s + σ) ^ m * (exp (s + σ))⁻¹ ^ ps.length * ∑ a : Fin 3, sA ps (fun L =>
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

end BeatLieb.V2
