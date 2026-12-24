module

public import BeatLieb.D4.TwG
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivatives of the functional on words

In the coordinates `α = e^s`, `E = e^(s+σ)` and resolvent energy `E + δα` one has
`∂_s τ(w) = τ(Θw)` and `∂_σ τ(w) = τ(Ωw)`. The functional is jointly continuous in `(s, σ)`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology

noncomputable section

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
    ∑ a : Fin 4, sA ps (fun L => f (L.map (aft g) ++ [(g + 1, a), (g + 1, a)]))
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

end

end

end BeatLieb.D4
