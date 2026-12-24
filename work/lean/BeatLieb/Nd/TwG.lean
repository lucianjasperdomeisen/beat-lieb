module

public import BeatLieb.V2.TwG
public import BeatLieb.Nd.Gauge

/-!
# Gauge identities for the functional on words `(m; pairs)`

* `gaT_zero`: `3 τ(m; ps) + (∂ paired anew) + 2 ∑_g τ(m+1; (0,g+1), ps shifted) = 0` if `m ≥ e + 2`.
* `gaT_sub`: for `m = e + 1` the same expression agrees for any two lists of `e` pairs.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

section
variable {α ε : ℝ} (hα : 0 ≤ α) (he : 0 < ε) (E : ℝ)
include hα he

theorem sum_gau (m : ℕ) (ps : List (ℕ × ℕ)) :
    ∑ j : Fin 3, sA ps (fun L => gau h α ε j m ((0, j) :: L))
      = 3 * sA ps (La h α ε m) + gp ps (fun qs => sA qs (La h α ε m))
        + 2 * ∑ g ∈ Finset.range m, sA ((0, g + 1) :: ps.map (afp g)) (La h α ε (m + 1)) := by
  have h1 : ∀ (j : Fin 3) (L : Gl), gau h α ε j m ((0, j) :: L)
      = La h α ε m L + ((dl j L fun L' => La h α ε m ((0, j) :: L'))
        + 2 * ∑ g ∈ Finset.range m,
          La h α ε (m + 1) ((0, j) :: (g + 1, j) :: L.map (aft g))) := fun j L => by
    rw [gau, dl, ite_eq_left rfl, add_assoc]
    congr 3
    refine Finset.sum_congr rfl fun g _ => La_perm h hα he _ ?_
    have : aft g (0, j) = (0, j) := by simp [aft]
    rw [List.map_cons, this, List.cons_append]
    exact (List.perm_append_singleton _ _).cons _
  simp only [h1, sA_add, sA_mul, sA_sum, Finset.sum_add_distrib]
  rw [sA_dl (PI_La h hα he m), ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ g, ∑ j : Fin 3, sA ps (fun L => La h α ε (m + 1) ((0, j) :: (g + 1, j) :: L.map (aft g)))
      = sA ((0, g + 1) :: ps.map (afp g)) (La h α ε (m + 1)) := fun g => by
    rw [sA]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ps.map (afp g) = ps.map (fun p => (af g p.1, af g p.2)) from rfl, sA_map (af g)]
    rfl
  simp only [h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem gaT_eq (hE : 0 < E) (m : ℕ) (ps : List (ℕ × ℕ)) :
    gaT (Tw h α E ε) m ps
      = E ^ m * E⁻¹ ^ ps.length * ∑ j : Fin 3, sA ps (fun L => gau h α ε j m ((0, j) :: L)) := by
  rw [sum_gau h hα he, gaT]
  have h1 : gp ps (Tw h α E ε m) = E ^ m * E⁻¹ ^ ps.length * gp ps (fun qs => sA qs (La h α ε m)) := by
    rw [← gp_mul]
    exact gp_congr fun qs hq => by rw [Tw, gpl_length ps qs hq]
  have h2 : ∀ g, Tw h α E ε (m + 1) ((0, g + 1) :: ps.map (afp g))
      = E ^ m * E⁻¹ ^ ps.length
        * sA ((0, g + 1) :: ps.map (afp g)) (La h α ε (m + 1)) := fun g => by
    have h3 : E * E⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
    rw [Tw, List.length_cons, List.length_map]
    linear_combination (E ^ m * E⁻¹ ^ ps.length
        * sA ((0, g + 1) :: ps.map (afp g)) (La h α ε (m + 1))) * h3
  rw [h1, Finset.sum_congr rfl fun g _ => h2 g, ← Finset.mul_sum, Tw]
  ring

/-- **Gauge identity** for `m ≥ e + 2` -/
theorem gaT_zero (hE : 0 < E) {m : ℕ} {ps : List (ℕ × ℕ)} (hm : ps.length + 2 ≤ m)
    (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) : gaT (Tw h α E ε) m ps = 0 := by
  rw [gaT_eq h hα he E hE]
  have h1 : ∀ j : Fin 3, sA ps (fun L => gau h α ε j m ((0, j) :: L)) = 0 := fun j => by
    rw [← sA_zero ps]
    refine sA_congr fun L h1 h2 => gau_zero h hα he j ?_ (gap_le hp h2 j)
    simp only [List.length_cons, h1]; omega
  simp only [h1, Finset.sum_const_zero, mul_zero]

/-- **Gauge identity**, difference of two words with `m = e + 1` -/
theorem gaT_sub (hE : 0 < E) {m : ℕ} {ps qs : List (ℕ × ℕ)} (hm : ps.length + 1 ≤ m)
    (hl : ps.length = qs.length) (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m)
    (hq : ∀ p ∈ qs, p.1 ≤ m ∧ p.2 ≤ m) : gaT (Tw h α E ε) m ps = gaT (Tw h α E ε) m qs := by
  rw [gaT_eq h hα he E hE, gaT_eq h hα he E hE, hl]
  congr 1
  refine Finset.sum_congr rfl fun j _ => sA_congr₂ hl fun L L' h1 h1' h2 h2' h3 => ?_
  refine gau_sub h hα he j ?_ (gap_le hp h2 j) (gap_le hq h2' j) ?_
  · simp only [List.length_cons, h1]; omega
  · exact fo_perm_of_snd (gap_le hp h2 j) (gap_le hq h2' j) (by simp [h3])

end

end

end BeatLieb.V2.Nd
