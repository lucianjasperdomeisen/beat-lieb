module

public import BeatLieb.V2.Gauge

/-!
# Gauge identities for the functional on words `(m; pairs)`

* `gaT_zero`: `3 τ(m; ps) + (∂ paired anew) + 2 ∑_g τ(m+1; (0,g+1), ps shifted) = 0` if `m ≥ e + 2`.
* `gaT_sub`: for `m = e + 1` the same expression agrees for any two lists of `e` pairs.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

/-- new gap number after an insertion behind the `G` number `g` -/
def af (g a : ℕ) : ℕ := if g < a then a + 1 else a
/-- the same for a pair -/
def afp (g : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (af g p.1, af g p.2)

theorem aft_eq (g : ℕ) (x : ℕ × Fin 3) : aft g x = (af g x.1, x.2) := rfl
theorem af_le {g a m : ℕ} (h : a ≤ m) : af g a ≤ m + 1 := by unfold af; split_ifs <;> omega

/-- all lists in which one letter of a pair is joined to the free letter in gap `0`, and the free
letter of `ps` is paired with it -/
def gpl : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (a, b) :: ps => ((0, a) :: ps) :: ((0, b) :: ps) :: (gpl ps).map ((a, b) :: ·)

/-- sum over `gpl` -/
def gp (ps : List (ℕ × ℕ)) (F : List (ℕ × ℕ) → ℝ) : ℝ := ((gpl ps).map F).sum

theorem gp_nil (F : List (ℕ × ℕ) → ℝ) : gp [] F = 0 := rfl
theorem gp_cons (a b : ℕ) (ps : List (ℕ × ℕ)) (F : List (ℕ × ℕ) → ℝ) :
    gp ((a, b) :: ps) F = F ((0, a) :: ps) + F ((0, b) :: ps) + gp ps fun qs => F ((a, b) :: qs) := by
  simp only [gp, gpl, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]; ring

theorem gp_sum (ps : List (ℕ × ℕ)) (F : Fin 3 → List (ℕ × ℕ) → ℝ) :
    ∑ i, gp ps (F i) = gp ps fun qs => ∑ i, F i qs := by
  simp only [gp, Fin.sum_univ_three]
  induction gpl ps with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

theorem gp_mul (c : ℝ) (ps : List (ℕ × ℕ)) (F : List (ℕ × ℕ) → ℝ) :
    gp ps (fun qs => c * F qs) = c * gp ps F := by
  simp only [gp]
  induction gpl ps with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem gpl_length (ps : List (ℕ × ℕ)) : ∀ qs ∈ gpl ps, qs.length = ps.length := by
  induction ps with
  | nil => simp [gpl]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    intro qs hq
    simp only [gpl, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | rfl | ⟨q, hq, rfl⟩
    · simp
    · simp
    · simp [ih q hq]

theorem gp_congr {ps : List (ℕ × ℕ)} {F F' : List (ℕ × ℕ) → ℝ} (h : ∀ qs ∈ gpl ps, F qs = F' qs) :
    gp ps F = gp ps F' := by
  rw [gp, gp, List.map_congr_left h]

theorem sA_add_right (ps : List (ℕ × ℕ)) (f g : Gl → ℝ) :
    sA ps (fun L => f L + g L) = sA ps f + sA ps g := sA_add ps f g

/-- removing a derivative that is paired with the free letter in gap `0` -/
theorem sA_dl {f : Gl → ℝ} (hf : PI f) (ps : List (ℕ × ℕ)) :
    ∑ j : Fin 3, sA ps (fun L => dl j L fun L' => f ((0, j) :: L')) = gp ps fun qs => sA qs f := by
  induction ps generalizing f with
  | nil => simp [sA, dl, gp_nil]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    rw [gp_cons]
    have h1 : ∀ i : Fin 3, PI fun L => f ((a, i) :: (b, i) :: L) := fun i =>
      (hf.cons (a, i)).cons (b, i)
    have h2 : ∀ j i : Fin 3, ∀ L : Gl,
        dl j ((a, i) :: (b, i) :: L) (fun L' => f ((0, j) :: L'))
          = (if i = j then f ((0, j) :: (b, i) :: L) else 0)
          + ((if i = j then f ((0, j) :: (a, i) :: L) else 0)
          + dl j L fun L' => f ((a, i) :: (b, i) :: (0, j) :: L')) := fun j i L => by
      simp only [dl]
      congr 3
      funext L'
      exact hf _ _ (List.perm_append_comm (l₁ := [(0, j)]) (l₂ := [(a, i), (b, i)])
        |>.append_right L')
    simp only [sA, h2, sA_add]
    have h3 : ∀ (j i : Fin 3) (c : ℕ),
        sA ps (fun L => if i = j then f ((0, j) :: (c, i) :: L) else 0)
          = if i = j then sA ps (fun L => f ((0, j) :: (c, i) :: L)) else 0 := fun j i c => by
      split_ifs
      · rfl
      · exact sA_zero ps
    simp only [h3, Finset.sum_add_distrib]
    have h4 : ∀ c : ℕ, ∑ j : Fin 3, ∑ i : Fin 3,
        (if i = j then sA ps (fun L => f ((0, j) :: (c, i) :: L)) else 0)
          = ∑ j : Fin 3, sA ps fun L => f ((0, j) :: (c, j) :: L) := fun c =>
      Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq' Finset.univ j]; simp
    rw [h4 b, h4 a, Finset.sum_comm]
    have h5 : ∀ i : Fin 3, ∑ j : Fin 3, sA ps (fun L => dl j L fun L' =>
        f ((a, i) :: (b, i) :: (0, j) :: L'))
          = gp ps fun qs => sA qs fun L => f ((a, i) :: (b, i) :: L) := fun i => ih (h1 i)
    simp only [h5, gp_sum]
    ring

/-- comparison of the sums for two lists of pairs, with the same choice of indices -/
theorem sA_congr₂ {ps qs : List (ℕ × ℕ)} (hl : ps.length = qs.length) {f g : Gl → ℝ}
    (hfg : ∀ L L' : Gl, L.length = 2 * ps.length → L'.length = 2 * ps.length →
      (∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) → (∀ x ∈ L', ∃ p ∈ qs, x.1 = p.1 ∨ x.1 = p.2) →
      L.map Prod.snd = L'.map Prod.snd → f L = g L') : sA ps f = sA qs g := by
  induction ps generalizing qs f g with
  | nil =>
    obtain rfl : qs = [] := List.length_eq_zero_iff.mp hl.symm
    exact hfg [] [] rfl rfl (by simp) (by simp) rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨⟨c, d⟩, qs, rfl⟩ : ∃ q qs', qs = q :: qs' := by
      cases qs with
      | nil => simp at hl
      | cons q qs => exact ⟨q, qs, rfl⟩
    refine Finset.sum_congr rfl fun j _ => ih (by simpa using hl) fun L L' h1 h1' h2 h2' h3 => ?_
    refine hfg _ _ (by simp [h1]; ring) (by simp [h1']; ring) (fun x hx => ?_) (fun x hx => ?_)
      (by simp [h3])
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨(a, b), by simp, Or.inl rfl⟩
      · exact ⟨(a, b), by simp, Or.inr rfl⟩
      · obtain ⟨p, hp, hp'⟩ := h2 x hx
        exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨(c, d), by simp, Or.inl rfl⟩
      · exact ⟨(c, d), by simp, Or.inr rfl⟩
      · obtain ⟨p, hp, hp'⟩ := h2' x hx
        exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩

/-- the letters of a word -/
theorem flat_perm (F : List Lt) :
    F.Perm (List.replicate (nn F) none ++ (gl F).map fun x => some x.2) := by
  induction F with
  | nil => simp [nn, gl]
  | cons a F ih =>
    cases a with
    | none =>
      have h1 : (gl (none :: F)).map (fun x => some x.2) = (gl F).map fun x => some x.2 := by
        simp [gl, up, Function.comp_def]
      rw [h1, nn, List.replicate_succ, List.cons_append]
      exact ih.cons _
    | some j =>
      simp only [nn, gl, List.map_cons]
      exact (ih.cons _).trans List.perm_middle.symm

theorem fo_perm_of_snd {m : ℕ} {L L' : Gl} (hL : ∀ x ∈ L, x.1 ≤ m) (hL' : ∀ x ∈ L', x.1 ≤ m)
    (h : L.map Prod.snd = L'.map Prod.snd) : (fo m L).Perm (fo m L') := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  obtain ⟨h1', h2'⟩ := fo_spec m L' hL'
  refine (flat_perm _).trans (List.Perm.trans ?_ (flat_perm _).symm)
  rw [h1, h1']
  refine List.Perm.append_left _ ?_
  have h3 : ∀ K : Gl, K.map (fun x => (some x.2 : Lt)) = (K.map Prod.snd).map some := fun K => by simp
  refine (h2.map _).trans (List.Perm.trans ?_ (h2'.map _).symm)
  rw [h3, h3, h]

variable {φ : E3 → ℂ} (h : RT φ)

section
variable {α ε : ℝ} (hα : 0 ≤ α) (he : 0 < ε) (E : ℝ)
include hα he

/-- the gauge expression of the word `(m; ps)` with one free letter in gap `0` -/
def gaT (T : ℕ → List (ℕ × ℕ) → ℝ) (m : ℕ) (ps : List (ℕ × ℕ)) : ℝ :=
  3 * T m ps + gp ps (T m)
    + 2 * ∑ g ∈ Finset.range m, T (m + 1) ((0, g + 1) :: ps.map (afp g))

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

omit hα he in
theorem gap_le {m : ℕ} {ps : List (ℕ × ℕ)} (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) {L : Gl}
    (hL : ∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) (j : Fin 3) :
    ∀ x ∈ ((0, j) :: L : Gl), x.1 ≤ m := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.zero_le _
  · obtain ⟨p, hp', h1 | h1⟩ := hL x hx
    · rw [h1]; exact (hp p hp').1
    · rw [h1]; exact (hp p hp').2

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

end BeatLieb.V2
