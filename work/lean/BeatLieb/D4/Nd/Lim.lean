module

public import BeatLieb.D4.Lim
public import BeatLieb.D4.Nd.TwD

/-!
# Bounds, joint continuity and limits of the functional on words

* `TT_low`: `|τ(w)| ≤ C e^σ` for bounded `s` and `σ ≤ S`.
* `TT_cont`: joint continuity in `(s, σ)`.
* `TT_high`: `|τ(m; ps) - τ(m; qs)| ≤ C e^(-σ/2)` for `σ ≥ 0`, if `ps` and `qs` have the same length.
  The two words are permutations of each other, and commutators have a lower order.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-! ### Words with the same letters -/

/-- the traces of two words with the same letters differ by one order less than expected -/
theorem Par.tr_perm {J : Type} {w : Wt J} {α e : J → ℝ} (P : Par w α e) {F F' : List Lt}
    (hF : F.Perm F') (hs : od F ≤ -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖KOp.tr (P.wd h F) i - KOp.tr (P.wd h F') i‖ ≤ C * w.l i ^ (od F - 1) := by
  obtain ⟨h1, h2⟩ := wd_perm h P hF
  obtain ⟨C, hC, h3⟩ := h2.tr_le (by omega)
  refine ⟨C, hC, fun i => ?_⟩
  rw [← KOp.tr_sub (P.tc_wd h hs) (P.tc_wd h (h1 ▸ hs))]
  exact h3 i

/-! ### The functional on words -/

section
variable {δ : ℝ}


theorem par_l (hδ : 0 < δ) (S : ℝ) :
    Par (wl S) (fun z => exp z.1.1) (fun z => exp z.1.1 * (exp z.1.2 + δ)) :=
  ⟨D4.par_l hδ S⟩

theorem par_h (hδ : 0 < δ) (S : ℝ) :
    Par (wh S) (fun z => exp z.1.1) (fun z => exp z.1.1 * (exp z.1.2 + δ)) :=
  ⟨D4.par_h hδ S⟩

theorem La_low (hδ : 0 < δ) (S : ℝ) {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m)
    (hL : ∀ x ∈ L, x.1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S →
      |La h (exp s) (exp s * (exp σ + δ)) m L| ≤ C := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have ho : od (fo m L) ≤ -1 := by simp only [od, h1, h2.length_eq]; omega
  obtain ⟨C, hC, h3⟩ := KOp.tr_bdd ((par_l hδ S).tc_wd h ho)
  refine ⟨C, hC, fun s σ hs hσ => ?_⟩
  have h4 := h3 ⟨(s, σ), hs, hσ⟩
  rw [Par.tr_wd] at h4
  exact (Complex.abs_re_le_norm _).trans h4

theorem La_high (hδ : 0 < δ) (S : ℝ) {m : ℕ} {L L' : Gl} (hm : L.length + 2 ≤ 2 * m)
    (hL : ∀ x ∈ L, x.1 ≤ m) (hL' : ∀ x ∈ L', x.1 ≤ m) (hLL : L.map Prod.snd = L'.map Prod.snd) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → 0 ≤ σ →
      |La h (exp s) (exp s * (exp σ + δ)) m L - La h (exp s) (exp s * (exp σ + δ)) m L'|
        ≤ C * exp (σ / 2) ^ ((L.length : ℤ) - 2 * m - 1) := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have ho' : od (fo m L) = (L.length : ℤ) - 2 * m := by simp only [od, h1, h2.length_eq]
  have ho : od (fo m L) ≤ -1 := by rw [ho']; omega
  obtain ⟨C, hC, h3⟩ := (par_h hδ S).tr_perm h (fo_perm_of_snd hL hL' hLL) ho
  refine ⟨C, hC, fun s σ hs hσ => ?_⟩
  have h4 := h3 ⟨(s, σ), hs, hσ⟩
  rw [Par.tr_wd, Par.tr_wd, ho'] at h4
  refine (le_trans ?_ h4)
  rw [La, La, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- decay as `σ → -∞`, and boundedness on boxes -/
theorem TT_low (hδ : 0 < δ) (S : ℝ) {m : ℕ} {ps : List (ℕ × ℕ)}
    (hm : ps.length + 1 ≤ m) (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S → |TT h δ s σ m ps| ≤ C * exp σ := by
  obtain ⟨C, hC, h1⟩ := sA_bdd (S := {z : ℝ × ℝ | |z.1| ≤ S ∧ z.2 ≤ S}) (ps := ps)
    (F := fun z => La h (exp z.1) (exp z.1 * (exp z.2 + δ)) m) (c := fun _ => 1) fun L h1 h2 => by
      obtain ⟨C, hC, h3⟩ := La_low h hδ S (m := m) (L := L) (by omega) (gaps_le hp h2)
      exact ⟨C, hC, fun z hz => by rw [mul_one]; exact h3 z.1 z.2 hz.1 hz.2⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = ps.length + 1 + n := ⟨m - (ps.length + 1), by omega⟩
  refine ⟨exp (S + n * (2 * S)) * C, by positivity, fun s σ hs hσ => ?_⟩
  have h2 := h1 (s, σ) ⟨hs, hσ⟩
  rw [mul_one] at h2
  have h3 : exp (s + σ) ^ (ps.length + 1 + n) * (exp (s + σ))⁻¹ ^ ps.length
      = exp (s + σ) * exp (s + σ) ^ n := by
    have := (exp_pos (s + σ)).ne'
    rw [pow_add, pow_succ, inv_pow]; field_simp
  have h4 : exp (s + σ) * exp (s + σ) ^ n ≤ exp (S + n * (2 * S)) * exp σ := by
    have hs' := (abs_le.mp hs).2
    rw [← exp_natCast_mul, ← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have : (n : ℝ) * (s + σ) ≤ n * (2 * S) := by gcongr; linarith
    linarith
  rw [TT, Tw, h3, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ exp (S + n * (2 * S)) * exp σ * C := by gcongr
    _ = _ := by ring

/-- decay as `σ → ∞` for the difference of two words with the same numbers of letters -/
theorem TT_high (hδ : 0 < δ) (S : ℝ) {m : ℕ} {ps qs : List (ℕ × ℕ)}
    (hm : ps.length + 1 ≤ m) (hl : ps.length = qs.length) (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m)
    (hq : ∀ p ∈ qs, p.1 ≤ m ∧ p.2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → 0 ≤ σ →
      |TT h δ s σ m ps - TT h δ s σ m qs| ≤ C * exp (-(σ / 2)) := by
  obtain ⟨C, hC, h1⟩ := sA_bdd₂ (S := {z : ℝ × ℝ | |z.1| ≤ S ∧ 0 ≤ z.2}) hl
    (F := fun z => La h (exp z.1) (exp z.1 * (exp z.2 + δ)) m)
    (G := fun z => La h (exp z.1) (exp z.1 * (exp z.2 + δ)) m)
    (c := fun z => exp (z.2 / 2) ^ (2 * (ps.length : ℤ) - 2 * m - 1)) fun L L' h1 h1' h2 h2' h3 => by
      obtain ⟨C, hC, h4⟩ := La_high h hδ S (m := m) (L := L) (L' := L') (by omega)
        (gaps_le hp h2) (gaps_le hq h2') h3
      refine ⟨C, hC, fun z hz => ?_⟩
      have := h4 z.1 z.2 hz.1 hz.2
      rwa [h1, show ((2 * ps.length : ℕ) : ℤ) = 2 * (ps.length : ℤ) by push_cast; rfl] at this
  obtain ⟨n, rfl⟩ : ∃ n, m = ps.length + n := ⟨m - ps.length, by omega⟩
  refine ⟨exp (n * S) * C, by positivity, fun s σ hs hσ => ?_⟩
  have h2 := h1 (s, σ) ⟨hs, hσ⟩
  have h3 : exp (s + σ) ^ (ps.length + n) * (exp (s + σ))⁻¹ ^ ps.length = exp (s + σ) ^ n := by
    have := (exp_pos (s + σ)).ne'
    rw [pow_add, inv_pow]; field_simp
  rw [TT, TT, Tw, Tw, ← hl, h3, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have h4 : exp (σ / 2) ^ (2 * (ps.length : ℤ) - 2 * ((ps.length + n : ℕ) : ℤ) - 1)
      = exp (-(n * σ) - σ / 2) := by
    rw [← exp_intCast_mul]; congr 1; push_cast; ring
  rw [h4] at h2
  have h5 : exp (s + σ) ^ n ≤ exp (n * S + n * σ) := by
    have hs' := (abs_le.mp hs).2
    rw [← exp_natCast_mul]
    refine exp_le_exp.mpr ?_
    have : (n : ℝ) * s ≤ n * S := by gcongr
    linarith
  calc _ ≤ exp (n * S + n * σ) * (C * exp (-(n * σ) - σ / 2)) := by gcongr
    _ = C * (exp (n * S + n * σ) * exp (-(n * σ) - σ / 2)) := by ring
    _ = C * (exp (n * S) * exp (-(σ / 2))) := by
        rw [← exp_add, ← exp_add]; congr 2; ring
    _ = _ := by ring


/-! ### Joint continuity -/

theorem thT_low (hδ : 0 < δ) (S : ℝ) {m : ℕ} {ps : List (ℕ × ℕ)}
    (hm : ps.length + 1 ≤ m) (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S → |thT (TT h δ s σ) m ps| ≤ C := by
  obtain ⟨C, hC, h1⟩ := TT_low h hδ S hm hp
  have h2 : ∀ g ∈ Finset.range m, ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S →
      |TT h δ s σ (m + 1) ((g + 1, g + 1) :: ps.map (afp g))| ≤ C * exp σ := fun g hg =>
    TT_low h hδ S (by simp only [List.length_cons, List.length_map]; omega) (by
      intro p hp'
      rw [Finset.mem_range] at hg
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨by simp only; omega, by simp only; omega⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
        exact ⟨af_le (hp q hq).1, af_le (hp q hq).2⟩)
  choose! D hD h2 using h2
  refine ⟨ps.length * (C * exp S) + ∑ g ∈ Finset.range m, D g * exp S,
    add_nonneg (by positivity) (Finset.sum_nonneg fun g hg => mul_nonneg (hD g hg) (exp_pos _).le),
    fun s σ hs hσ => ?_⟩
  have h3 : exp σ ≤ exp S := exp_le_exp.mpr hσ
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, Nat.abs_cast]
    have := h1 s σ hs hσ
    gcongr
    exact this.trans (by gcongr)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => ?_)
    refine (h2 g hg s σ hs hσ).trans ?_
    have := hD g hg
    gcongr

theorem omT_low (hδ : 0 < δ) (S : ℝ) {m : ℕ} {ps : List (ℕ × ℕ)}
    (hm : ps.length + 1 ≤ m) (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S → |omT (TT h δ s σ) m ps| ≤ C := by
  obtain ⟨C, hC, h1⟩ := TT_low h hδ S hm hp
  have h2 : ∀ g ∈ Finset.range m, ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S →
      |TT h δ s σ (m + 1) (ps.map (afp g))| ≤ C * exp σ := fun g hg =>
    TT_low h hδ S (by simp only [List.length_map]; omega) (by
      intro p hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      exact ⟨af_le (hp q hq).1, af_le (hp q hq).2⟩)
  choose! D hD h2 using h2
  refine ⟨|(m : ℝ) - ps.length| * (C * exp S) + ∑ g ∈ Finset.range m, D g * exp S,
    add_nonneg (by positivity) (Finset.sum_nonneg fun g hg => mul_nonneg (hD g hg) (exp_pos _).le),
    fun s σ hs hσ => ?_⟩
  have h3 : exp σ ≤ exp S := exp_le_exp.mpr hσ
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have := h1 s σ hs hσ
    gcongr
    exact this.trans (by gcongr)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => ?_)
    refine (h2 g hg s σ hs hσ).trans ?_
    have := hD g hg
    gcongr


theorem TT_cont (hδ : 0 < δ) {m : ℕ} {ps : List (ℕ × ℕ)}
    (hm : ps.length + 1 ≤ m) (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) :
    Continuous fun z : ℝ × ℝ => TT h δ z.1 z.2 m ps := by
  refine cont_of_partials (TT_ds h hδ.le hm hp) (TT_dσ h hδ.le hm hp) fun S => ?_
  obtain ⟨C, hC, h1⟩ := thT_low h hδ S hm hp
  obtain ⟨D, hD, h2⟩ := omT_low h hδ S hm hp
  exact ⟨max C D, le_max_of_le_left hC, fun s σ hs hσ =>
    ⟨(h1 s σ hs hσ).trans (le_max_left _ _), (h2 s σ hs hσ).trans (le_max_right _ _)⟩⟩

end

end

end BeatLieb.D4.Nd
