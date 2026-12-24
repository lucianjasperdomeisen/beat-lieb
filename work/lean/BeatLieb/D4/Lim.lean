module

public import BeatLieb.D4.TwD

/-!
# Bounds for sums over indices, parameter families for the limits, and joint continuity
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

/-! ### The functional on words -/

/-- a bound for each choice of the indices gives a bound for the sum -/
theorem sA_bdd {K : Type*} {S : Set K} {ps : List (ℕ × ℕ)} {F : K → Gl → ℝ} {c : K → ℝ}
    (hF : ∀ L : Gl, L.length = 2 * ps.length → (∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S, |F k L| ≤ C * c k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S, |sA ps (F k)| ≤ C * c k := by
  induction ps generalizing F with
  | nil => exact hF [] rfl (by simp)
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    have h1 : ∀ j : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S,
        |sA ps fun L => F k ((a, j) :: (b, j) :: L)| ≤ C * c k := fun j => ih fun L h1 h2 => by
      refine hF _ (by simp [h1]; ring) fun x hx => ?_
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨(a, b), by simp, Or.inl rfl⟩
      · exact ⟨(a, b), by simp, Or.inr rfl⟩
      · obtain ⟨p, hp, hp'⟩ := h2 x hx
        exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩
    choose C hC h2 using h1
    refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun k hk => ?_⟩
    rw [sA, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h2 j k hk)

/-- the same for the difference of the sums over two lists, with the same choice of indices -/
theorem sA_bdd₂ {K : Type*} {S : Set K} {ps qs : List (ℕ × ℕ)} (hl : ps.length = qs.length)
    {F G : K → Gl → ℝ} {c : K → ℝ}
    (hF : ∀ L L' : Gl, L.length = 2 * ps.length → L'.length = 2 * ps.length →
      (∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) → (∀ x ∈ L', ∃ p ∈ qs, x.1 = p.1 ∨ x.1 = p.2) →
      L.map Prod.snd = L'.map Prod.snd → ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S, |F k L - G k L'| ≤ C * c k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S, |sA ps (F k) - sA qs (G k)| ≤ C * c k := by
  induction ps generalizing qs F G with
  | nil =>
    obtain rfl : qs = [] := List.length_eq_zero_iff.mp hl.symm
    exact hF [] [] rfl rfl (by simp) (by simp) rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨⟨c', d⟩, qs, rfl⟩ : ∃ q qs', qs = q :: qs' := by
      cases qs with
      | nil => simp at hl
      | cons q qs => exact ⟨q, qs, rfl⟩
    have h1 : ∀ j : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S,
        |sA ps (fun L => F k ((a, j) :: (b, j) :: L))
          - sA qs (fun L => G k ((c', j) :: (d, j) :: L))| ≤ C * c k := fun j =>
      ih (by simpa using hl) fun L L' h1 h1' h2 h2' h3 => by
        refine hF _ _ (by simp [h1]; ring) (by simp [h1']; ring) (fun x hx => ?_) (fun x hx => ?_)
          (by simp [h3])
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ⟨(a, b), by simp, Or.inl rfl⟩
          · exact ⟨(a, b), by simp, Or.inr rfl⟩
          · obtain ⟨p, hp, hp'⟩ := h2 x hx
            exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ⟨(c', d), by simp, Or.inl rfl⟩
          · exact ⟨(c', d), by simp, Or.inr rfl⟩
          · obtain ⟨p, hp, hp'⟩ := h2' x hx
            exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩
    choose C hC h2 using h1
    refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun k hk => ?_⟩
    rw [sA, sA, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h2 j k hk)

section
variable {δ : ℝ}

/-- parameters with `|s| ≤ S`, `σ ≤ S` -/
abbrev Jl (S : ℝ) := {z : ℝ × ℝ // |z.1| ≤ S ∧ z.2 ≤ S}
/-- parameters with `|s| ≤ S`, `σ ≥ 0` -/
abbrev Jh (S : ℝ) := {z : ℝ × ℝ // |z.1| ≤ S ∧ 0 ≤ z.2}
/-- the trivial weight -/
def wl (S : ℝ) : Wt (Jl S) := ⟨fun _ => 1, fun _ => le_rfl⟩
/-- the weight `ℓ = e^(σ/2)` -/
def wh (S : ℝ) : Wt (Jh S) := ⟨fun z => exp (z.1.2 / 2), fun z => one_le_exp (by linarith [z.2.2])⟩

theorem par_l (hδ : 0 < δ) (S : ℝ) :
    Par (wl S) (fun z => exp z.1.1) (fun z => exp z.1.1 * (exp z.1.2 + δ)) := by
  refine ⟨fun z => (exp_pos _).le, ⟨exp S, (exp_pos _).le, fun z => ?_⟩,
    ⟨exp (-S) * δ, by positivity, fun z => ?_⟩, ⟨exp S * (exp S + δ), by positivity, fun z => ?_⟩⟩
  · exact exp_le_exp.mpr (abs_le.mp z.2.1).2
  · have h1 : exp (-S) ≤ exp z.1.1 := exp_le_exp.mpr (abs_le.mp z.2.1).1
    have h2 := (exp_pos z.1.2).le
    simp only [wl, one_pow, mul_one]
    exact mul_le_mul h1 (by linarith) hδ.le (exp_pos _).le
  · have h1 : exp z.1.1 ≤ exp S := exp_le_exp.mpr (abs_le.mp z.2.1).2
    have h2 : exp z.1.2 ≤ exp S := exp_le_exp.mpr z.2.2
    simp only [wl, one_pow, mul_one]
    gcongr

theorem par_h (hδ : 0 < δ) (S : ℝ) :
    Par (wh S) (fun z => exp z.1.1) (fun z => exp z.1.1 * (exp z.1.2 + δ)) := by
  have h0 : ∀ z : Jh S, exp (z.1.2 / 2) ^ 2 = exp z.1.2 := fun z => by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨fun z => (exp_pos _).le, ⟨exp S, (exp_pos _).le, fun z => ?_⟩,
    ⟨exp (-S), by positivity, fun z => ?_⟩, ⟨exp S * (1 + δ), by positivity, fun z => ?_⟩⟩
  · exact exp_le_exp.mpr (abs_le.mp z.2.1).2
  · have h1 : exp (-S) ≤ exp z.1.1 := exp_le_exp.mpr (abs_le.mp z.2.1).1
    simp only [wh, h0]
    exact mul_le_mul h1 (by linarith) (exp_pos _).le (exp_pos _).le
  · have h1 : exp z.1.1 ≤ exp S := exp_le_exp.mpr (abs_le.mp z.2.1).2
    have h2 : 1 ≤ exp z.1.2 := one_le_exp z.2.2
    simp only [wh, h0]
    calc exp z.1.1 * (exp z.1.2 + δ) ≤ exp S * (exp z.1.2 + δ * exp z.1.2) := by
          gcongr; nlinarith
      _ = _ := by ring

theorem cont_of_partials {f f₁ f₂ : ℝ → ℝ → ℝ} (h1 : ∀ s σ, HasDerivAt (fun s => f s σ) (f₁ s σ) s)
    (h2 : ∀ s σ, HasDerivAt (fun σ => f s σ) (f₂ s σ) σ)
    (hb : ∀ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S → |f₁ s σ| ≤ C ∧ |f₂ s σ| ≤ C) :
    Continuous fun z : ℝ × ℝ => f z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, σ₀⟩
  obtain ⟨C, hC, h3⟩ := hb (|s₀| + |σ₀| + 1)
  set S := |s₀| + |σ₀| + 1
  have a1 := abs_nonneg s₀
  have a2 := abs_nonneg σ₀
  have key : ∀ᶠ z : ℝ × ℝ in 𝓝 (s₀, σ₀), ‖f z.1 z.2 - f s₀ σ₀‖ ≤ C * |z.1 - s₀| + C * |z.2 - σ₀| := by
    have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (s₀, σ₀), |z.1| < S :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by change |s₀| < S; simp only [S]; linarith)
    have e2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (s₀, σ₀), z.2 < S :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const
        (by change σ₀ < S; simp only [S]; linarith [le_abs_self σ₀])
    filter_upwards [e1, e2] with z h4 h5
    have c1 : ‖f z.1 z.2 - f s₀ z.2‖ ≤ C * ‖z.1 - s₀‖ :=
      (convex_Icc (-S) S).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => f s z.2) (f' := fun s => f₁ s z.2)
        (fun x _ => (h1 x z.2).hasDerivWithinAt)
        (fun x hx => (h3 x z.2 (abs_le.mpr hx) h5.le).1)
        (abs_le.mp (by simp only [S]; linarith)) (abs_le.mp h4.le)
    have c2 : ‖f s₀ z.2 - f s₀ σ₀‖ ≤ C * ‖z.2 - σ₀‖ :=
      (convex_Iic S).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun σ => f s₀ σ) (f' := fun σ => f₂ s₀ σ)
        (fun x _ => (h2 s₀ x).hasDerivWithinAt)
        (fun x hx => (h3 s₀ x (by simp only [S]; linarith) hx).2)
        (by simp only [Set.mem_Iic, S]; linarith [le_abs_self σ₀]) h5.le
    have c3 : f z.1 z.2 - f s₀ σ₀ = (f z.1 z.2 - f s₀ z.2) + (f s₀ z.2 - f s₀ σ₀) := by ring
    rw [c3]
    exact (norm_add_le _ _).trans (add_le_add c1 c2)
  have h0 : Tendsto (fun z : ℝ × ℝ => C * |z.1 - s₀| + C * |z.2 - σ₀|) (𝓝 (s₀, σ₀)) (𝓝 0) := by
    have : Continuous fun z : ℝ × ℝ => C * |z.1 - s₀| + C * |z.2 - σ₀| := by fun_prop
    simpa using this.tendsto (s₀, σ₀)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) key h0

end

end

end BeatLieb.D4
