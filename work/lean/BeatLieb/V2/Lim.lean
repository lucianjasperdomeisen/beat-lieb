module

public import BeatLieb.V2.TwD

/-!
# Bounds, joint continuity and limits of the functional on words

* `TT_low`: `|τ(w)| ≤ C e^σ` for bounded `s` and `σ ≤ S`.
* `TT_cont`: joint continuity in `(s, σ)`.
* `TT_high`: `|τ(m; ps) - τ(m; qs)| ≤ C e^(-σ/2)` for `σ ≥ 0`, if `ps` and `qs` have the same length.
  The part of a word that is linear in `V` has the same diagonal for both.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {φ : E3 → ℂ} (h : RT φ)

/-! ### Expansion in `V` to second order -/

section
variable {J : Type} {w : Wt J}

/-- `A = A₀ + A₁ + A₂`: a multiplier of order `s`, a kernel of order `s-2` with diagonal `κ`, and a
kernel of order `s-4` -/
def IsE2 (s : ℤ) (A : KOp w) (κ : J → E3 → ℂ) : Prop :=
  ∃ A₀ A₁ A₂ : KOp w, A = A₀ + A₁ + A₂ ∧ KOp.IsD A₀ ∧ KOp.W s A₀ ∧ KOp.Kn (s - 2) A₁ ∧
    KOp.Kn (s - 4) A₂ ∧ ∀ i p, (A₁.a i).k p p = κ i p

theorem IsE2.mul {s t : ℤ} {A B : KOp w} {κ κ' : J → E3 → ℂ} (hA : IsE2 s A κ) (hB : IsE2 t B κ') :
    IsE2 (s + t) (A * B) fun i p => (A.a i).D p * κ' i p + κ i p * (B.a i).D p := by
  obtain ⟨A₀, A₁, A₂, rfl, a0, a0', a1, a2, ha⟩ := hA
  obtain ⟨B₀, B₁, B₂, rfl, b0, b0', b1, b2, hb⟩ := hB
  refine ⟨A₀ * B₀, A₀ * B₁ + A₁ * B₀,
    A₁ * B₁ + A₀ * B₂ + A₂ * B₀ + A₁ * B₂ + A₂ * B₁ + A₂ * B₂, ?_, a0.mul b0, a0'.mul b0', ?_, ?_, ?_⟩
  · simp only [mul_add, add_mul]; abel
  · exact ((a0'.mul_Kn b1).mono (by omega)).add ((a1.mul_W b0').mono (by omega))
  · refine KOp.Kn.add (KOp.Kn.add (KOp.Kn.add (KOp.Kn.add (KOp.Kn.add ?_ ?_) ?_) ?_) ?_) ?_
    · exact (a1.mul b1).mono (by omega)
    · exact (a0'.mul_Kn b2).mono (by omega)
    · exact (a2.mul_W b0').mono (by omega)
    · exact (a1.mul b2).mono (by omega)
    · exact (a2.mul b1).mono (by omega)
    · exact (a2.mul b2).mono (by omega)
  · intro i p
    simp only [KOp.add_k, KOp.mul_k, KOp.add_D, a0 i, b0 i, a1.1 i, a2.1 i, b1.1 i, b2.1 i, ha, hb,
      zero_mul, mul_zero, integral_zero, add_zero, zero_add]

theorem IsE2.tr {s : ℤ} {A : KOp w} {κ : J → E3 → ℂ} (hA : IsE2 s A κ) (hs : s ≤ -2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖KOp.tr A i - ∫ p, κ i p‖ ≤ C * w.l i ^ (s - 1) := by
  obtain ⟨A₀, A₁, A₂, rfl, a0, a0', a1, a2, ha⟩ := hA
  obtain ⟨C, hC, h1⟩ := KOp.tr_bound a2.2 (by omega)
  refine ⟨C, hC, fun i => ?_⟩
  have t0 : KOp.Tc A₀ := a0'.tc hs
  have t1 : KOp.Tc A₁ := a1.tc (by omega)
  have t2 : KOp.Tc A₂ := a2.tc (by omega)
  have e0 : KOp.tr A₀ i = 0 := by
    change ∫ p, (A₀.a i).k p p = 0
    simp [a0 i]
  have e1 : KOp.tr A₁ i = ∫ p, κ i p := integral_congr_ae (Eventually.of_forall fun p => ha i p)
  rw [KOp.tr_add (t0.add t1) t2, KOp.tr_add t0 t1, e0, e1, zero_add, add_sub_cancel_left]
  have := h1 i
  rwa [show s - 4 + 3 = s - 1 by ring] at this

theorem isE2_dj (j : Fin 3) : IsE2 1 (dj w j) fun _ _ => 0 :=
  ⟨dj w j, 0, 0, by simp, isD_dj j, W_dj j, KOp.Kn.zero _, KOp.Kn.zero _, fun _ _ => rfl⟩

theorem nn_count (K : List Lt) : nn K = K.count none := by
  induction K with
  | nil => rfl
  | cons a K ih => cases a <;> simp [nn, ih]

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

/-- the free resolvent -/
def G0 : KOp w := KOp.dg (fun i p => gs (e i) p)
  (fun i => (BC_gs (P.pos i)).cont.stronglyMeasurable) ⟨-2, P.od_gs⟩

theorem W_G0 : KOp.W (-2) P.G0 := KOp.W.dg P.od_gs
theorem isD_G0 : KOp.IsD P.G0 := fun _ _ _ => rfl

theorem G0_mul_Hr : P.G0 * P.Hr h = 1 + P.ca * (P.G0 * Mr w (rtV h)) := by
  refine KOp.ext' (fun i p => ?_) fun i p q => ?_
  · rw [KOp.mul_D, Hr_D, KOp.add_D, KOp.mul_D, KOp.mul_D, Mr_D, mul_zero, mul_zero, add_zero]
    exact gs_mul (P.pos i) p
  · simp only [KOp.mul_k, G0, KOp.dg_D, KOp.dg_k, Hr_k, zero_mul, integral_zero, add_zero,
      KOp.add_k, KOp.one_k, zero_add, ca, KOp.cc, Mr_k, Mr_D]
    ring

theorem Gr_eq : P.Gr h = P.G0 - P.ca * (P.G0 * Mr w (rtV h) * P.Gr h) := by
  have h1 := congrArg (· * P.Gr h) (P.G0_mul_Hr h)
  simp only [mul_assoc, P.Hr_mul_Gr, mul_one, add_mul, one_mul] at h1
  rw [mul_assoc P.G0]
  exact eq_sub_of_add_eq h1.symm

theorem isE2_Gr : IsE2 (-2) (P.Gr h) fun i p =>
    -(α i : ℂ) * ft (rtV h) 0 * gs (e i) p * gs (e i) p := by
  have hV : KOp.Kn 0 (Mr w (rtV h)) := kn_Mr (rtV h)
  have h1 : P.Gr h = P.G0 + -(P.ca * (P.G0 * Mr w (rtV h) * P.G0))
      + P.ca * (P.G0 * Mr w (rtV h) * (P.ca * (P.G0 * Mr w (rtV h) * P.Gr h))) := by
    conv_lhs => rw [P.Gr_eq h, P.Gr_eq h]
    simp only [mul_sub, mul_assoc]
    abel
  refine ⟨P.G0, -(P.ca * (P.G0 * Mr w (rtV h) * P.G0)), _, h1, P.isD_G0, P.W_G0, ?_, ?_, ?_⟩
  · have := (P.W_ca.mul_Kn ((P.W_G0.mul_Kn hV).mul_W P.W_G0)).smul (-1)
    rw [neg_one_smul] at this
    exact this.mono (by norm_num)
  · exact (P.W_ca.mul_Kn ((P.W_G0.mul_Kn hV).mul (P.W_ca.mul_Kn
      ((P.W_G0.mul_Kn hV).mul_W (P.W_Gr h))))).mono (by norm_num)
  · intro i p
    simp only [KOp.neg_k, ca, KOp.cc, KOp.mul_k, KOp.mul_D, G0, KOp.dg_D, KOp.dg_k, Mr_D,
      Mr_k, mul_zero, zero_mul, integral_zero, add_zero, zero_add, sub_self]
    ring

/-- the diagonal of the part linear in `V` -/
theorem isE2_wd (F : List Lt) : IsE2 (od F) (P.wd h F) fun i p =>
    -(α i : ℂ) * ft (rtV h) 0 * V2.nn F * gs (e i) p * ((P.wd h F).a i).D p := by
  induction F with
  | nil =>
    refine ⟨1, 0, 0, by simp, KOp.IsD.one, KOp.W.one, KOp.Kn.zero _, KOp.Kn.zero _, fun i p => ?_⟩
    simp [V2.nn]
  | cons a F ih =>
    cases a with
    | none =>
      have h1 := (P.isE2_Gr h).mul ih
      rw [od_none, wd_cons]
      obtain ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, h7⟩ := h1
      refine ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, fun i p => ?_⟩
      rw [h7]
      simp only [KOp.mul_D, lt, Gr_D, V2.nn]
      push_cast; ring
    | some j =>
      have h1 := (isE2_dj (w := w) j).mul ih
      rw [od_some, wd_cons]
      obtain ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, h7⟩ := h1
      refine ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, fun i p => ?_⟩
      rw [h7]
      simp only [KOp.mul_D, lt, V2.nn]
      ring

theorem wd_D_perm {F F' : List Lt} (hF : F.Perm F') (i : J) (p : E3) :
    ((P.wd h F).a i).D p = ((P.wd h F').a i).D p := by
  induction hF with
  | nil => rfl
  | cons a _ ih => rw [wd_cons, wd_cons, KOp.mul_D, KOp.mul_D, ih]
  | swap a b F => simp only [wd_cons, KOp.mul_D]; ring
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- the traces of two words with the same letters differ by two orders less than expected -/
theorem tr_perm {F F' : List Lt} (hF : F.Perm F') (hs : od F ≤ -2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖KOp.tr (P.wd h F) i - KOp.tr (P.wd h F') i‖ ≤ C * w.l i ^ (od F - 1) := by
  obtain ⟨h1, -⟩ := wd_perm h P hF
  obtain ⟨C, hC, h2⟩ := (P.isE2_wd h F).tr hs
  obtain ⟨C', hC', h3⟩ := (P.isE2_wd h F').tr (by omega)
  refine ⟨C + C', by positivity, fun i => ?_⟩
  have h4 : V2.nn F = V2.nn F' := by rw [nn_count, nn_count, hF.count_eq]
  have h5 := h2 i
  have h6 := h3 i
  simp only [← h4, ← P.wd_D_perm h hF, ← h1] at h6
  have h7 := norm_sub_le (KOp.tr (P.wd h F) i
    - ∫ p, -(α i : ℂ) * ft (rtV h) 0 * V2.nn F * gs (e i) p * ((P.wd h F).a i).D p)
    (KOp.tr (P.wd h F') i
    - ∫ p, -(α i : ℂ) * ft (rtV h) 0 * V2.nn F * gs (e i) p * ((P.wd h F).a i).D p)
  rw [sub_sub_sub_cancel_right] at h7
  linarith

end Par

end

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
    have h1 : ∀ j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S,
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
    have h1 : ∀ j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ S,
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

theorem La_low (hδ : 0 < δ) (S : ℝ) {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m)
    (hL : ∀ x ∈ L, x.1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S →
      |La h (exp s) (exp s * (exp σ + δ)) m L| ≤ C := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have ho : od (fo m L) ≤ -2 := by simp only [od, h1, h2.length_eq]; omega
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
  have ho : od (fo m L) ≤ -2 := by rw [ho']; omega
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

/-- bounded partial derivatives give joint continuity -/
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

end BeatLieb.V2
