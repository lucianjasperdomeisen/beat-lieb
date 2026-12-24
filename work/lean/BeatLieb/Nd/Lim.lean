module

public import BeatLieb.V2.Lim
public import BeatLieb.Nd.TwD

/-!
# Bounds, joint continuity and limits of the functional on words

* `TT_low`: `|τ(w)| ≤ C e^σ` for bounded `s` and `σ ≤ S`.
* `TT_cont`: joint continuity in `(s, σ)`.
* `TT_high`: `|τ(m; ps) - τ(m; qs)| ≤ C e^(-σ/2)` for `σ ≥ 0`, if `ps` and `qs` have the same length.
  The part of a word that is linear in `V` has the same trace of the diagonal for both.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

/-! ### Expansion in `V` to second order -/

/-- the scalar symbol of a letter without `V` -/
def lD (e : ℝ) (p : E3) : Lt → ℂ
  | none => gs e p
  | some j => 2 * π * I * (p j : ℂ)
/-- the scalar symbol of a word without `V` -/
def wD (e : ℝ) (F : List Lt) (p : E3) : ℂ := (F.map (lD e p)).prod

theorem wD_perm (e : ℝ) {F F' : List Lt} (hF : F.Perm F') (p : E3) : wD e F p = wD e F' p :=
  (hF.map _).prod_eq

section
variable {J : Type} {w : Wt J}

/-- `A = A₀ + A₁ + A₂`: a scalar multiplier `d` of order `s`, a kernel of order `s-2` whose diagonal
has the trace `κ`, and a kernel of order `s-4` -/
def IsE2 (s : ℤ) (A : KOp ν w) (d κ : J → E3 → ℂ) : Prop :=
  ∃ (A₀ : V2.KOp w) (A₁ A₂ : KOp ν w), A = KOp.di A₀ + A₁ + A₂ ∧ V2.KOp.IsD A₀ ∧ V2.KOp.W s A₀ ∧
    KOp.Kn (s - 2) A₁ ∧ KOp.Kn (s - 4) A₂ ∧ (∀ i p, (A₀.a i).D p = d i p) ∧
    ∀ i p, ∑ a, ((A₁ a a).a i).k p p = κ i p

theorem IsE2.mul {s t : ℤ} {A B : KOp ν w} {d d' κ κ' : J → E3 → ℂ} (hA : IsE2 s A d κ)
    (hB : IsE2 t B d' κ') :
    IsE2 (s + t) (A * B) (fun i p => d i p * d' i p) fun i p => d i p * κ' i p + κ i p * d' i p := by
  obtain ⟨A₀, A₁, A₂, rfl, a0, a0', a1, a2, hd, ha⟩ := hA
  obtain ⟨B₀, B₁, B₂, rfl, b0, b0', b1, b2, hd', hb⟩ := hB
  have a0'' : KOp.W s (KOp.di A₀ : KOp ν w) := KOp.W.di a0'
  have b0'' : KOp.W t (KOp.di B₀ : KOp ν w) := KOp.W.di b0'
  refine ⟨A₀ * B₀, KOp.di A₀ * B₁ + A₁ * KOp.di B₀,
    A₁ * B₁ + KOp.di A₀ * B₂ + A₂ * KOp.di B₀ + A₁ * B₂ + A₂ * B₁ + A₂ * B₂, ?_, a0.mul b0,
    a0'.mul b0', ?_, ?_, fun i p => ?_, ?_⟩
  · rw [← KOp.di_mul]; simp only [mul_add, add_mul]; abel
  · exact ((a0''.mul_Kn b1).mono (by omega)).add ((a1.mul_W b0'').mono (by omega))
  · refine KOp.Kn.add (KOp.Kn.add (KOp.Kn.add (KOp.Kn.add (KOp.Kn.add ?_ ?_) ?_) ?_) ?_) ?_
    · exact (a1.mul b1).mono (by omega)
    · exact (a0''.mul_Kn b2).mono (by omega)
    · exact (a2.mul_W b0'').mono (by omega)
    · exact (a1.mul b2).mono (by omega)
    · exact (a2.mul b1).mono (by omega)
    · exact (a2.mul b2).mono (by omega)
  · rw [V2.KOp.mul_D, hd, hd']
  · intro i p
    beta_reduce
    rw [← ha, ← hb, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.add_apply, KOp.di_mul_co, KOp.mul_di_co]
    simp only [V2.KOp.add_k, V2.KOp.mul_k, a0 i, b0 i, (a1 a a).1 i, (b1 a a).1 i, hd, hd',
      zero_mul, mul_zero, integral_zero, add_zero, zero_add]

theorem IsE2.tr {s : ℤ} {A : KOp ν w} {d κ : J → E3 → ℂ} (hA : IsE2 s A d κ) (hs : s ≤ -2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖KOp.tr A i - ∫ p, κ i p‖ ≤ C * w.l i ^ (s - 1) := by
  obtain ⟨A₀, A₁, A₂, rfl, a0, a0', a1, a2, -, ha⟩ := hA
  obtain ⟨C, hC, h1⟩ := KOp.tr_bound a2 (by omega)
  refine ⟨C, hC, fun i => ?_⟩
  have t0 : KOp.Tc (KOp.di A₀ : KOp ν w) := (KOp.W.di a0').tc hs
  have t1 : KOp.Tc A₁ := a1.tc (by omega)
  have t2 : KOp.Tc A₂ := a2.tc (by omega)
  have e0 : KOp.tr (KOp.di A₀ : KOp ν w) i = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [KOp.di_co, ite_eq_left rfl]
    change ∫ p, (A₀.a i).k p p = 0
    simp [a0 i]
  have e1 : KOp.tr A₁ i = ∫ p, κ i p := by
    simp only [← ha]
    rw [integral_finsetSum _ fun a _ => V2.KOp.integrable_diag (t1 a a) i]
    rfl
  rw [KOp.tr_add (t0.add t1) t2, KOp.tr_add t0 t1, e0, e1, zero_add, add_sub_cancel_left]
  have := h1 i
  rwa [show s - 4 + 3 = s - 1 by ring] at this

theorem isE2_dj (j : Fin 3) :
    IsE2 1 (dj ν w j) (fun _ p => 2 * π * I * (p j : ℂ)) fun _ _ => 0 :=
  ⟨V2.dj w j, 0, 0, by simp [dj], isD_dj j, V2.W_dj j, KOp.Kn.zero _, KOp.Kn.zero _,
    fun _ _ => rfl, fun _ _ => Finset.sum_eq_zero fun _ _ => rfl⟩

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

/-- the free resolvent -/
def G0 (ν : ℕ) : KOp ν w := KOp.di P.toPar.G0

theorem W_G0 : KOp.W (-2) (P.G0 ν) := KOp.W.di P.toPar.W_G0

theorem G0_mul_Hr : P.G0 ν * P.Hr h = 1 + P.ca ν * (P.G0 ν * Mr (rtV h) w) := by
  have hr : ∀ a b, (1 + P.ca ν * (P.G0 ν * Mr (rtV h) w)) a b
      = (if a = b then 1 else 0) + P.toPar.ca * (P.toPar.G0 * V2.Mr w ((rtV h).rt a b)) := fun a b => by
    rw [Matrix.add_apply, Matrix.one_apply, ca, G0, KOp.di_mul_co, KOp.di_mul_co, Mr_co]
  refine KOp.ext' (fun a b i p => ?_) fun a b i p q => ?_
  · rw [hr, G0, KOp.di_mul_co, V2.KOp.mul_D, Hr_D, V2.KOp.add_D, V2.KOp.mul_D, V2.KOp.mul_D, V2.Mr_D,
      mul_zero, mul_zero, add_zero]
    split_ifs
    · exact gs_mul (P.pos i) p
    · rw [mul_zero]; rfl
  · rw [hr, G0, KOp.di_mul_co]
    have h1 : ((if a = b then 1 else 0 : V2.KOp w).a i).k p q = 0 := by split_ifs <;> rfl
    simp only [V2.KOp.mul_k, V2.Par.G0, V2.KOp.dg_D, V2.KOp.dg_k, Hr_k, zero_mul, integral_zero,
      add_zero, V2.KOp.add_k, h1, zero_add, V2.Par.ca, V2.KOp.cc, V2.Mr_k, V2.Mr_D, fF]
    ring

theorem Gr_eq : P.Gr h = P.G0 ν - P.ca ν * (P.G0 ν * Mr (rtV h) w * P.Gr h) := by
  have h1 := congrArg (· * P.Gr h) (P.G0_mul_Hr h)
  simp only [mul_assoc, P.Hr_mul_Gr, mul_one, add_mul, one_mul] at h1
  rw [mul_assoc (P.G0 ν)]
  exact eq_sub_of_add_eq h1.symm

theorem isE2_Gr : IsE2 (-2) (P.Gr h) (fun i p => gs (e i) p) fun i p =>
    -(α i : ℂ) * (∑ a, fF (rtV h) a a 0) * gs (e i) p * gs (e i) p := by
  have hV : KOp.Kn 0 (Mr (rtV h) w) := kn_Mr (rtV h)
  have h1 : P.Gr h = P.G0 ν + -(P.ca ν * (P.G0 ν * Mr (rtV h) w * P.G0 ν))
      + P.ca ν * (P.G0 ν * Mr (rtV h) w * (P.ca ν * (P.G0 ν * Mr (rtV h) w * P.Gr h))) := by
    conv_lhs => rw [P.Gr_eq h, P.Gr_eq h]
    simp only [mul_sub, mul_assoc]
    abel
  refine ⟨P.toPar.G0, -(P.ca ν * (P.G0 ν * Mr (rtV h) w * P.G0 ν)), _, h1, P.toPar.isD_G0,
    P.toPar.W_G0, ?_, ?_, fun _ _ => rfl, ?_⟩
  · have := (P.W_ca.mul_Kn ((P.W_G0.mul_Kn hV).mul_W P.W_G0)).smul (-1)
    rw [neg_one_smul] at this
    exact this.mono (by norm_num)
  · exact (P.W_ca.mul_Kn ((P.W_G0.mul_Kn hV).mul (P.W_ca.mul_Kn
      ((P.W_G0.mul_Kn hV).mul_W (P.W_Gr h))))).mono (by norm_num)
  · intro i p
    beta_reduce
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.neg_apply, ca, G0, KOp.di_mul_co, KOp.mul_di_co, KOp.di_mul_co, Mr_co]
    simp only [V2.KOp.neg_k, V2.Par.ca, V2.KOp.cc, V2.KOp.mul_k, V2.KOp.mul_D, V2.Par.G0, V2.KOp.dg_D,
      V2.KOp.dg_k, V2.Mr_D, V2.Mr_k, mul_zero, zero_mul, integral_zero, add_zero, zero_add, sub_self,
      fF]
    ring

/-- the diagonal of the part linear in `V` -/
theorem isE2_wd (F : List Lt) : IsE2 (od F) (P.wd h F) (fun i p => wD (e i) F p) fun i p =>
    -(α i : ℂ) * (∑ a, fF (rtV h) a a 0) * V2.nn F * gs (e i) p * wD (e i) F p := by
  induction F with
  | nil =>
    refine ⟨1, 0, 0, by simp [KOp.di_one], V2.KOp.IsD.one, V2.KOp.W.one, KOp.Kn.zero _,
      KOp.Kn.zero _, fun _ _ => rfl, fun i p => ?_⟩
    simp [V2.nn]
  | cons a F ih =>
    cases a with
    | none =>
      have h1 := (P.isE2_Gr h).mul ih
      rw [od_none, wd_cons]
      obtain ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, h7, h8⟩ := h1
      refine ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, h7, fun i p => ?_⟩
      rw [h8]
      beta_reduce
      have : wD (e i) (none :: F) p = gs (e i) p * wD (e i) F p := by simp [wD, lD]
      rw [this]
      simp only [V2.nn]
      push_cast; ring
    | some j =>
      have h1 := (isE2_dj (ν := ν) (w := w) j).mul ih
      rw [od_some, wd_cons]
      obtain ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, h7, h8⟩ := h1
      have e1 : ∀ i p, wD (e i) (some j :: F) p = 2 * π * I * (p j : ℂ) * wD (e i) F p :=
        fun i p => by simp [wD, lD]
      refine ⟨A₀, A₁, A₂, h2, h3, h4, h5, h6, fun i p => (h7 i p).trans (e1 i p).symm,
        fun i p => ?_⟩
      rw [h8]
      beta_reduce
      rw [e1]
      simp only [V2.nn]
      ring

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
  simp only [← h4, ← wD_perm (e i) hF, ← h1] at h6
  have h7 := norm_sub_le (KOp.tr (P.wd h F) i
    - ∫ p, -(α i : ℂ) * (∑ a, fF (rtV h) a a 0) * V2.nn F * gs (e i) p * wD (e i) F p)
    (KOp.tr (P.wd h F') i
    - ∫ p, -(α i : ℂ) * (∑ a, fF (rtV h) a a 0) * V2.nn F * gs (e i) p * wD (e i) F p)
  rw [sub_sub_sub_cancel_right] at h7
  linarith

end Par

end

/-! ### The functional on words -/

section
variable {δ : ℝ}


theorem par_l (hδ : 0 < δ) (S : ℝ) :
    Par (wl S) (fun z => exp z.1.1) (fun z => exp z.1.1 * (exp z.1.2 + δ)) :=
  ⟨V2.par_l hδ S⟩

theorem par_h (hδ : 0 < δ) (S : ℝ) :
    Par (wh S) (fun z => exp z.1.1) (fun z => exp z.1.1 * (exp z.1.2 + δ)) :=
  ⟨V2.par_h hδ S⟩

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

end BeatLieb.V2.Nd
