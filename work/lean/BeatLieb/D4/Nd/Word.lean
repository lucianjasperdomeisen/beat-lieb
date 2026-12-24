module

public import BeatLieb.D4.Word
public import BeatLieb.D4.Nd.Reso

/-!
# Words in `G` and `∂ⱼ` for matrix potentials

`La m L` is the real part of the trace of `fo m L`. It does not change under permutations of `L`,
under rotations and (up to a sign) under reflections of the gaps. The combinatorics is the one of
`BeatLieb.D4.Word`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real
open scoped ComplexConjugate
open Complex (I)

noncomputable section

variable {ν : ℕ}

/-! ### Words as operators -/

variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- letters at one parameter -/
def rl (α e : ℝ) : Lt → RKm ν
  | none => Par.rg h α e
  | some j => fun a b =>
    if a = b then ⟨fun p => 2 * π * I * (p j : ℂ), fun _ _ => 0, fun _ _ => 0⟩
      else ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- words at one parameter -/
def rwd (α e : ℝ) : List Lt → RKm ν
  | [] => RKm.one
  | a :: F => (rl h α e a).mul (rwd α e F)

/-- the trace of a word -/
def tw (α e : ℝ) (F : List Lt) : ℂ := RKm.tr (rwd h α e F)

variable {J : Type} {w : Wt J}

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

/-- a letter as a family -/
def lt : Lt → KOp ν w
  | none => P.Gr h
  | some j => dj ν w j

/-- a word as a family -/
def wd (F : List Lt) : KOp ν w := (F.map (P.lt h)).prod

@[simp] theorem wd_nil : P.wd h [] = 1 := rfl
@[simp] theorem wd_cons (a : Lt) (F : List Lt) : P.wd h (a :: F) = P.lt h a * P.wd h F := by
  simp [wd]
@[simp] theorem wd_append (F F' : List Lt) : P.wd h (F ++ F') = P.wd h F * P.wd h F' := by
  simp [wd]

theorem lt_a (a : Lt) (i : J) : KOp.at (P.lt h a) i = rl h (α i) (e i) a := by
  cases a with
  | none => rfl
  | some j =>
    funext a b
    change (dj ν w j a b).a i = if a = b then _ else _
    rw [dj, KOp.di_co]
    split_ifs <;> rfl

theorem wd_a (F : List Lt) (i : J) : KOp.at (P.wd h F) i = rwd h (α i) (e i) F := by
  induction F with
  | nil => exact KOp.one_a i
  | cons a F ih => rw [wd_cons, KOp.mul_a, lt_a, ih]; rfl

theorem tr_wd (F : List Lt) (i : J) : KOp.tr (P.wd h F) i = tw h (α i) (e i) F := by
  rw [KOp.tr_a, wd_a]; rfl

theorem W_wd (F : List Lt) : KOp.W (od F) (P.wd h F) := by
  induction F with
  | nil => exact KOp.W.one
  | cons a F ih =>
    cases a with
    | none => rw [od_none]; exact (P.W_Gr h).mul ih
    | some j => rw [od_some]; exact (W_dj j).mul ih

theorem tc_wd {F : List Lt} (hF : od F ≤ -1) : KOp.Tc (P.wd h F) := (P.W_wd h F).tc hF

/-- derivatives in the same gap commute -/
theorem wd_g0_perm {L L' : Gl} (hL : L.Perm L') : P.wd h (g0 L) = P.wd h (g0 L') := by
  have h1 : (g0 L).Perm (g0 L') := hL.filterMap _
  have h2 : ∀ a ∈ g0 L, ∃ j, a = some j := by
    intro a ha
    rw [g0, List.mem_filterMap] at ha
    obtain ⟨x, -, hx⟩ := ha
    split_ifs at hx
    cases hx; exact ⟨_, rfl⟩
  refine (h1.map (P.lt h)).prod_eq' ?_
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun ha hb _ => ?_) (List.pairwise_of_forall fun _ _ => trivial)
  obtain ⟨i, rfl⟩ := h2 _ ha
  obtain ⟨j, rfl⟩ := h2 _ hb
  exact dj_comm i j

theorem wd_fo_perm (m : ℕ) {L L' : Gl} (hL : L.Perm L') :
    P.wd h (fo m L) = P.wd h (fo m L') := by
  induction m generalizing L L' with
  | zero => exact P.wd_g0_perm h hL
  | succ m ih =>
    have h1 : (dn L).Perm (dn L') := hL.filterMap _
    rw [fo, fo, wd_append, wd_append, wd_cons, wd_cons, P.wd_g0_perm h hL, ih h1]

theorem star_wd (F : List Lt) :
    star (P.wd h F) = ((-1 : ℂ) ^ (gl F).length) • P.wd h F.reverse := by
  induction F with
  | nil => simp [gl]
  | cons a F ih =>
    rw [wd_cons, star_mul, ih, List.reverse_cons, wd_append]
    cases a with
    | none => simp [lt, star_Gr, gl]
    | some j => simp [lt, star_dj, gl, pow_succ]

end Par

/-! ### One parameter point -/

theorem pt {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) : Par w1 (fun _ => α) (fun _ => e) :=
  ⟨D4.pt hα he⟩

/-- real part of the trace of the word `(m, L)` -/
def La (α e : ℝ) (m : ℕ) (L : Gl) : ℝ := (tw h α e (fo m L)).re

theorem tw_re (α e : ℝ) (F : List Lt) : (tw h α e F).re = La h α e (nn F) (gl F) := by
  rw [La, fo_gl]

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

theorem tw_cyc {F F' : List Lt} (hF : od F + od F' ≤ -1) :
    tw h α e (F ++ F') = tw h α e (F' ++ F) := by
  have := KOp.tr_comm ((pt hα he).W_wd h F) ((pt hα he).W_wd h F') hF ()
  rwa [← Par.wd_append, ← Par.wd_append, Par.tr_wd, Par.tr_wd] at this

theorem La_perm (m : ℕ) {L L' : Gl} (hL : L.Perm L') : La h α e m L = La h α e m L' := by
  have := congrArg (fun A => KOp.tr A ()) ((pt hα he).wd_fo_perm h m hL)
  simp only [Par.tr_wd] at this
  rw [La, La, this]

theorem tw_reverse (F : List Lt) :
    (tw h α e F).re = (-1) ^ (gl F).length * (tw h α e F.reverse).re := by
  have h1 := congrArg (fun A => KOp.tr A ()) ((pt hα he).star_wd h F)
  simp only [KOp.tr_star, KOp.tr_smul, Par.tr_wd] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.conj_re] at h2
  rw [h2]
  have h3 : ((-1 : ℂ) ^ (gl F).length) = (((-1) ^ (gl F).length : ℝ) : ℂ) := by push_cast; rfl
  rw [h3, Complex.re_ofReal_mul]

theorem La_wrap {m : ℕ} {j : Fin 4} {L : Gl} (hm : L.length + 3 ≤ 2 * m)
    (hL : ∀ x ∈ L, x.1 ≤ m) :
    La h α e m ((m, j) :: L) = La h α e m ((0, j) :: L) := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have h0 : od (fo m L) + od [some j] ≤ -1 := by
    simp only [od, h1, h2.length_eq, gl, nn, List.length_singleton]
    push_cast; omega
  rw [La_perm h hα he m (List.perm_append_singleton _ _).symm, La, La, fo_append_last,
    tw_cyc h hα he h0, fo_cons_zero]
  rfl

/-- gaps may be reduced mod `m` -/
theorem La_mod {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m) :
    La h α e m L = La h α e m (L.map fun x => (x.1 % m, x.2)) := by
  suffices H : ∀ A : Gl, (A ++ L).length + 2 ≤ 2 * m → (∀ x ∈ A, x.1 ≤ m) →
      La h α e m (A ++ L) = La h α e m (A ++ L.map fun x => (x.1 % m, x.2)) by
    simpa using H [] (by simpa using hm) (by simp)
  clear hm
  induction L with
  | nil => intro A _ _; rfl
  | cons x L ih =>
    intro A hA hA'
    obtain ⟨a, j⟩ := x
    have hL' : ∀ x ∈ L, x.1 ≤ m := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have ha : a ≤ m := hL (a, j) List.mem_cons_self
    simp only [List.length_append, List.length_cons] at hA
    have step : La h α e m (A ++ (a, j) :: L) = La h α e m ((A ++ [(a % m, j)]) ++ L) := by
      rcases ha.lt_or_eq with h1 | h1
      · rw [Nat.mod_eq_of_lt h1]; simp
      · subst h1
        rw [Nat.mod_self, La_perm h hα he a (List.perm_middle (a := (a, j)) (l₁ := A) (l₂ := L)),
          La_wrap h hα he (by simp only [List.length_append]; omega) (by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            exacts [hA' x hx, hL' x hx])]
        refine La_perm h hα he a ?_
        rw [List.append_assoc]
        exact (List.perm_middle (a := (0, j)) (l₁ := A) (l₂ := L)).symm
    rw [step, ih hL' (A ++ [(a % m, j)]) (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hA' x hx
        · rw [List.mem_singleton] at hx; subst hx
          exact (Nat.mod_le _ _).trans ha)]
    simp

/-- **rotation** by one gap -/
theorem La_rot1 {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 < m) :
    La h α e m L = La h α e m (L.map fun x => ((x.1 + 1) % m, x.2)) := by
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ x ∈ L, x.1 ≤ m := fun x hx => Nat.lt_succ_iff.mp (hL x hx)
  obtain ⟨h2, h3⟩ := fo_spec m L h1
  have h4 : od (fo m L) + od [none] ≤ -1 := by
    simp only [od, h2, h3.length_eq, gl, nn, List.map_nil, List.length_nil]
    push_cast; omega
  have h5 : La h α e (m + 1) L = La h α e (m + 1) (L.map up) := by
    rw [La, La, fo_succ_of_le m L h1, tw_cyc h hα he h4, fo_map_up]; rfl
  rw [h5, La_mod h hα he (by simpa using hm) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hL y hy), List.map_map]
  rfl

/-- **rotation** -/
theorem La_rot {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 < m) (r : ℕ) :
    La h α e m L = La h α e m (L.map fun x => ((x.1 + r) % m, x.2)) := by
  induction r with
  | zero =>
    congr 1
    refine (List.map_id' L).symm.trans (List.map_congr_left fun x hx => ?_)
    simp [Nat.mod_eq_of_lt (hL x hx)]
  | succ r ih =>
    rw [ih, La_rot1 h hα he (by simpa using hm) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ (by omega)), List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [add_assoc]

/-- **reflection** -/
theorem La_refl {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m) :
    La h α e m L = (-1) ^ L.length * La h α e m (L.map fun x => ((m - x.1) % m, x.2)) := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  obtain ⟨h3, h4⟩ := gl_reverse (fo m L)
  rw [La, tw_reverse h hα he, tw_re, h4, h1, h2.length_eq, La_perm h hα he m h3, h1,
    La_perm h hα he m (h2.map _), La_mod h hα he (by simpa using hm) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Nat.sub_le _ _), List.map_map]
  rfl

end

/-! ### The functional on words `(m; pairs)` -/

/-- `τ(m; pairs) = E^(m-e) ∑ Re tr`, at coupling `α` and total energy `ε` of the resolvent -/
def Tw (α E ε : ℝ) (m : ℕ) (ps : List (ℕ × ℕ)) : ℝ :=
  E ^ m * E⁻¹ ^ ps.length * sA ps (La h α ε m)

section
variable {α ε : ℝ} (hα : 0 ≤ α) (he : 0 < ε) (E : ℝ)
include hα he

theorem PI_La (m : ℕ) : PI (La h α ε m) := fun _ _ hL => La_perm h hα he m hL

theorem Tw_perm (m : ℕ) {ps qs : List (ℕ × ℕ)} (hp : ps.Perm qs) :
    Tw h α E ε m ps = Tw h α E ε m qs := by
  rw [Tw, Tw, hp.length_eq, sA_perm (PI_La h hα he m) hp]

theorem Tw_swap (m a b : ℕ) (ps : List (ℕ × ℕ)) :
    Tw h α E ε m ((a, b) :: ps) = Tw h α E ε m ((b, a) :: ps) := by
  rw [Tw, Tw, sA_swap (PI_La h hα he m)]; rfl

theorem Tw_rot {m : ℕ} {ps : List (ℕ × ℕ)} (hm : ps.length + 1 ≤ m)
    (hp : ∀ p ∈ ps, p.1 < m ∧ p.2 < m) (r : ℕ) :
    Tw h α E ε m ps = Tw h α E ε m (ps.map fun p => ((p.1 + r) % m, (p.2 + r) % m)) := by
  rw [Tw, Tw, List.length_map, sA_map (fun a => (a + r) % m)]
  congr 1
  refine sA_congr fun L h1 h2 => La_rot h hα he (by omega) (fun x hx => ?_) r
  obtain ⟨p, hp', h3 | h3⟩ := h2 x hx
  · rw [h3]; exact (hp p hp').1
  · rw [h3]; exact (hp p hp').2

theorem Tw_refl {m : ℕ} {ps : List (ℕ × ℕ)} (hm : ps.length + 1 ≤ m)
    (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) :
    Tw h α E ε m ps = Tw h α E ε m (ps.map fun p => ((m - p.1) % m, (m - p.2) % m)) := by
  rw [Tw, Tw, List.length_map, sA_map (fun a => (m - a) % m)]
  congr 1
  refine sA_congr fun L h1 h2 => ?_
  rw [La_refl h hα he (by omega) (fun x hx => ?_), h1, pow_mul]
  · simp
  obtain ⟨p, hp', h3 | h3⟩ := h2 x hx
  · rw [h3]; exact (hp p hp').1
  · rw [h3]; exact (hp p hp').2

theorem Tw_mod {m : ℕ} {ps : List (ℕ × ℕ)} (hm : ps.length + 1 ≤ m)
    (hp : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m) :
    Tw h α E ε m ps = Tw h α E ε m (ps.map fun p => (p.1 % m, p.2 % m)) := by
  rw [Tw, Tw, List.length_map, sA_map (fun a => a % m)]
  congr 1
  refine sA_congr fun L h1 h2 => La_mod h hα he (by omega) (fun x hx => ?_)
  obtain ⟨p, hp', h3 | h3⟩ := h2 x hx
  · rw [h3]; exact (hp p hp').1
  · rw [h3]; exact (hp p hp').2

end

end

end BeatLieb.D4.Nd
