module

public import BeatLieb.V2.Res
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Perm.Basic

/-!
# Words in `G` and `∂ⱼ`

A flat word is a list of letters: `none` is `G`, `some j` is `∂ⱼ`. `nn F` is the number of `G`'s, and
`gl F` lists the derivatives as pairs `(gap, j)`, where the gap is the number of `G`'s before the
letter. `fo m L` rebuilds a word from these data.

`La m L` is the real part of the trace of `fo m L`. It does not change under permutations of `L`,
under rotations and (up to a sign) under reflections of the gaps.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real
open scoped ComplexConjugate
open Complex (I)

noncomputable section

/-- a letter: `none = G`, `some j = ∂ⱼ` -/
abbrev Lt := Option (Fin 3)
/-- positions of derivatives: `(gap, j)` -/
abbrev Gl := List (ℕ × Fin 3)

/-! ### Combinatorics -/

/-- number of `G`'s -/
def nn : List Lt → ℕ
  | [] => 0
  | none :: F => nn F + 1
  | some _ :: F => nn F

/-- move one gap to the right -/
def up (x : ℕ × Fin 3) : ℕ × Fin 3 := (x.1 + 1, x.2)

/-- the derivatives with their gaps -/
def gl : List Lt → Gl
  | [] => []
  | none :: F => (gl F).map up
  | some j :: F => (0, j) :: gl F

/-- the letters in gap `0` -/
def g0 (L : Gl) : List Lt := L.filterMap fun x => if x.1 = 0 then some (some x.2) else none
/-- the other letters, one gap to the left -/
def dn (L : Gl) : Gl := L.filterMap fun x => if x.1 = 0 then none else some (x.1 - 1, x.2)

/-- the word with `m` factors `G` and the derivatives `L` -/
def fo : ℕ → Gl → List Lt
  | 0, L => g0 L
  | m + 1, L => g0 L ++ none :: fo m (dn L)

@[simp] theorem g0_nil : g0 [] = [] := rfl
@[simp] theorem dn_nil : dn [] = [] := rfl
@[simp] theorem g0_cons_zero (j : Fin 3) (L : Gl) : g0 ((0, j) :: L) = some j :: g0 L := by simp [g0]
@[simp] theorem dn_cons_zero (j : Fin 3) (L : Gl) : dn ((0, j) :: L) = dn L := by simp [dn]
@[simp] theorem g0_map_up (L : Gl) : g0 (L.map up) = [] := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [g0, up]
@[simp] theorem dn_map_up (L : Gl) : dn (L.map up) = L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [dn, up]
theorem g0_append (L L' : Gl) : g0 (L ++ L') = g0 L ++ g0 L' := List.filterMap_append
theorem dn_append (L L' : Gl) : dn (L ++ L') = dn L ++ dn L' := List.filterMap_append

theorem fo_cons_zero (m : ℕ) (j : Fin 3) (L : Gl) : fo m ((0, j) :: L) = some j :: fo m L := by
  cases m <;> simp [fo]

theorem fo_map_up (m : ℕ) (L : Gl) : fo (m + 1) (L.map up) = none :: fo m L := by simp [fo]

/-- a word is determined by `nn` and `gl` -/
theorem fo_gl (F : List Lt) : fo (nn F) (gl F) = F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    cases a with
    | none => rw [nn, gl, fo_map_up, ih]
    | some j => rw [nn, gl, fo_cons_zero, ih]

theorem nn_append (F F' : List Lt) : nn (F ++ F') = nn F + nn F' := by
  induction F with
  | nil => simp [nn]
  | cons a F ih => cases a <;> simp [nn, ih]; omega

theorem gl_append (F F' : List Lt) :
    gl (F ++ F') = gl F ++ (gl F').map fun x => (x.1 + nn F, x.2) := by
  induction F with
  | nil => simp [gl, nn]
  | cons a F ih =>
    cases a with
    | none => simp [gl, nn, ih, up, Function.comp_def, add_assoc]
    | some j => simp [gl, nn, ih]

theorem gl_le (F : List Lt) : ∀ x ∈ gl F, x.1 ≤ nn F := by
  induction F with
  | nil => simp [gl]
  | cons a F ih =>
    cases a with
    | none =>
      intro x hx
      rw [gl, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := ih y hy
      simp only [up, nn]; omega
    | some j =>
      intro x hx
      rw [gl, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp
      · exact ih x hx

/-- appending a letter to the last gap -/
theorem fo_append_last (m : ℕ) (j : Fin 3) (L : Gl) : fo m (L ++ [(m, j)]) = fo m L ++ [some j] := by
  induction m generalizing L with
  | zero => simp [fo, g0_append]
  | succ m ih =>
    have h1 : g0 [(m + 1, j)] = [] := by simp [g0]
    have h2 : dn [(m + 1, j)] = [(m, j)] := by simp [dn]
    rw [fo, g0_append, dn_append, h1, h2, ih, fo]; simp

/-- if the last gap is empty, the word ends with `G` -/
theorem fo_succ_of_le (m : ℕ) (L : Gl) (hL : ∀ x ∈ L, x.1 ≤ m) : fo (m + 1) L = fo m L ++ [none] := by
  induction m generalizing L with
  | zero =>
    have : dn L = [] := by
      rw [dn, List.filterMap_eq_nil_iff]
      intro x hx
      have := hL x hx
      simp [Nat.le_zero.mp this]
    simp [fo, this]
  | succ m ih =>
    have h1 : ∀ x ∈ dn L, x.1 ≤ m := by
      intro x hx
      rw [dn, List.mem_filterMap] at hx
      obtain ⟨y, hy, h2⟩ := hx
      have := hL y hy
      split_ifs at h2
      cases h2; simp only; omega
    rw [fo, ih _ h1, fo]; simp

theorem gl_g0 (L : Gl) : nn (g0 L) = 0 ∧ gl (g0 L) = L.filter fun x => x.1 = 0 := by
  induction L with
  | nil => simp [nn, gl]
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    by_cases hx : a = 0
    · subst hx; simp [nn, gl, ih.1, ih.2]
    · have : g0 ((a, b) :: L) = g0 L := by simp [g0, hx]
      rw [this]; simp [ih.1, ih.2, hx]

theorem up_dn (L : Gl) : (dn L).map up = L.filter fun x => ¬x.1 = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    by_cases hx : a = 0
    · subst hx; simpa using ih
    · have : dn ((a, b) :: L) = (a - 1, b) :: dn L := by simp [dn, hx]
      rw [this, List.map_cons, ih]
      have h1 : a - 1 + 1 = a := by omega
      simp [hx, up, h1]

/-- `fo m L` has the data `(m, L)` -/
theorem fo_spec (m : ℕ) (L : Gl) (hL : ∀ x ∈ L, x.1 ≤ m) :
    nn (fo m L) = m ∧ (gl (fo m L)).Perm L := by
  induction m generalizing L with
  | zero =>
    refine ⟨(gl_g0 L).1, ?_⟩
    rw [fo, (gl_g0 L).2, List.filter_eq_self.mpr]
    intro x hx
    simpa using hL x hx
  | succ m ih =>
    have h1 : ∀ x ∈ dn L, x.1 ≤ m := by
      intro x hx
      rw [dn, List.mem_filterMap] at hx
      obtain ⟨y, hy, h2⟩ := hx
      have := hL y hy
      split_ifs at h2
      cases h2; simp only; omega
    obtain ⟨h2, h3⟩ := ih _ h1
    refine ⟨by simp [fo, nn_append, nn, h2, (gl_g0 L).1], ?_⟩
    rw [fo, gl_append, (gl_g0 L).1, (gl_g0 L).2]
    simp only [gl, add_zero, List.map_id']
    have h4 := h3.map up
    rw [up_dn] at h4
    refine (h4.append_left _).trans ?_
    simpa using List.filter_append_perm (fun x : ℕ × Fin 3 => x.1 = 0) L

/-- the order of a word -/
def od (F : List Lt) : ℤ := (gl F).length - 2 * nn F

theorem od_append (F F' : List Lt) : od (F ++ F') = od F + od F' := by
  simp only [od, nn_append, gl_append, List.length_append, List.length_map]; push_cast; ring
theorem od_none (F : List Lt) : od (none :: F) = -2 + od F := by
  simp only [od, nn, gl, List.length_map]; push_cast; ring
theorem od_some (j : Fin 3) (F : List Lt) : od (some j :: F) = 1 + od F := by
  simp only [od, nn, gl, List.length_cons]; push_cast; ring

theorem gl_reverse (F : List Lt) :
    (gl F.reverse).Perm ((gl F).map fun x => (nn F - x.1, x.2)) ∧ nn F.reverse = nn F := by
  induction F with
  | nil => simp [gl, nn]
  | cons a F ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases a with
    | none =>
      refine ⟨?_, by simp [nn_append, ih2, nn]⟩
      rw [List.reverse_cons, gl_append]
      simpa [gl, nn, up, Function.comp_def] using ih1
    | some j =>
      refine ⟨?_, by simp [nn_append, ih2, nn]⟩
      rw [List.reverse_cons, gl_append]
      simp only [gl, List.map_cons, List.map_nil, nn, zero_add, Nat.sub_zero, ih2]
      exact (List.perm_append_singleton _ _).trans (ih1.cons _)

/-! ### Words as operators -/

variable {φ : E3 → ℂ} (h : RT φ)

/-- letters at one parameter -/
def rl (α e : ℝ) : Lt → RK
  | none => Par.rg h α e
  | some j => ⟨fun p => 2 * π * I * (p j : ℂ), fun _ _ => 0⟩

/-- words at one parameter -/
def rwd (α e : ℝ) : List Lt → RK
  | [] => RK.one
  | a :: F => (rl h α e a).mul (rwd α e F)

/-- the trace of a word -/
def tw (α e : ℝ) (F : List Lt) : ℂ := (rwd h α e F).tr

variable {J : Type} {w : Wt J}

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

/-- a letter as a family -/
def lt : Lt → KOp w
  | none => P.Gr h
  | some j => dj w j

/-- a word as a family -/
def wd (F : List Lt) : KOp w := (F.map (P.lt h)).prod

@[simp] theorem wd_nil : P.wd h [] = 1 := rfl
@[simp] theorem wd_cons (a : Lt) (F : List Lt) : P.wd h (a :: F) = P.lt h a * P.wd h F := by
  simp [wd]
@[simp] theorem wd_append (F F' : List Lt) : P.wd h (F ++ F') = P.wd h F * P.wd h F' := by
  simp [wd]

theorem lt_a (a : Lt) (i : J) : (P.lt h a).a i = rl h (α i) (e i) a := by cases a <;> rfl

theorem wd_a (F : List Lt) (i : J) : (P.wd h F).a i = rwd h (α i) (e i) F := by
  induction F with
  | nil => rfl
  | cons a F ih => rw [wd_cons, KOp.mul_a, lt_a, ih]; rfl

theorem tr_wd (F : List Lt) (i : J) : KOp.tr (P.wd h F) i = tw h (α i) (e i) F := by
  rw [KOp.tr, wd_a]; rfl

theorem W_wd (F : List Lt) : KOp.W (od F) (P.wd h F) := by
  induction F with
  | nil => exact KOp.W.one
  | cons a F ih =>
    cases a with
    | none => rw [od_none]; exact (P.W_Gr h).mul ih
    | some j => rw [od_some]; exact (W_dj j).mul ih

theorem tc_wd {F : List Lt} (hF : od F ≤ -2) : KOp.Tc (P.wd h F) := (P.W_wd h F).tc hF

/-- derivatives in the same gap commute -/
theorem wd_g0_perm {L L' : Gl} (hL : L.Perm L') : P.wd h (g0 L) = P.wd h (g0 L') := by
  have h1 : (g0 L).Perm (g0 L') := hL.filterMap _
  have h2 : ∀ a ∈ g0 L, KOp.IsD (P.lt h a) := by
    intro a ha
    rw [g0, List.mem_filterMap] at ha
    obtain ⟨x, -, hx⟩ := ha
    split_ifs at hx
    cases hx; exact isD_dj _
  refine (h1.map (P.lt h)).prod_eq' ?_
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb _ => (h2 _ ha).comm (h2 _ hb))
    (List.pairwise_of_forall fun _ _ => trivial)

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

/-- the trivial weight -/
def w1 : Wt Unit := ⟨fun _ => 1, fun _ => le_rfl⟩

theorem pt {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) : Par w1 (fun _ => α) (fun _ => e) :=
  ⟨fun _ => hα, ⟨α, hα, fun _ => le_rfl⟩, ⟨e, he, fun _ => by simp [w1]⟩,
    ⟨e, he.le, fun _ => by simp [w1]⟩⟩

/-- real part of the trace of the word `(m, L)` -/
def La (α e : ℝ) (m : ℕ) (L : Gl) : ℝ := (tw h α e (fo m L)).re

theorem tw_re (α e : ℝ) (F : List Lt) : (tw h α e F).re = La h α e (nn F) (gl F) := by
  rw [La, fo_gl]

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

theorem tw_cyc {F F' : List Lt} (hF : od F + od F' ≤ -2) :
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

theorem La_wrap {m : ℕ} {j : Fin 3} {L : Gl} (hm : L.length + 3 ≤ 2 * m)
    (hL : ∀ x ∈ L, x.1 ≤ m) :
    La h α e m ((m, j) :: L) = La h α e m ((0, j) :: L) := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have h0 : od (fo m L) + od [some j] ≤ -2 := by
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
  have h4 : od (fo m L) + od [none] ≤ -2 := by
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

/-! ### Sums over the indices of pairs -/

/-- sum over `j₁, …, j_e`, where the `k`-th pair `(a,b)` stands for `(a, j_k), (b, j_k)` -/
def sA : List (ℕ × ℕ) → (Gl → ℝ) → ℝ
  | [], f => f []
  | (a, b) :: ps, f => ∑ j : Fin 3, sA ps fun L => f ((a, j) :: (b, j) :: L)

theorem sA_congr {ps : List (ℕ × ℕ)} {f g : Gl → ℝ}
    (hfg : ∀ L : Gl, L.length = 2 * ps.length → (∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) →
      f L = g L) : sA ps f = sA ps g := by
  induction ps generalizing f g with
  | nil => exact hfg [] rfl (by simp)
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    refine Finset.sum_congr rfl fun j _ => ih fun L h1 h2 => ?_
    refine hfg _ (by simp [h1]; ring) fun x hx => ?_
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨(a, b), by simp, Or.inl rfl⟩
    · exact ⟨(a, b), by simp, Or.inr rfl⟩
    · obtain ⟨p, hp, hp'⟩ := h2 x hx
      exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩

theorem sA_map (u : ℕ → ℕ) (ps : List (ℕ × ℕ)) (f : Gl → ℝ) :
    sA (ps.map fun p => (u p.1, u p.2)) f = sA ps fun L => f (L.map fun x => (u x.1, x.2)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih]; rfl

theorem sA_append (ps qs : List (ℕ × ℕ)) (f : Gl → ℝ) :
    sA (ps ++ qs) f = sA ps fun L => sA qs fun L' => f (L ++ L') := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    exact Finset.sum_congr rfl fun j _ => ih _

theorem sA_add (ps : List (ℕ × ℕ)) (f g : Gl → ℝ) :
    sA ps (fun L => f L + g L) = sA ps f + sA ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [sA, ih, Finset.sum_add_distrib]

theorem sA_mul (ps : List (ℕ × ℕ)) (c : ℝ) (f : Gl → ℝ) :
    sA ps (fun L => c * f L) = c * sA ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [sA, ih, Finset.mul_sum]

theorem sA_zero (ps : List (ℕ × ℕ)) : sA ps (fun _ => 0) = 0 := by
  have := sA_mul ps 0 fun _ => 0
  simpa using this

theorem sA_sum {ι : Type*} (S : Finset ι) (ps : List (ℕ × ℕ)) (f : ι → Gl → ℝ) :
    sA ps (fun L => ∑ a ∈ S, f a L) = ∑ a ∈ S, sA ps (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using sA_zero ps
  | insert a S ha ih => simp only [Finset.sum_insert ha, sA_add, ih]

/-- a function of lists that does not depend on the order -/
def PI (f : Gl → ℝ) : Prop := ∀ L L' : Gl, L.Perm L' → f L = f L'

theorem PI.cons {f : Gl → ℝ} (hf : PI f) (x : ℕ × Fin 3) : PI fun L => f (x :: L) :=
  fun _ _ hL => hf _ _ (hL.cons x)

theorem sA_swap {f : Gl → ℝ} (hf : PI f) (a b : ℕ) (ps : List (ℕ × ℕ)) :
    sA ((a, b) :: ps) f = sA ((b, a) :: ps) f :=
  Finset.sum_congr rfl fun _ _ => congrArg (sA ps) (funext fun _ => hf _ _ (List.Perm.swap _ _ _))

theorem sA_perm {f : Gl → ℝ} (hf : PI f) {ps qs : List (ℕ × ℕ)} (hp : ps.Perm qs) :
    sA ps f = sA qs f := by
  induction hp generalizing f with
  | nil => rfl
  | cons p _ ih =>
    exact Finset.sum_congr rfl fun j _ => ih ((hf.cons (p.1, j)).cons (p.2, j))
  | swap p q ps =>
    simp only [sA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (sA ps) (funext fun L => hf _ _ ?_)
    exact (List.perm_append_comm (l₁ := [(q.1, j), (q.2, j)]) (l₂ := [(p.1, i), (p.2, i)])).append_right L
  | trans _ _ ih1 ih2 => exact (ih1 hf).trans (ih2 hf)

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

end BeatLieb.V2
