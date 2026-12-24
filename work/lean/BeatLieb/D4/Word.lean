module

public import BeatLieb.D4.Res
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Perm.Basic

/-!
# Words in `G` and `∂ⱼ`

A flat word is a list of letters: `none` is `G`, `some j` is `∂ⱼ`. `nn F` is the number of `G`'s, and
`gl F` lists the derivatives as pairs `(gap, j)`, where the gap is the number of `G`'s before the
letter. `fo m L` rebuilds a word from these data.

This file contains the combinatorics. The traces of the words are in `BeatLieb.D4.Nd.Word`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real
open scoped ComplexConjugate
open Complex (I)

noncomputable section

/-- a letter: `none = G`, `some j = ∂ⱼ` -/
abbrev Lt := Option (Fin 4)
/-- positions of derivatives: `(gap, j)` -/
abbrev Gl := List (ℕ × Fin 4)

/-! ### Combinatorics -/

/-- number of `G`'s -/
def nn : List Lt → ℕ
  | [] => 0
  | none :: F => nn F + 1
  | some _ :: F => nn F

/-- move one gap to the right -/
def up (x : ℕ × Fin 4) : ℕ × Fin 4 := (x.1 + 1, x.2)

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
@[simp] theorem g0_cons_zero (j : Fin 4) (L : Gl) : g0 ((0, j) :: L) = some j :: g0 L := by simp [g0]
@[simp] theorem dn_cons_zero (j : Fin 4) (L : Gl) : dn ((0, j) :: L) = dn L := by simp [dn]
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

theorem fo_cons_zero (m : ℕ) (j : Fin 4) (L : Gl) : fo m ((0, j) :: L) = some j :: fo m L := by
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
theorem fo_append_last (m : ℕ) (j : Fin 4) (L : Gl) : fo m (L ++ [(m, j)]) = fo m L ++ [some j] := by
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
    simpa using List.filter_append_perm (fun x : ℕ × Fin 4 => x.1 = 0) L

/-- the order of a word -/
def od (F : List Lt) : ℤ := (gl F).length - 2 * nn F

theorem od_append (F F' : List Lt) : od (F ++ F') = od F + od F' := by
  simp only [od, nn_append, gl_append, List.length_append, List.length_map]; push_cast; ring
theorem od_none (F : List Lt) : od (none :: F) = -2 + od F := by
  simp only [od, nn, gl, List.length_map]; push_cast; ring
theorem od_some (j : Fin 4) (F : List Lt) : od (some j :: F) = 1 + od F := by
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

/-! ### One parameter point -/

/-- the trivial weight -/
def w1 : Wt Unit := ⟨fun _ => 1, fun _ => le_rfl⟩

theorem pt {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) : Par w1 (fun _ => α) (fun _ => e) :=
  ⟨fun _ => hα, ⟨α, hα, fun _ => le_rfl⟩, ⟨e, he, fun _ => by simp [w1]⟩,
    ⟨e, he.le, fun _ => by simp [w1]⟩⟩

/-! ### Sums over the indices of pairs -/

/-- sum over `j₁, …, j_e`, where the `k`-th pair `(a,b)` stands for `(a, j_k), (b, j_k)` -/
def sA : List (ℕ × ℕ) → (Gl → ℝ) → ℝ
  | [], f => f []
  | (a, b) :: ps, f => ∑ j : Fin 4, sA ps fun L => f ((a, j) :: (b, j) :: L)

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

theorem PI.cons {f : Gl → ℝ} (hf : PI f) (x : ℕ × Fin 4) : PI fun L => f (x :: L) :=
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

end

end BeatLieb.D4
