module

public import BeatLieb.D4.Word
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# First order expansions: the small parameter and the combinatorics

`insG` lists the words in which one `G` is replaced, `del` those in which one derivative is removed.
The expansions themselves are in `BeatLieb.D4.Nd.Jet`.
-/

@[expose] public section

namespace BeatLieb.D4

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

/-- the parameters `x` with `|x| ≤ 1/2` -/
abbrev Jx := {x : ℝ // |x| ≤ 1 / 2}
/-- the trivial weight on them -/
def wx : Wt Jx := ⟨fun _ => 1, fun _ => le_rfl⟩

theorem od_X : wx.OD 0 fun i _ => ((i.1 : ℝ) : ℂ) :=
  KOp.OD_bdd (C := 1 / 2) fun i => by simpa using i.2

/-- `x` as a central element -/
def X : KOp wx := KOp.cc (fun i => ((i.1 : ℝ) : ℂ)) ⟨0, od_X⟩

theorem hasDerivAt_of_sq {f : ℝ → ℂ} {c : ℂ} {C : ℝ}
    (hf : ∀ x, |x| ≤ 1 / 2 → ‖f x - f 0 - x * c‖ ≤ C * x ^ 2) : HasDerivAt f c 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound C ?_
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 / 2 := by
    have : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by simpa using continuous_abs.tendsto (0 : ℝ)
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1] with x hx
  have := hf x hx.le
  simpa using this

/-- all words in which one `G` is replaced by `r` -/
def insG (r : List Lt) : List Lt → List (List Lt)
  | [] => []
  | none :: F => (r ++ F) :: (insG r F).map (none :: ·)
  | some j :: F => (insG r F).map (some j :: ·)

/-- all words in which one `∂ⱼ` is removed -/
def del (j : Fin 4) : List Lt → List (List Lt)
  | [] => []
  | none :: F => (del j F).map (none :: ·)
  | some i :: F => if i = j then F :: (del j F).map (some i :: ·) else (del j F).map (some i :: ·)

/-! ### Combinatorics of insertions -/

/-- gap numbers after a new gap behind the `G` number `g` -/
def aft (g : ℕ) (x : ℕ × Fin 4) : ℕ × Fin 4 := (if g < x.1 then x.1 + 1 else x.1, x.2)

theorem nn_map_some (D : List (Fin 4)) : nn (D.map some) = 0 := by
  induction D with
  | nil => rfl
  | cons j D ih => simpa [nn] using ih
theorem gl_map_some (D : List (Fin 4)) : gl (D.map some) = D.map fun j => (0, j) := by
  induction D with
  | nil => rfl
  | cons j D ih => simpa [gl] using ih

/-- the word `G ∂_D G` -/
def loop (D : List (Fin 4)) : List Lt := none :: (D.map some ++ [none])

theorem insG_spec (D : List (Fin 4)) (F : List Lt) :
    List.Forall₂ (fun F' g => nn F' = nn F + 1 ∧
      (gl F').Perm ((gl F).map (aft g) ++ D.map fun j => (g + 1, j)))
      (insG (loop D) F) (List.range (nn F)) := by
  induction F with
  | nil => simp [insG, nn]
  | cons a F ih =>
    cases a with
    | none =>
      rw [insG, nn, List.range_succ_eq_map]
      refine List.Forall₂.cons ⟨?_, ?_⟩ ?_
      · simp only [loop, List.cons_append, nn, nn_append, nn_map_some]; omega
      · have h1 : gl (loop D ++ F) = (D.map fun j => (1, j)) ++ (gl F).map fun x => (x.1 + 2, x.2) := by
          simp [loop, gl, gl_append, nn_map_some, gl_map_some, up, Function.comp_def, nn]
        have h2 : ((gl (none :: F)).map (aft 0)) = (gl F).map fun x => (x.1 + 2, x.2) := by
          simp [gl, aft, up, Function.comp_def]
        rw [h1, h2]
        exact List.perm_append_comm
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine ih.imp fun F' g hg => ⟨by simp [nn, hg.1], ?_⟩
        have h1 := hg.2.map up
        refine (h1.trans (List.Perm.of_eq ?_) : ((gl F').map up).Perm _)
        simp only [List.map_append, List.map_map, gl]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp_apply, aft, up, Nat.succ_eq_add_one, add_lt_add_iff_right]
        split_ifs <;> rfl
    | some j =>
      rw [insG, nn, List.forall₂_map_left_iff]
      refine ih.imp fun F' g hg => ⟨by simp [nn, hg.1], ?_⟩
      simp only [gl, List.map_cons, List.cons_append]
      have : aft g (0, j) = (0, j) := by simp [aft]
      rw [this]
      exact hg.2.cons _

/-- sum over the positions of a removed `∂ⱼ` -/
def dl (j : Fin 4) : Gl → (Gl → ℝ) → ℝ
  | [], _ => 0
  | x :: L, f => (if x.2 = j then f L else 0) + dl j L fun L' => f (x :: L')

theorem dl_map_up (j : Fin 4) (L : Gl) (f : Gl → ℝ) :
    dl j (L.map up) f = dl j L fun L' => f (L'.map up) := by
  induction L generalizing f with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, dl, ih, up]

theorem del_spec (j : Fin 4) (F : List Lt) (f : List Lt → ℝ) (f' : Gl → ℝ)
    (hf : ∀ F' ∈ del j F, f F' = f' (gl F')) :
    ((del j F).map f).sum = dl j (gl F) f' := by
  induction F generalizing f f' with
  | nil => rfl
  | cons a F ih =>
    cases a with
    | none =>
      rw [del, gl, dl_map_up, List.map_map]
      exact ih _ _ fun F' hF' => hf _ (by rw [del]; exact List.mem_map_of_mem hF')
    | some i =>
      rw [gl, dl]
      by_cases h : i = j
      · simp only [del, h, ite_true, List.map_cons, List.sum_cons, List.map_map] at hf ⊢
        rw [hf F List.mem_cons_self]
        congr 1
        exact ih _ _ fun F' hF' => hf _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hF'))
      · simp only [del, h, ite_false, zero_add, List.map_map] at hf ⊢
        exact ih _ _ fun F' hF' => hf _ (List.mem_map_of_mem hF')

theorem del_od (j : Fin 4) (F : List Lt) : ∀ F' ∈ del j F, od F' = od F - 1 ∧ nn F' = nn F := by
  induction F with
  | nil => simp [del]
  | cons a F ih =>
    intro F' hF'
    cases a with
    | none =>
      obtain ⟨F'', h1, rfl⟩ := List.mem_map.mp hF'
      obtain ⟨h2, h3⟩ := ih F'' h1
      exact ⟨by rw [od_none, od_none, h2]; ring, by simp [nn, h3]⟩
    | some i =>
      have h1 : F' = F ∨ ∃ F'' ∈ del j F, some i :: F'' = F' := by
        by_cases h : i = j
        · simp only [del, h, ite_true, List.mem_cons, List.mem_map] at hF' ⊢; exact hF'
        · simp only [del, h, ite_false, List.mem_map] at hF'; exact Or.inr hF'
      rcases h1 with rfl | ⟨F'', h1, rfl⟩
      · exact ⟨by rw [od_some]; ring, rfl⟩
      · obtain ⟨h2, h3⟩ := ih F'' h1
        exact ⟨by rw [od_some, od_some, h2]; ring, by simp [nn, h3]⟩

theorem forall₂_mem {A B : Type*} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') {a : A} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hb'⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

theorem insG_od (D : List (Fin 4)) (F : List Lt) :
    ∀ F' ∈ insG (loop D) F, od F' = od F - 2 + D.length := by
  intro F' hF'
  obtain ⟨g, -, h1, h2⟩ := forall₂_mem (insG_spec D F) hF'
  simp only [od, h1, h2.length_eq, List.length_append, List.length_map]
  push_cast; ring

/-! ### Traces of the derivatives -/

theorem sum_range_list (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ]; simp [ih]

theorem re_sum (S : List ℂ) : S.sum.re = (S.map Complex.re).sum := by
  induction S with
  | nil => simp
  | cons x S ih => simp [ih]

end

end BeatLieb.D4
