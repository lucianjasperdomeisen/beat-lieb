module

public import BeatLieb.V2.Pk

/-!
# Packing

An integer combination of class values is represented by one integer: the value at the powers of
`2^W`. If the coefficients are small and the integer is zero, the combination is zero. `Rp τ A r z`
says that `r` and `z` come from the same combination with `∑ |coefficients| ≤ A`.
-/

@[expose] public section

namespace BeatLieb.V2

/-- number of bits of a digit -/
def W : ℕ := 100

/-- `2^(W i)` for the class number `i` of a key -/
noncomputable def TB (t : Tr) (k : ℕ) : ℤ := Int.ofNat (Nat.shiftLeft 1 (Nat.mul 100 (look k t)))

/-- sum over a list -/
def sm1 {β : Type} (f : β → ℤ) (l : List β) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun a _ ih => Int.add (f a) ih) l

/-- same combination at `τ` and at the powers of `2^W` -/
def Rp (τ : ℕ → ℝ) (A : ℕ) (r : ℝ) (z : ℤ) : Prop :=
  ∃ l : List (ℤ × ℕ), r = (l.map fun x => (x.1 : ℝ) * τ x.2).sum ∧
    z = (l.map fun x => x.1 * 2 ^ (W * x.2)).sum ∧ (l.map fun x => x.1.natAbs).sum ≤ A

variable {τ : ℕ → ℝ}

namespace Rp

theorem zero : Rp τ 0 0 0 := ⟨[], by simp, by simp, by simp⟩

theorem mono {A A' : ℕ} {r : ℝ} {z : ℤ} (h : Rp τ A r z) (hA : A ≤ A') : Rp τ A' r z := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, h3.trans hA⟩

theorem add {A A' : ℕ} {r r' : ℝ} {z z' : ℤ} (h : Rp τ A r z) (h' : Rp τ A' r' z') :
    Rp τ (A + A') (r + r') (z + z') := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  refine ⟨l ++ l', by simp [h1, h1'], by simp [h2, h2'], ?_⟩
  rw [List.map_append, List.sum_append]
  omega

theorem smul (k : ℤ) {A : ℕ} {r : ℝ} {z : ℤ} (h : Rp τ A r z) : Rp τ (k.natAbs * A) (k * r) (k * z) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map fun x => (k * x.1, x.2), ?_, ?_, ?_⟩
  · rw [h1, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp_apply]; push_cast; ring
  · rw [h2, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp_apply]; ring
  · rw [List.map_map]
    have h4 : (l.map ((fun x : ℤ × ℕ => x.1.natAbs) ∘ fun x => (k * x.1, x.2))).sum
        = k.natAbs * (l.map fun x => x.1.natAbs).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun x _ => Int.natAbs_mul _ _)
    rw [h4]
    exact Nat.mul_le_mul_left _ h3

theorem neg {A : ℕ} {r : ℝ} {z : ℤ} (h : Rp τ A r z) : Rp τ A (-r) (-z) := by
  simpa using h.smul (-1)

theorem sub {A A' : ℕ} {r r' : ℝ} {z z' : ℤ} (h : Rp τ A r z) (h' : Rp τ A' r' z') :
    Rp τ (A + A') (r - r') (z - z') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem single (i : ℕ) : Rp τ 1 (τ i) (2 ^ (W * i)) := ⟨[(1, i)], by simp, by simp, by simp⟩

theorem lsum {β : Type} {l : List β} {f : β → ℝ} {g : β → ℤ} {A : β → ℕ}
    (h : ∀ x ∈ l, Rp τ (A x) (f x) (g x)) : Rp τ (l.map A).sum (l.map f).sum (sm1 g l) := by
  induction l with
  | nil => exact zero
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))

theorem step (l : List (ℤ × ℕ)) (f : ℕ → ℝ) : (l.map fun x => (x.1 : ℝ) * f x.2).sum
    = (((l.filter fun x => decide (x.2 = 0)).map fun x => x.1).sum : ℤ) * f 0
      + (((l.filter fun x => decide (x.2 ≠ 0)).map fun x => (x.1, x.2 - 1)).map
        fun x => (x.1 : ℝ) * f (x.2 + 1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    obtain ⟨a, i⟩ := a
    cases i with
    | zero => simp; ring
    | succ i => simp; ring

theorem stepZ (l : List (ℤ × ℕ)) (f : ℕ → ℤ) : (l.map fun x => x.1 * f x.2).sum
    = ((l.filter fun x => decide (x.2 = 0)).map fun x => x.1).sum * f 0
      + (((l.filter fun x => decide (x.2 ≠ 0)).map fun x => (x.1, x.2 - 1)).map
        fun x => x.1 * f (x.2 + 1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    obtain ⟨a, i⟩ := a
    cases i with
    | zero => simp; ring
    | succ i => simp; ring

theorem stepA (l : List (ℤ × ℕ)) :
    Int.natAbs ((l.filter fun x : ℤ × ℕ => decide (x.2 = 0)).map fun x : ℤ × ℕ => x.1).sum
      + (((l.filter fun x : ℤ × ℕ => decide (x.2 ≠ 0)).map fun x : ℤ × ℕ => (x.1, x.2 - 1)).map
        fun x : ℤ × ℕ => x.1.natAbs).sum ≤ (l.map fun x : ℤ × ℕ => x.1.natAbs).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨a, i⟩ := a
    cases i with
    | zero =>
      simp at ih ⊢
      omega
    | succ i =>
      simp at ih ⊢
      omega

/-- a combination with small coefficients vanishes if its packed value vanishes -/
theorem eq_zero {A : ℕ} {r : ℝ} (h : Rp τ A r 0) (hA : A < 2 ^ W) : r = 0 := by
  obtain ⟨l, h1, h2, h3⟩ := h
  rw [h1]
  clear h1 r
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ l, x.2 < N := by
    clear h2 h3
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨max N (a.2 + 1), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hN x hx; omega
  induction N generalizing l τ with
  | zero =>
    cases l with
    | nil => simp
    | cons a l => exact absurd (hN a (by simp)) (by omega)
  | succ N ih =>
    set c := ((l.filter fun x => decide (x.2 = 0)).map fun x => x.1).sum with hc
    set l' := (l.filter fun x => decide (x.2 ≠ 0)).map fun x => (x.1, x.2 - 1) with hl'
    have e2 := stepZ l fun i => 2 ^ (W * i)
    have e3 := stepA l
    rw [← h2, ← hc, ← hl'] at e2
    rw [← hc, ← hl'] at e3
    have e4 : (l'.map fun x => x.1 * (2 : ℤ) ^ (W * (x.2 + 1))).sum
        = 2 ^ W * (l'.map fun x => x.1 * (2 : ℤ) ^ (W * x.2)).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      rw [mul_add, mul_one, pow_add]; ring
    rw [e4, mul_zero, pow_zero, mul_one] at e2
    set z' := (l'.map fun x => x.1 * (2 : ℤ) ^ (W * x.2)).sum with hz'
    have hdvd : (2 ^ W : ℤ) ∣ c := ⟨-z', by linarith⟩
    have hc0 : c = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
      rw [Int.abs_eq_natAbs]
      have h5 : c.natAbs < 2 ^ W := by omega
      exact_mod_cast h5
    have hz0 : z' = 0 := by
      rw [hc0, zero_add] at e2
      exact (mul_eq_zero.mp e2.symm).resolve_left (by positivity)
    have h6 := ih (τ := fun i => τ (i + 1)) (l := l') hz0.symm (by omega) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      have := hN y hy1
      have : y.2 ≠ 0 := by simpa using hy2
      simp only
      omega
    rw [step l τ, ← hc, ← hl', hc0, h6]
    simp

end Rp

/-! ### The value of a word -/

open Classical in
/-- the value of a class -/
noncomputable def tv (T : ℕ → List (ℕ × ℕ) → ℝ) (t : Tr) (i : ℕ) : ℝ :=
  if h : ∃ w : ℕ × List (ℕ × ℕ), Vk w.1 w.2 ∧ look (key w.1 (cod w.2)) t = i then
    T h.choose.1 h.choose.2 else 0

theorem Rp.word {rp t : Tr} (h : cht rp t = true) {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) {m : ℕ}
    {ps : List (ℕ × ℕ)} (h1 : Vk m ps) : Rp (tv T t) 1 (T m ps) (TB t (key m (cod ps))) := by
  have h2 : ∃ w : ℕ × List (ℕ × ℕ), Vk w.1 w.2 ∧
      look (key w.1 (cod w.2)) t = look (key m (cod ps)) t := ⟨(m, ps), h1, rfl⟩
  have h3 : T m ps = tv T t (look (key m (cod ps)) t) := by
    rw [tv, dite_eq_left h2]
    exact hT.look h h1 h2.choose_spec.1 h2.choose_spec.2.symm
  have h4 : TB t (key m (cod ps)) = 2 ^ (W * look (key m (cod ps)) t) := by
    change ((Nat.shiftLeft 1 (100 * _) : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq', Nat.one_shiftLeft]
    push_cast
    rfl
  rw [h3, h4]
  exact Rp.single _

end BeatLieb.V2
