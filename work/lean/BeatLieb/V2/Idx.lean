module

public import BeatLieb.V2.Sq

/-!
# Sums over tensor indices and tensor types

* `sI n f`: sum of `f I` over all lists `I` of `n` indices; `sP ps f`: `sA` with values in a module.
* `ker k`: the kernel of the tensor type `k` as a combination of pairings of `2n` slots.
* `pro_sq`: the kernel is a positive multiple of a projection.
* `contr`: contraction of a function of `2n` letters with a pairing.
-/

@[expose] public section

namespace BeatLieb.V2

noncomputable section

section
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- sum over all lists of `n` indices -/
def sI : ℕ → (List (Fin 3) → M) → M
  | 0, f => f []
  | n + 1, f => ∑ i : Fin 3, sI n fun I => f (i :: I)

/-- sum over the indices of the pairs, values in `M` -/
def sP : List (ℕ × ℕ) → (Gl → M) → M
  | [], f => f []
  | (a, b) :: ps, f => ∑ j : Fin 3, sP ps fun L => f ((a, j) :: (b, j) :: L)

theorem sP_eq (ps : List (ℕ × ℕ)) (f : Gl → ℝ) : sP ps f = sA ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => obtain ⟨a, b⟩ := p; simp only [sP, sA, ih]

theorem map_sI (g : M →+ N) (n : ℕ) (f : List (Fin 3) → M) : g (sI n f) = sI n fun I => g (f I) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sI, map_sum, ih]

theorem map_sP (g : M →+ N) (ps : List (ℕ × ℕ)) (f : Gl → M) :
    g (sP ps f) = sP ps fun I => g (f I) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => obtain ⟨a, b⟩ := p; simp only [sP, map_sum, ih]

theorem sI_congr {n : ℕ} {f g : List (Fin 3) → M} (h : ∀ I, I.length = n → f I = g I) :
    sI n f = sI n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih => exact Finset.sum_congr rfl fun i _ => ih fun I hI => h _ (by simp [hI])

theorem sI_add (n : ℕ) (f g : List (Fin 3) → M) : sI n (fun I => f I + g I) = sI n f + sI n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sI, ih, Finset.sum_add_distrib]

theorem sI_zero (n : ℕ) : sI n (fun _ => (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sI, ih, Finset.sum_const_zero]

theorem sI_sum {ι : Type*} (S : Finset ι) (n : ℕ) (f : ι → List (Fin 3) → M) :
    sI n (fun I => ∑ a ∈ S, f a I) = ∑ a ∈ S, sI n (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using sI_zero n
  | insert a S ha ih => simp only [Finset.sum_insert ha, sI_add, ih]

theorem sI_comm (n m : ℕ) (f : List (Fin 3) → List (Fin 3) → M) :
    sI n (fun I => sI m fun K => f I K) = sI m fun K => sI n fun I => f I K := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sI, ih, sI_sum]

theorem sI_append (n m : ℕ) (f : List (Fin 3) → M) :
    sI (n + m) f = sI n fun I => sI m fun K => f (I ++ K) := by
  induction n generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; simp only [sI, ih, List.cons_append]

theorem sI_mul (n : ℕ) (c : ℝ) (f : List (Fin 3) → ℝ) : sI n (fun I => c * f I) = c * sI n f :=
  (map_sI (AddMonoidHom.mulLeft c) n f).symm

theorem sI_nonneg {n : ℕ} {f : List (Fin 3) → ℝ} (h : ∀ I, I.length = n → 0 ≤ f I) : 0 ≤ sI n f := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih => exact Finset.sum_nonneg fun i _ => ih fun I hI => h _ (by simp [hI])

end

/-! ### Tensor types -/

/-- the tensor types -/
inductive Kd | k0 | k1 | S2 | A2 | S3 | A3 | M3

/-- number of free indices -/
def Kd.n : Kd → ℕ
  | .k0 => 0 | .k1 => 1 | .S2 => 2 | .A2 => 2 | .S3 => 3 | .A3 => 3 | .M3 => 3

/-- the kernel: coefficients and pairings of the slots `0, …, 2n-1` -/
def Kd.ker : Kd → List (ℤ × List (ℕ × ℕ))
  | .k0 => [(1, [])]
  | .k1 => [(1, [(0, 1)])]
  | .S2 => [(3, [(0, 2), (1, 3)]), (3, [(0, 3), (1, 2)]), (-2, [(0, 1), (2, 3)])]
  | .A2 => [(1, [(0, 2), (1, 3)]), (-1, [(0, 3), (1, 2)])]
  | .S3 => [(5, [(0, 3), (1, 4), (2, 5)]), (5, [(0, 3), (1, 5), (2, 4)]),
      (5, [(0, 4), (1, 3), (2, 5)]), (5, [(0, 4), (1, 5), (2, 3)]), (5, [(0, 5), (1, 3), (2, 4)]),
      (5, [(0, 5), (1, 4), (2, 3)]),
      (-2, [(0, 1), (2, 5), (3, 4)]), (-2, [(0, 1), (2, 4), (3, 5)]), (-2, [(0, 1), (2, 3), (4, 5)]),
      (-2, [(0, 2), (1, 5), (3, 4)]), (-2, [(0, 2), (1, 4), (3, 5)]), (-2, [(0, 2), (1, 3), (4, 5)]),
      (-2, [(0, 5), (1, 2), (3, 4)]), (-2, [(0, 4), (1, 2), (3, 5)]), (-2, [(0, 3), (1, 2), (4, 5)])]
  | .A3 => [(1, [(0, 3), (1, 4), (2, 5)]), (-1, [(0, 3), (1, 5), (2, 4)]),
      (-1, [(0, 4), (1, 3), (2, 5)]), (1, [(0, 4), (1, 5), (2, 3)]), (1, [(0, 5), (1, 3), (2, 4)]),
      (-1, [(0, 5), (1, 4), (2, 3)])]
  | .M3 => [(4, [(0, 3), (1, 4), (2, 5)]), (-4, [(0, 3), (1, 5), (2, 4)]),
      (2, [(0, 4), (1, 3), (2, 5)]), (-2, [(0, 4), (1, 5), (2, 3)]), (-2, [(0, 5), (1, 3), (2, 4)]),
      (2, [(0, 5), (1, 4), (2, 3)]),
      (-3, [(0, 1), (2, 5), (3, 4)]), (3, [(0, 2), (1, 5), (3, 4)]),
      (3, [(0, 1), (2, 4), (3, 5)]), (-3, [(0, 2), (1, 4), (3, 5)])]

/-- the entry of a pairing for an assignment `c` of indices to the slots -/
def dl2 (c : List (Fin 3)) : List (ℕ × ℕ) → ℤ
  | [] => 1
  | (a, b) :: q => if c[a]? = c[b]? then dl2 c q else 0

/-- the kernel as a matrix -/
def Kd.pro (k : Kd) (I K : List (Fin 3)) : ℤ :=
  (k.ker.map fun x => x.1 * dl2 (I ++ K) x.2).sum

/-- all lists of `n` indices -/
def idx : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => [0, 1, 2].flatMap fun i => (idx n).map (i :: ·)

/-- the square of the integer kernel is this multiple of it -/
def Kd.c : Kd → ℤ
  | .k0 => 1 | .k1 => 1 | .S2 => 6 | .A2 => 2 | .S3 => 30 | .A3 => 6 | .M3 => 12

/-- the rows of the kernel -/
def Kd.row (k : Kd) (I : List (Fin 3)) : List ℤ := (idx k.n).map fun K => k.pro K I

/-- scalar product -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: l' => a * b + dot l l'
  | _, _ => 0

theorem pro_chk (k : Kd) : (idx k.n).all (fun I => (idx k.n).all fun K =>
    dot (k.row I) (k.row K) == k.c * k.pro I K) = true := by
  cases k <;> decide +kernel

/-- swap of the last two indices -/
def sw2 : List (Fin 3) → List (Fin 3)
  | [a, b] => [b, a]
  | [a, b, c] => [a, c, b]
  | l => l

theorem asym_chk (k : Kd) (hk : k = .A2 ∨ k = .A3 ∨ k = .M3) : (idx k.n).all (fun I =>
    (idx k.n).all fun K => k.pro I (sw2 K) == -k.pro I K) = true := by
  rcases hk with rfl | rfl | rfl <;> decide +kernel

/-! ### Consequences for sums -/

theorem mem_idx {n : ℕ} {I : List (Fin 3)} (h : I.length = n) : I ∈ idx n := by
  induction n generalizing I with
  | zero => rw [List.length_eq_zero_iff.mp h]; simp [idx]
  | succ n ih =>
    cases I with
    | nil => simp at h
    | cons i I =>
      rw [idx, List.mem_flatMap]
      exact ⟨i, by fin_cases i <;> simp, List.mem_map_of_mem (ih (by simpa using h))⟩

theorem sI_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List (Fin 3) → M) :
    sI n f = ((idx n).map f).sum := by
  induction n generalizing f with
  | zero => simp [sI, idx]
  | succ n ih =>
    simp only [sI, idx, ih, Fin.sum_univ_three, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.sum_append, List.map_map, Function.comp_def, add_assoc]

theorem dot_map (l : List (List (Fin 3))) (f g : List (Fin 3) → ℤ) :
    dot (l.map f) (l.map g) = (l.map fun K => f K * g K).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, dot, ih, List.sum_cons]

/-- the kernel is `1/c` times its square -/
theorem pro_sq (k : Kd) {I K : List (Fin 3)} (hI : I.length = k.n) (hK : K.length = k.n) :
    sI k.n (fun J => (k.pro J I : ℝ) * k.pro J K) = k.c * k.pro I K := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (pro_chk k) I (mem_idx hI)) K (mem_idx hK)
  rw [beq_iff_eq, Kd.row, Kd.row, dot_map] at h1
  have h2 := congrArg (Int.cast (R := ℝ)) h1
  rw [sI_eq, ← Int.cast_mul, ← h2]
  push_cast
  simp only [List.map_map, Function.comp_def]
  push_cast
  rfl

theorem Kd.c_pos (k : Kd) : 0 < k.c := by cases k <;> decide

theorem pro_asym {k : Kd} (hk : k = .A2 ∨ k = .A3 ∨ k = .M3) {I K : List (Fin 3)}
    (hI : I.length = k.n) (hK : K.length = k.n) : k.pro I (sw2 K) = -k.pro I K := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (asym_chk k hk) I (mem_idx hI)) K (mem_idx hK)
  rwa [beq_iff_eq] at h1

theorem ctr1 {f : Gl → ℝ} (s0 s1 : ℕ) :
    ∀ q ∈ (Kd.k1.ker.map Prod.snd),
    sI 1 (fun I => sI 1 (fun K => (dl2 (I ++ K) q : ℝ) * f ([s0, s1].zip (I ++ K))))
      = sA (q.map fun p => ([s0, s1].getD p.1 0, [s0, s1].getD p.2 0)) f := by
  intro q hq
  simp only [Kd.ker, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  simp only [sI, sA, List.cons_append, List.nil_append, dl2, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right, List.getD_cons_zero, List.getD_cons_succ, Int.cast_ite, Int.cast_one,
    Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem ctr2 {f : Gl → ℝ} (hf : PI f) (s0 s1 s2 s3 : ℕ) :
    ∀ q ∈ (Kd.S2.ker.map Prod.snd),
    sI 2 (fun I => sI 2 (fun K => (dl2 (I ++ K) q : ℝ) * f ([s0, s1, s2, s3].zip (I ++ K))))
      = sA (q.map fun p => ([s0, s1, s2, s3].getD p.1 0, [s0, s1, s2, s3].getD p.2 0)) f := by
  intro q hq
  simp only [Kd.ker, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals
    simp only [sI, sA, List.cons_append, List.nil_append, dl2, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_right, List.getD_cons_zero, List.getD_cons_succ,
      Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
    try
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hf _ _ ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_cons, List.count_nil]
      ring

set_option maxHeartbeats 1000000 in
theorem ctr3 {f : Gl → ℝ} (hf : PI f) (s0 s1 s2 s3 s4 s5 : ℕ) :
    ∀ q ∈ (Kd.S3.ker.map Prod.snd),
    sI 3 (fun I => sI 3 (fun K => (dl2 (I ++ K) q : ℝ) * f ([s0, s1, s2, s3, s4, s5].zip (I ++ K))))
      = sA (q.map fun p => ([s0, s1, s2, s3, s4, s5].getD p.1 0,
          [s0, s1, s2, s3, s4, s5].getD p.2 0)) f := by
  intro q hq
  simp only [Kd.ker, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [sI, sA, List.cons_append, List.nil_append, dl2, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_right, List.getD_cons_zero, List.getD_cons_succ,
      Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
    try
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
        fun _ _ => hf _ _ ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_cons, List.count_nil]
      ring

/-- contraction with one pairing -/
theorem ctr (k : Kd) {f : Gl → ℝ} (hf : PI f) {sl : List ℕ} (hs : sl.length = 2 * k.n) :
    ∀ x ∈ k.ker, sI k.n (fun I => sI k.n (fun K => (dl2 (I ++ K) x.2 : ℝ) * f (sl.zip (I ++ K))))
      = sA (x.2.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f := by
  intro x hx
  have h3 : ∀ q ∈ (Kd.S3.ker.map Prod.snd), sl.length = 6 →
      sI 3 (fun I => sI 3 (fun K => (dl2 (I ++ K) q : ℝ) * f (sl.zip (I ++ K))))
        = sA (q.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f := fun q hq hl => by
    match sl, hl with
    | [s0, s1, s2, s3, s4, s5], _ => exact ctr3 hf s0 s1 s2 s3 s4 s5 q hq
  have h2 : ∀ q ∈ (Kd.S2.ker.map Prod.snd), sl.length = 4 →
      sI 2 (fun I => sI 2 (fun K => (dl2 (I ++ K) q : ℝ) * f (sl.zip (I ++ K))))
        = sA (q.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f := fun q hq hl => by
    match sl, hl with
    | [s0, s1, s2, s3], _ => exact ctr2 hf s0 s1 s2 s3 q hq
  have h1 : ∀ q ∈ (Kd.k1.ker.map Prod.snd), sl.length = 2 →
      sI 1 (fun I => sI 1 (fun K => (dl2 (I ++ K) q : ℝ) * f (sl.zip (I ++ K))))
        = sA (q.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f := fun q hq hl => by
    match sl, hl with
    | [s0, s1], _ => exact ctr1 s0 s1 q hq
  have hq := List.mem_map_of_mem (f := Prod.snd) hx
  cases k with
  | k0 =>
    obtain rfl : x = (1, []) := by simpa [Kd.ker] using hx
    simp [Kd.n, sI, sA, dl2]
  | k1 => exact h1 _ hq hs
  | S2 => exact h2 _ hq hs
  | A2 => exact h2 _ ((by decide : Kd.A2.ker.map Prod.snd ⊆ Kd.S2.ker.map Prod.snd) hq) hs
  | S3 => exact h3 _ hq hs
  | A3 => exact h3 _ ((by decide : Kd.A3.ker.map Prod.snd ⊆ Kd.S3.ker.map Prod.snd) hq) hs
  | M3 => exact h3 _ ((by decide : Kd.M3.ker.map Prod.snd ⊆ Kd.S3.ker.map Prod.snd) hq) hs

/-- **contraction** with the whole kernel -/
theorem contr (k : Kd) {f : Gl → ℝ} (hf : PI f) {sl : List ℕ} (hs : sl.length = 2 * k.n) :
    sI k.n (fun I => sI k.n (fun K => (k.pro I K : ℝ) * f (sl.zip (I ++ K))))
      = (k.ker.map fun x => (x.1 : ℝ) * sA (x.2.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f).sum := by
  have h1 : ∀ l : List (ℤ × List (ℕ × ℕ)), (∀ x ∈ l, sI k.n (fun I => sI k.n (fun K =>
      (dl2 (I ++ K) x.2 : ℝ) * f (sl.zip (I ++ K))))
        = sA (x.2.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f) →
      sI k.n (fun I => sI k.n (fun K =>
        (((l.map fun x => x.1 * dl2 (I ++ K) x.2).sum : ℤ) : ℝ) * f (sl.zip (I ++ K))))
      = (l.map fun x => (x.1 : ℝ) * sA (x.2.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f).sum := by
    intro l hl
    induction l with
    | nil => simp [sI_zero]
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, ← ih fun y hy => hl y (List.mem_cons_of_mem _ hy),
        ← hl x List.mem_cons_self]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul, sI_add,
        mul_assoc, sI_mul]
  exact h1 k.ker (ctr k hf hs)

end

end BeatLieb.V2
