module

public import BeatLieb.V2.Crt
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Data.Nat.Bitwise

/-!
# Keys of words

A word `(m; ps)` with `m ≤ 8` gets a key: base 16 digits count the unordered pairs. A search tree maps
keys to class numbers. Two words with the same class number have the same value under every functional
with the properties `TF`.
-/

@[expose] public section

namespace BeatLieb.V2

/-! ### Definitions for the kernel -/

/-- position of the unordered pair `{a, b}`: `8 max + min` -/
def ix (a b : ℕ) : ℕ := Nat.add (Nat.mul 8 (Nat.add a (Nat.sub b a))) (Nat.sub b (Nat.sub b a))

/-- code of a list of pairs -/
def cod (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.add (Nat.pow 16 (ix p.1 p.2)) ih) l

/-- key of a word from its code -/
def key (m c : ℕ) : ℕ := Nat.add (Nat.mul 16 c) m

/-- search tree: key, class number, symmetry, word -/
inductive Tr
  | lf
  | nd (l : Tr) (k i h : ℕ) (w : List (ℕ × ℕ)) (r : Tr)

/-- number of classes is smaller than this -/
def N0 : ℕ := 4096

/-- class number of a key, unknown keys get numbers `≥ N0` -/
noncomputable def look (x : ℕ) (t : Tr) : ℕ :=
  Tr.rec (motive := fun _ => ℕ) (Nat.add 4096 x)
    (fun _ k i _ _ _ lo ro => cond (Nat.blt x k) lo (cond (Nat.beq x k) i ro)) t

/-- the pair at a position -/
def dcp (i : ℕ) : ℕ × ℕ := (Nat.mod i 8, Nat.div i 8)

/-- rotation by `h/2`, after a reflection if `h` is odd -/
def trw (m h : ℕ) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (cond (Nat.beq (Nat.mod h 2) 0) ps (ps.map fun p => ((m - p.1) % m, (m - p.2) % m))).map
    fun p => ((p.1 + h / 2) % m, (p.2 + h / 2) % m)

/-- valid words with at most 8 gaps, as a test -/
def vkb (m : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble (Nat.succ ps.length) m && Nat.ble m 8 && ps.all fun p => Nat.blt p.1 m && Nat.blt p.2 m

/-- test of one entry of the table; `rp` maps class numbers to keys of representatives -/
noncomputable def chn (rp : Tr) (k i h : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  vkb (Nat.mod k 16) ps && (Nat.beq (key (Nat.mod k 16) (cod ps)) k &&
    (vkb (Nat.mod k 16) (trw (Nat.mod k 16) h ps) && (Nat.blt i 4096 &&
      Nat.beq (key (Nat.mod k 16) (cod (trw (Nat.mod k 16) h ps))) (look i rp))))

/-- test of all entries -/
noncomputable def cht (rp t : Tr) : Bool :=
  Tr.rec (motive := fun _ => Bool) true (fun _ k i h w _ lo ro => chn rp k i h w && (lo && ro)) t

/-! ### Codes determine words up to symmetry -/

theorem ix_eq (a b : ℕ) : ix a b = 8 * max a b + min a b := by
  simp only [ix, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  omega

theorem dcp_eq (i : ℕ) : dcp i = (i % 8, i / 8) := rfl

theorem cod_nil : cod [] = 0 := rfl
theorem cod_cons (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : cod (p :: l) = 16 ^ ix p.1 p.2 + cod l := rfl

theorem cod_append (l l' : List (ℕ × ℕ)) : cod (l ++ l') = cod l + cod l' := by
  induction l with
  | nil => simp [cod_nil]
  | cons p l ih => rw [List.cons_append, cod_cons, cod_cons, ih, add_assoc]

/-- `∑ 16^i` -/
def s16 (l : List ℕ) : ℕ := (l.map fun i => 16 ^ i).sum

theorem cod_s16 (l : List (ℕ × ℕ)) : cod l = s16 (l.map fun p => ix p.1 p.2) := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [cod_cons, ih, s16, s16]; simp

theorem s16_step (l : List ℕ) :
    s16 l = l.count 0 + 16 * s16 ((l.filter fun i => decide (i ≠ 0)).map Nat.pred) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : s16 (a :: l) = 16 ^ a + s16 l := by simp [s16]
    rw [h1, ih]
    cases a with
    | zero => simp; ring
    | succ a =>
      have h2 : ∀ L : List ℕ, s16 (a :: L) = 16 ^ a + s16 L := fun L => by simp [s16]
      simp [h2]
      ring

theorem count_code (i : ℕ) (l : List ℕ) (hl : l.length ≤ 15) : l.count i = s16 l / 16 ^ i % 16 := by
  induction i generalizing l with
  | zero =>
    have h1 := s16_step l
    have h2 := l.count_le_length (a := 0)
    omega
  | succ i ih =>
    set l' := (l.filter fun i => decide (i ≠ 0)).map Nat.pred with hl'
    have h1 : l.count (i + 1) = l'.count i := by
      rw [hl']
      clear ih hl hl'
      induction l with
      | nil => rfl
      | cons a l ih2 =>
        cases a with
        | zero => simpa using ih2
        | succ a => simp [List.count_cons, ih2]
    have h2 : l'.length ≤ 15 := by
      rw [hl', List.length_map]
      exact (List.length_filter_le _ _).trans hl
    have h3 := s16_step l
    have h4 := l.count_le_length (a := 0)
    rw [h1, ih l' h2, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 2
    rw [← hl'] at h3
    omega

theorem perm_of_code {l l' : List ℕ} (hl : l.length ≤ 15) (hl' : l'.length ≤ 15)
    (h : s16 l = s16 l') : l.Perm l' :=
  List.perm_iff_count.mpr fun i => by rw [count_code i l hl, count_code i l' hl', h]

/-- the ordered pair -/
def nrm (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

theorem TF.nrm {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) (m : ℕ) (ps qs : List (ℕ × ℕ)) :
    T m (ps ++ qs) = T m (ps.map V2.nrm ++ qs) := by
  induction ps generalizing qs with
  | nil => rfl
  | cons p ps ih =>
    have h1 : T m (p :: ps ++ qs) = T m (V2.nrm p :: ps ++ qs) := by
      obtain ⟨a, b⟩ := p
      rcases le_total a b with h | h
      · simp [V2.nrm, h]
      · simp only [V2.nrm, min_eq_right h, max_eq_left h, List.cons_append]
        exact hT.swap m a b _
    have h2 : ∀ L : List (ℕ × ℕ), T m (V2.nrm p :: L ++ qs) = T m (L ++ V2.nrm p :: qs) := fun L =>
      hT.perm m _ _ List.perm_middle.symm
    rw [h1, h2, ih, List.map_cons, ← h2]

/-- valid words with at most 8 gaps -/
def Vk (m : ℕ) (ps : List (ℕ × ℕ)) : Prop := Vw m ps ∧ m ≤ 8

theorem vkb_iff {m : ℕ} {ps : List (ℕ × ℕ)} (h : vkb m ps = true) : Vk m ps := by
  simp only [vkb, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.succ_eq_add_one] at h
  exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩

theorem key_inj {m m' c c' : ℕ} (hm : m ≤ 8) (hm' : m' ≤ 8) (h : key m c = key m' c') :
    m = m' ∧ c = c' := by
  simp only [key, Nat.add_eq, Nat.mul_eq] at h
  omega

/-- words with the same key have the same value -/
theorem TF.key {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) {m m' : ℕ} {ps qs : List (ℕ × ℕ)}
    (h1 : Vk m ps) (h2 : Vk m' qs) (h : V2.key m (cod ps) = V2.key m' (cod qs)) :
    T m ps = T m' qs := by
  obtain ⟨rfl, hc⟩ := key_inj h1.2 h2.2 h
  have l1 : ps.length ≤ 15 := by have := h1.1.1; have := h1.2; omega
  have l2 : qs.length ≤ 15 := by have := h2.1.1; have := h2.2; omega
  rw [cod_s16, cod_s16] at hc
  have h3 := perm_of_code (by simpa using l1) (by simpa using l2) hc
  have h4 : ∀ {rs : List (ℕ × ℕ)}, Vk m rs → rs.map V2.nrm = (rs.map fun p => ix p.1 p.2).map dcp :=
    fun {rs} hr => by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      have h5 := hr.1.2 p hp
      have h6 := hr.2
      simp only [V2.nrm, Function.comp_apply, dcp_eq, ix_eq]
      ext <;> simp only <;> omega
  have h5 := hT.nrm m ps []
  have h6 := hT.nrm m qs []
  simp only [List.append_nil] at h5 h6
  rw [h5, h6, h4 h1, h4 h2]
  exact hT.perm m _ _ (h3.map dcp)

theorem TF.trw {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) {m : ℕ} {ps : List (ℕ × ℕ)} (h : Vk m ps)
    (r : ℕ) : T m ps = T m (V2.trw m r ps) := by
  have hm : 0 < m := by have := h.1.1; omega
  rw [V2.trw]
  cases hr : Nat.beq (Nat.mod r 2) 0 with
  | true => rw [Bool.cond_true]; exact hT.rot m ps h.1 _
  | false =>
    rw [Bool.cond_false, hT.refl m ps h.1]
    refine hT.rot m _ ⟨by rw [List.length_map]; exact h.1.1, fun p hp => ?_⟩ _
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

/-! ### The table -/

theorem look_lf (x : ℕ) : look x .lf = N0 + x := rfl
theorem look_nd (x : ℕ) (l : Tr) (k i h : ℕ) (w : List (ℕ × ℕ)) (r : Tr) : look x (.nd l k i h w r)
    = cond (Nat.blt x k) (look x l) (cond (Nat.beq x k) i (look x r)) := rfl

theorem cht_nd (rp l : Tr) (k i h : ℕ) (w : List (ℕ × ℕ)) (r : Tr) :
    cht rp (.nd l k i h w r) = (chn rp k i h w && (cht rp l && cht rp r)) := rfl

/-- the value of a key found in the table -/
theorem look_spec {rp t : Tr} (h : cht rp t = true) (x : ℕ) : look x t = N0 + x ∨
    ∃ r w, chn rp x (look x t) r w = true := by
  induction t with
  | lf => exact Or.inl rfl
  | nd l k i r w r' ihl ihr =>
    rw [cht_nd, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [look_nd]
    cases h1 : Nat.blt x k with
    | true => exact ihl h.2.1
    | false =>
      cases h2 : Nat.beq x k with
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true h2
        exact Or.inr ⟨r, w, h.1⟩
      | false => exact ihr h.2.2

/-- **words with the same class number have the same value** -/
theorem TF.look {rp t : Tr} (h : cht rp t = true) {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) {m m' : ℕ}
    {ps qs : List (ℕ × ℕ)} (h1 : Vk m ps) (h2 : Vk m' qs)
    (he : V2.look (V2.key m (cod ps)) t = V2.look (V2.key m' (cod qs)) t) : T m ps = T m' qs := by
  -- a known word has the value of a word with the key of the representative
  have hk : ∀ {m ps}, Vk m ps → ∀ i r w, chn rp (V2.key m (cod ps)) i r w = true → i < N0 ∧
      ∃ qs, Vk m qs ∧ V2.key m (cod qs) = V2.look i rp ∧ T m ps = T m qs := by
    intro m ps hv i r w hc
    have hm : Nat.mod (V2.key m (cod ps)) 16 = m := by
      have := hv.2
      change (16 * cod ps + m) % 16 = m
      omega
    simp only [chn, hm, Bool.and_eq_true] at hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := hc
    have b1 := vkb_iff a1
    refine ⟨by simpa [N0] using a4, _, vkb_iff a3, Nat.eq_of_beq_eq_true a5, ?_⟩
    rw [hT.key hv b1 (Nat.eq_of_beq_eq_true a2).symm]
    exact hT.trw b1 r
  rcases look_spec h (V2.key m (cod ps)) with e1 | ⟨r1, w1, e1⟩ <;>
    rcases look_spec h (V2.key m' (cod qs)) with e2 | ⟨r2, w2, e2⟩
  · rw [e1, e2] at he
    exact hT.key h1 h2 (by omega)
  · have := (hk h2 _ _ _ e2).1
    omega
  · have := (hk h1 _ _ _ e1).1
    omega
  · obtain ⟨_, q1, v1, k1, t1⟩ := hk h1 _ _ _ e1
    obtain ⟨_, q2, v2, k2, t2⟩ := hk h2 _ _ _ e2
    rw [t1, t2]
    exact hT.key v1 v2 (by rw [k1, k2, he])

end BeatLieb.V2
