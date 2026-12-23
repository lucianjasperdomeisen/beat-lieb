module

public import BeatLieb.V2.Sqz

/-!
# Packed evaluation of the identities
-/

@[expose] public section

namespace BeatLieb.V2

/-! ### Definitions for the kernel -/

/-- packed value of a word -/
noncomputable def wdz (t : Tr) (m : ℕ) (ps : List (ℕ × ℕ)) : ℤ := TB t (key m (cod ps))

/-- `f 0 + … + f (n-1)` -/
def rgs (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun g ih => Int.add ih (f g)) n

/-- insertion of a gap -/
def afz (g a : ℕ) : ℕ := cond (Nat.blt g a) (Nat.succ a) a

/-- code of the pairs after insertion of a gap -/
def cda (g : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun p _ ih => Nat.add (Nat.pow 16 (ix (afz g p.1) (afz g p.2))) ih) l

/-- packed `gaT` -/
noncomputable def gaz (t : Tr) (m : ℕ) (ps : List (ℕ × ℕ)) : ℤ :=
  Int.add (Int.add (Int.mul 3 (wdz t m ps)) (sm1 (fun qs => wdz t m qs) (gpl ps)))
    (Int.mul 2 (rgs (fun g => TB t (key (Nat.succ m)
      (Nat.add (Nat.pow 16 (ix 0 (Nat.succ g))) (cda g ps)))) m))

/-- packed `omT` -/
noncomputable def omz (t : Tr) (m : ℕ) (ps : List (ℕ × ℕ)) : ℤ :=
  Int.sub (Int.mul (Int.sub (Int.ofNat m) (Int.ofNat ps.length)) (wdz t m ps))
    (rgs (fun g => TB t (key (Nat.succ m) (cda g ps))) m)

/-- packed `thT` -/
noncomputable def thz (t : Tr) (m : ℕ) (ps : List (ℕ × ℕ)) : ℤ :=
  Int.sub (Int.neg (Int.mul (Int.ofNat ps.length) (wdz t m ps)))
    (rgs (fun g => TB t (key (Nat.succ m)
      (Nat.add (Nat.pow 16 (ix (Nat.succ g) (Nat.succ g))) (cda g ps)))) m)

/-- packed `ev` -/
noncomputable def evz (t : Tr) (L : Cb) : ℤ := sm1 (fun x => Int.mul x.1 (wdz t x.2.1 x.2.2)) L

/-- packed `ev (thT T)` -/
noncomputable def evt (t : Tr) (L : Cb) : ℤ := sm1 (fun x => Int.mul x.1 (thz t x.2.1 x.2.2)) L

/-- valid words with at most 7 gaps -/
def vk7 (m : ℕ) (ps : List (ℕ × ℕ)) : Bool := vkb m ps && Nat.ble m 7

/-! ### Linking -/

theorem afz_eq (g a : ℕ) : af g a = afz g a := by
  unfold af afz
  cases h : Nat.blt g a with
  | true => rw [Bool.cond_true, ite_eq_left (Nat.blt_eq.mp h)]
  | false => rw [Bool.cond_false, ite_eq_right fun h2 => by rw [Nat.blt_eq.mpr h2] at h; cases h]

theorem cda_eq (g : ℕ) (l : List (ℕ × ℕ)) : cod (l.map (afp g)) = cda g l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, cod_cons, ih, afp, afz_eq, afz_eq]; rfl

variable {rp t : Tr} {T : ℕ → List (ℕ × ℕ) → ℝ}

theorem Rp.range {τ : ℕ → ℝ} {f : ℕ → ℝ} {g : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, Rp τ 1 (f i) (g i)) :
    Rp τ n (∑ i ∈ Finset.range n, f i) (rgs g n) := by
  induction n with
  | zero => exact Rp.zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem Vk.after {m : ℕ} {ps : List (ℕ × ℕ)} (h : Vk m ps) (hm : m ≤ 7) (g : ℕ) :
    Vk (m + 1) (ps.map (afp g)) := by
  refine ⟨⟨by rw [List.length_map]; have := h.1.1; omega, fun p hp => ?_⟩, by omega⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := h.1.2 q hq
  have h1 : ∀ a, a < m → af g a < m + 1 := fun a ha => by unfold af; split_ifs <;> omega
  exact ⟨h1 _ this.1, h1 _ this.2⟩

theorem Vk.after' {m : ℕ} {ps : List (ℕ × ℕ)} (h : Vk m ps) (hm : m ≤ 7) (g : ℕ) {a b : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) : Vk (m + 1) ((a, b) :: ps.map (afp g)) := by
  have h1 := h.after hm g
  refine ⟨⟨by rw [List.length_cons, List.length_map]; have := h.1.1; omega, fun p hp => ?_⟩, h1.2⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by simpa using Nat.lt_succ_of_le ha, by simpa using Nat.lt_succ_of_le hb⟩
  · exact h1.1.2 p hp

theorem gpl_mem {ps : List (ℕ × ℕ)} {m : ℕ} (h : ∀ p ∈ ps, p.1 < m ∧ p.2 < m) :
    ∀ qs ∈ gpl ps, ∀ q ∈ qs, q.1 < m ∧ q.2 < m := by
  induction ps with
  | nil => simp [gpl]
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    have h1 := h (a, b) (by simp)
    have h2 : ∀ q ∈ ps, q.1 < m ∧ q.2 < m := fun q hq => h q (by simp [hq])
    intro qs hqs q hq
    simp only [gpl, List.mem_cons, List.mem_map] at hqs
    rcases hqs with rfl | rfl | ⟨rs, hrs, rfl⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨by simp only; omega, h1.1⟩
      · exact h2 q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨by simp only; omega, h1.2⟩
      · exact h2 q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · exact ih h2 rs hrs q hq

theorem gpl_len (ps : List (ℕ × ℕ)) : (gpl ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [gpl, List.length_cons, List.length_map, ih]
    ring

theorem vk7_iff {m : ℕ} {ps : List (ℕ × ℕ)} (h : vk7 m ps = true) : Vk m ps ∧ m ≤ 7 := by
  simp only [vk7, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨vkb_iff h.1, h.2⟩

theorem Rp.gaT (h : cht rp t = true) (hT : TF T) {m : ℕ} {ps : List (ℕ × ℕ)}
    (hv : vk7 m ps = true) : Rp (tv T t) 40 (V2.gaT T m ps) (gaz t m ps) := by
  obtain ⟨h1, hm⟩ := vk7_iff hv
  have a1 := (Rp.word h hT h1).smul 3
  have a2 := Rp.lsum (τ := tv T t) (l := gpl ps) (f := T m) (g := fun qs => wdz t m qs)
    (A := fun _ => 1) fun qs hqs => Rp.word h hT ⟨⟨by rw [gpl_length ps qs hqs]; exact h1.1.1,
      gpl_mem h1.1.2 qs hqs⟩, h1.2⟩
  have a3 := (Rp.range (τ := tv T t) (n := m) (f := fun g => T (m + 1) ((0, g + 1) :: ps.map (afp g)))
    (g := fun g => TB t (key (Nat.succ m) (Nat.add (Nat.pow 16 (ix 0 (Nat.succ g))) (cda g ps))))
    fun g hg => by
      have := Rp.word h hT (h1.after' hm g (a := 0) (b := g + 1) (by omega) (by omega))
      rw [cod_cons, cda_eq] at this
      exact this).smul 2
  have a4 := (a1.add a2).add a3
  refine Rp.mono (z := gaz t m ps) (r := V2.gaT T m ps) (A := (3 : ℤ).natAbs * 1 + ((gpl ps).map fun _ => 1).sum + (2 : ℤ).natAbs * m)
    ?_ ?_
  · have e : V2.gaT T m ps = ((3 : ℤ) : ℝ) * T m ps + ((gpl ps).map (T m)).sum
        + ((2 : ℤ) : ℝ) * ∑ g ∈ Finset.range m, T (m + 1) ((0, g + 1) :: ps.map (afp g)) := by
      rw [V2.gaT, gp]; push_cast; rfl
    rw [e]
    exact a4
  · have h2 : ((gpl ps).map fun _ => 1).sum = 2 * ps.length := by simp [gpl_len]
    have := h1.1.1
    have e1 : (3 : ℤ).natAbs = 3 := rfl
    have e2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2, e1, e2]
    omega

theorem Rp.omT (h : cht rp t = true) (hT : TF T) {m : ℕ} {ps : List (ℕ × ℕ)}
    (hv : vk7 m ps = true) : Rp (tv T t) 40 (V2.omT T m ps) (omz t m ps) := by
  obtain ⟨h1, hm⟩ := vk7_iff hv
  have a1 := (Rp.word h hT h1).smul (Int.sub (Int.ofNat m) (Int.ofNat ps.length))
  have a3 := Rp.range (τ := tv T t) (n := m) (f := fun g => T (m + 1) (ps.map (afp g)))
    (g := fun g => TB t (key (Nat.succ m) (cda g ps))) fun g hg => by
      have := Rp.word h hT (h1.after hm g)
      rw [cda_eq] at this
      exact this
  have e0 : Int.sub (Int.ofNat m) (Int.ofNat ps.length) = (m : ℤ) - ps.length := rfl
  have a4 := a1.sub a3
  refine Rp.mono (z := omz t m ps) (r := V2.omT T m ps) (A := (Int.sub (Int.ofNat m) (Int.ofNat ps.length)).natAbs * 1 + m)
    ?_ ?_
  · have e : V2.omT T m ps = ((Int.sub (Int.ofNat m) (Int.ofNat ps.length) : ℤ) : ℝ) * T m ps
        - ∑ g ∈ Finset.range m, T (m + 1) (ps.map (afp g)) := by
      rw [V2.omT, e0]; push_cast; rfl
    rw [e]
    exact a4
  · have := h1.1.1
    rw [e0]
    omega

theorem Rp.thT (h : cht rp t = true) (hT : TF T) {m : ℕ} {ps : List (ℕ × ℕ)}
    (hv : vk7 m ps = true) : Rp (tv T t) 40 (V2.thT T m ps) (thz t m ps) := by
  obtain ⟨h1, hm⟩ := vk7_iff hv
  have a1 := ((Rp.word h hT h1).smul (Int.ofNat ps.length)).neg
  have a3 := Rp.range (τ := tv T t) (n := m)
    (f := fun g => T (m + 1) ((g + 1, g + 1) :: ps.map (afp g)))
    (g := fun g => TB t (key (Nat.succ m)
      (Nat.add (Nat.pow 16 (ix (Nat.succ g) (Nat.succ g))) (cda g ps)))) fun g hg => by
      have := Rp.word h hT (h1.after' hm g (a := g + 1) (b := g + 1) (by omega) (by omega))
      rw [cod_cons, cda_eq] at this
      exact this
  have a4 := a1.sub a3
  refine Rp.mono (z := thz t m ps) (r := V2.thT T m ps) (A := (Int.ofNat ps.length).natAbs * 1 + m)
    ?_ ?_
  · have e : V2.thT T m ps = -(((Int.ofNat ps.length : ℤ) : ℝ) * T m ps)
        - ∑ g ∈ Finset.range m, T (m + 1) ((g + 1, g + 1) :: ps.map (afp g)) := by
      rw [V2.thT]; push_cast; rfl
    rw [e]
    exact a4
  · have := h1.1.1
    have e1 : (Int.ofNat ps.length).natAbs = ps.length := rfl
    rw [e1]
    omega

theorem Rp.ev (h : cht rp t = true) (hT : TF T) {L : Cb} (hL : ∀ x ∈ L, vkb x.2.1 x.2.2 = true) :
    Rp (tv T t) (L.map fun x => x.1.natAbs * 1).sum (V2.ev T L) (evz t L) :=
  Rp.lsum fun x hx => (Rp.word h hT (vkb_iff (hL x hx))).smul x.1

theorem Rp.evt (h : cht rp t = true) (hT : TF T) {L : Cb} (hL : ∀ x ∈ L, vk7 x.2.1 x.2.2 = true) :
    Rp (tv T t) (L.map fun x => x.1.natAbs * 40).sum (V2.ev (V2.thT T) L) (V2.evt t L) :=
  Rp.lsum fun x hx => (Rp.thT h hT (hL x hx)).smul x.1

end BeatLieb.V2
