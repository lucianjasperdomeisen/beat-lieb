module

public import BeatLieb.V2.Pk
public import BeatLieb.D4.Crt

/-!
# Keys of words in four dimensions

Keys and classes are those of round 2 (`V2/Pk.lean`). Two words with the same class number have the same
value under every functional with the properties `D4.TF`.
-/

@[expose] public section

namespace BeatLieb.D4

open BeatLieb.V2 (ix cod key N0 look dcp trw vkb chn cht ix_eq dcp_eq cod_nil cod_cons cod_append s16
  cod_s16 perm_of_code nrm key_inj look_lf look_nd cht_nd look_spec)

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

/-- **words with the same class number have the same value** -/
theorem TF.look {rp t : V2.Tr} (h : cht rp t = true) {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) {m m' : ℕ}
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

end BeatLieb.D4
