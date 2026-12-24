module

public import BeatLieb.V2.Rpk
public import BeatLieb.D4.Pk

/-!
# Packing in four dimensions

The packing `Rp` is the one of round 2 (`V2/Rpk.lean`). Here is the value of a word.
-/

@[expose] public section

namespace BeatLieb.D4

open BeatLieb.V2 (ix cod key N0 look dcp trw vkb chn cht ix_eq dcp_eq cod_nil cod_cons cod_append s16
  cod_s16 perm_of_code nrm key_inj look_lf look_nd cht_nd look_spec)
open BeatLieb.V2 (W TB sm1 Rp)

/-! ### The value of a word -/

open Classical in
/-- the value of a class -/
noncomputable def tv (T : ℕ → List (ℕ × ℕ) → ℝ) (t : V2.Tr) (i : ℕ) : ℝ :=
  if h : ∃ w : ℕ × List (ℕ × ℕ), Vk w.1 w.2 ∧ look (key w.1 (cod w.2)) t = i then
    T h.choose.1 h.choose.2 else 0

theorem Rp.word {rp t : V2.Tr} (h : cht rp t = true) {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) {m : ℕ}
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

end BeatLieb.D4
