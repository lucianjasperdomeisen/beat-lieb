module

public import BeatLieb.V2.WeakR
public import BeatLieb.D4.Nd.Crt

/-!
# Combinations of words as functions of `(s, σ)`
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology Set intervalIntegral
open BeatLieb.V2 (chP chi_zero chi_deriv chi_cont chi_edge parts psi psi_cont int_sum parts_sum Hf
  swap_c cont_int chi_nonneg trunc_lim trunc_le box)

noncomputable section

theorem _root_.BeatLieb.D4.Vw.le {m : ℕ} {ps : List (ℕ × ℕ)} (hp : Vw m ps) :
    ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m :=
  fun p h1 => ⟨(hp.2 p h1).1.le, (hp.2 p h1).2.le⟩

variable {ν : ℕ}

section
variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ) {δ : ℝ}

theorem ev_ds (hδ : 0 ≤ δ) {L : Cb} (hL : ∀ x ∈ L, Vw x.2.1 x.2.2) (s σ : ℝ) :
    HasDerivAt (fun s => ev (TT h δ s σ) L) (ev (thT (TT h δ s σ)) L) s := by
  induction L with
  | nil => exact hasDerivAt_const _ _
  | cons x L ih =>
    have h1 := hL x (by simp)
    exact ((TT_ds h hδ h1.1 h1.le s σ).const_mul _).add (ih fun y hy => hL y (by simp [hy]))

theorem ev_cont (hδ : 0 < δ) {L : Cb} (hL : ∀ x ∈ L, Vw x.2.1 x.2.2) :
    Continuous fun z : ℝ × ℝ => ev (TT h δ z.1 z.2) L := by
  induction L with
  | nil => exact continuous_const
  | cons x L ih =>
    have h1 := hL x (by simp)
    exact ((TT_cont h hδ h1.1 h1.le).const_mul _).add (ih fun y hy => hL y (by simp [hy]))

theorem omT_cont (hδ : 0 < δ) {m : ℕ} {ps : List (ℕ × ℕ)} (hp : Vw m ps) :
    Continuous fun z : ℝ × ℝ => omT (TT h δ z.1 z.2) m ps := by
  refine ((TT_cont h hδ hp.1 hp.le).const_mul _).sub (continuous_finsetSum _ fun g _ => ?_)
  refine TT_cont h hδ (by rw [List.length_map]; have := hp.1; omega) fun p h1 => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
  exact ⟨af_le (hp.le q hq).1, af_le (hp.le q hq).2⟩

variable {hc : List (ℚ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))}
  (hv : ∀ x ∈ hc, Vw x.2.1 x.2.2.1 ∧ Vw x.2.1 x.2.2.2 ∧ x.2.2.1.length = x.2.2.2.length)
include hv

theorem Hf_dσ (hδ : 0 ≤ δ) (s σ : ℝ) :
    HasDerivAt (fun σ => Hf (TT h δ s σ) hc) (Hf (omT (TT h δ s σ)) hc) σ := by
  induction hc with
  | nil => exact hasDerivAt_const _ _
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    exact (((TT_dσ h hδ h1.1 h1.le s σ).sub (TT_dσ h hδ h2.1 h2.le s σ)).const_mul _).add
      (ih fun y hy => hv y (by simp [hy]))

theorem Hf_om_cont (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ => Hf (omT (TT h δ z.1 z.2)) hc := by
  induction hc with
  | nil => exact continuous_const
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    exact (((omT_cont h hδ h1).sub (omT_cont h hδ h2)).const_mul _).add
      (ih fun y hy => hv y (by simp [hy]))

theorem Hf_cont (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ => Hf (TT h δ z.1 z.2) hc := by
  induction hc with
  | nil => exact continuous_const
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    exact (((TT_cont h hδ h1.1 h1.le).sub (TT_cont h hδ h2.1 h2.le)).const_mul _).add
      (ih fun y hy => hv y (by simp [hy]))

theorem Hf_low (hδ : 0 < δ) (S : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S →
    |Hf (TT h δ s σ) hc| ≤ C * exp σ := by
  induction hc with
  | nil => exact ⟨0, le_rfl, fun s σ _ _ => by simp [Hf]⟩
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    obtain ⟨C, hC, h3⟩ := ih fun y hy => hv y (by simp [hy])
    obtain ⟨C₁, hC₁, h4⟩ := TT_low h hδ S h1.1 h1.le
    obtain ⟨C₂, hC₂, h5⟩ := TT_low h hδ S h2.1 h2.le
    refine ⟨|(x.1 : ℝ)| * (C₁ + C₂) + C, by positivity, fun s σ hs hσ => ?_⟩
    have e1 : Hf (TT h δ s σ) (x :: L)
        = x.1 * (TT h δ s σ x.2.1 x.2.2.1 - TT h δ s σ x.2.1 x.2.2.2) + Hf (TT h δ s σ) L := rfl
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h6 := (abs_sub (TT h δ s σ x.2.1 x.2.2.1) (TT h δ s σ x.2.1 x.2.2.2)).trans
      (add_le_add (h4 s σ hs hσ) (h5 s σ hs hσ))
    have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg (x.1 : ℝ))
    have h8 := h3 s σ hs hσ
    linarith

theorem Hf_high (hδ : 0 < δ) (S : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → 0 ≤ σ →
    |Hf (TT h δ s σ) hc| ≤ C * exp (-(σ / 2)) := by
  induction hc with
  | nil => exact ⟨0, le_rfl, fun s σ _ _ => by simp [Hf]⟩
  | cons x L ih =>
    obtain ⟨h1, h2, h0⟩ := hv x (by simp)
    obtain ⟨C, hC, h3⟩ := ih fun y hy => hv y (by simp [hy])
    obtain ⟨C₁, hC₁, h4⟩ := TT_high h hδ S h1.1 h0 h1.le h2.le
    refine ⟨|(x.1 : ℝ)| * C₁ + C, by positivity, fun s σ hs hσ => ?_⟩
    have e1 : Hf (TT h δ s σ) (x :: L)
        = x.1 * (TT h δ s σ x.2.1 x.2.2.1 - TT h δ s σ x.2.1 x.2.2.2) + Hf (TT h δ s σ) L := rfl
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h7 := mul_le_mul_of_nonneg_left (h4 s σ hs hσ) (abs_nonneg (x.1 : ℝ))
    have h8 := h3 s σ hs hσ
    linarith

end

end

end BeatLieb.D4.Nd
