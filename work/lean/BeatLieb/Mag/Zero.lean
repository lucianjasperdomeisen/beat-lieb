module

public import BeatLieb.D4.Nd.All
public import BeatLieb.Mag.Stat

/-!
# No field: the number `N_A(V)` for `A = 0`

The bound for operator-valued potentials on complex Hilbert spaces, applied to `V₊(x) · 1` on `ℂ^ν`. So the
bound without a field holds for the number `N_A(V)` of `Mag/Stat.lean` with `A = 0`, that is, for complex
functions with `ν` components.
-/

@[expose] public section

namespace BeatLieb.Mag

open MeasureTheory Real
open scoped ContDiff ENNReal Matrix
open BeatLieb.V2.Nd (BdG AdmissibleOpC NOpC trpC opC_of_bdG Lcl LaptevWeidlAt)

noncomputable section

variable {d ν : ℕ}

theorem covD_zero (j : Fin d) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν))
    (x : EuclideanSpace ℝ (Fin d)) :
    covD (fun _ _ => 0) j u x = fderiv ℝ u x (EuclideanSpace.single j 1) := by
  rw [covD, Matrix.zero_mulVec, WithLp.toLp_zero, smul_zero, sub_zero]

/-- `V₊(x)` times the identity -/
def posI (ν : ℕ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin ν) →L[ℂ] EuclideanSpace ℂ (Fin ν) :=
  ((max (V x) 0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _

theorem inner_posI (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℂ (Fin ν)) :
    inner ℂ f (posI ν V x g) = ((max (V x) 0 : ℝ) : ℂ) * inner ℂ f g := inner_smul_right _ _ _

theorem posI_pos (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (posI ν V x).IsPositive := by
  refine ⟨fun f g => ?_, fun f => ?_⟩
  · change inner ℂ (((max (V x) 0 : ℝ) : ℂ) • f) g = inner ℂ f (((max (V x) 0 : ℝ) : ℂ) • g)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · change 0 ≤ (inner ℂ (((max (V x) 0 : ℝ) : ℂ) • f) f).re
    rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    have h : ((max (V x) 0 : ℝ) : ℂ) * ((‖f‖ : ℝ) : ℂ) ^ 2 = ((max (V x) 0 * ‖f‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    change 0 ≤ (((max (V x) 0 : ℝ) : ℂ) * ((‖f‖ : ℝ) : ℂ) ^ 2).re
    rw [h, Complex.ofReal_re]
    exact mul_nonneg (le_max_right _ _) (sq_nonneg _)

theorem trpC_posI_le (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    trpC p (posI ν V x) ≤ ν * ENNReal.ofReal (max (V x) 0 ^ p) := by
  refine iSup_le fun n => iSup₂_le fun e he => ?_
  have h1 : ∀ i, (inner ℂ (e i) (posI ν V x (e i))).re = max (V x) 0 := fun i => by
    rw [inner_posI, inner_self_eq_norm_sq_to_K, he.1 i]
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : n ≤ ν := by
    have := he.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  gcongr

theorem admissible_posI {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : Submodule ℂ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin ν))}
    (hM : AdmissibleMag (fun _ _ => 0) V M) : AdmissibleOpC (posI ν V) M := by
  refine ⟨hM.1, fun u hu h0 => ?_⟩
  have h1 := hM.2 u hu h0
  simp only [covD_zero] at h1
  refine h1.trans_le ?_
  have h2 : ∀ x, (inner ℂ (u x) (posI ν V x (u x))).re = max (V x * ‖u x‖ ^ 2) 0 := fun x => by
    rw [inner_posI, inner_self_eq_norm_sq_to_K]
    have h : ((max (V x) 0 : ℝ) : ℂ) * ((‖u x‖ : ℝ) : ℂ) ^ 2 = ((max (V x) 0 * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    change (((max (V x) 0 : ℝ) : ℂ) * ((‖u x‖ : ℝ) : ℂ) ^ 2).re = _
    rw [h, Complex.ofReal_re, max_mul_of_nonneg _ _ (sq_nonneg _), zero_mul]
  have h3 : Integrable (fun x => V x * ‖u x‖ ^ 2) volume := by
    by_contra h
    rw [integral_undef h] at h1
    exact absurd h1 (not_lt.mpr (integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _))
  simp only [h2]
  exact integral_mono h3 h3.pos_part fun x => le_max_left _ _

/-- the bound without a field for complex functions with `ν` components -/
theorem NA_zero_le (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) (hB : BdG d κ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume) :
    (NA (ν := ν) (fun _ _ => 0) V : ℝ≥0∞) ≤ ENNReal.ofReal (ν * κ * ∫ x, max (V x) 0 ^ (d / 2 : ℝ)) := by
  have h1 : NA (ν := ν) (fun _ _ => 0) V ≤ NOpC (posI ν V) :=
    iSup₂_le fun M hM => le_iSup₂_of_le M (admissible_posI hM) le_rfl
  have h2 := opC_of_bdG hd hκ hB (posI ν V) (posI_pos V) fun f g => by
    simp only [inner_posI]
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hplus.aestronglyMeasurable).mul_const _
  have hd0 : (0 : ℝ) < d / 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have h3 : Integrable (fun x => max (V x) 0 ^ (d / 2 : ℝ)) volume := by
    have he : ((d : ℝ≥0∞) / 2).toReal = d / 2 := by simp [ENNReal.toReal_div]
    have h4 := hplus.integrable_norm_rpow
      (by simp [ENNReal.div_eq_zero_iff]; omega) (ENNReal.div_ne_top (ENNReal.natCast_ne_top d) (by norm_num))
    rw [he] at h4
    exact h4.congr (Filter.Eventually.of_forall fun x => by
      beta_reduce; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)])
  have h5 : ∫⁻ x, trpC (d / 2) (posI ν V x) ≤ ν * ENNReal.ofReal (∫ x, max (V x) 0 ^ (d / 2 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal h3
      (Filter.Eventually.of_forall fun x => rpow_nonneg (le_max_right _ _) _),
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top ν)]
    exact lintegral_mono fun x => trpC_posI_le V x _
  calc (NA (ν := ν) (fun _ _ => 0) V : ℝ≥0∞) ≤ (NOpC (posI ν V) : ℝ≥0∞) := by exact_mod_cast h1
    _ ≤ ENNReal.ofReal κ * (ν * ENNReal.ofReal (∫ x, max (V x) 0 ^ (d / 2 : ℝ))) :=
        h2.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg ν), ENNReal.ofReal_natCast]
        ring

/-- **Theorem 2 of `proof6.tex` for the number `N_A(V)` with `A = 0`**: complex functions with `ν` components, a
scalar potential with `V₊ ∈ L^(d/2)`, `d ≥ 4`. For `ν = 1` this is the statement in the paper. -/
theorem theorem2_zero_field (hd : 4 ≤ d) (hLW : 5 ≤ d → LaptevWeidlAt 2 (d - 4))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume) :
    (NA (ν := ν) (fun _ _ => 0) V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (BeatLieb.D4.Nd.beta0 * Lcl 0 d) * ∫ x, max (V x) 0 ^ (d / 2 : ℝ)) :=
  NA_zero_le (by omega) (BeatLieb.D4.Nd.beta0_Lcl_pos d) (BeatLieb.D4.Nd.bdG_all hd hLW) V hplus

end

end BeatLieb.Mag
