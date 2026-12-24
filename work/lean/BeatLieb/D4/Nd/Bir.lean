module

public import BeatLieb.D4.Nd.Eig
public import BeatLieb.D4.Birm

/-!
# The Birman–Schwinger inequality for vector valued functions
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory FourierTransform SchwartzMap Real
open scoped ComplexConjugate ENNReal LineDeriv
open BeatLieb.V2.Nd (HK hv hk_ext dia dia_apply dia_mul star_dia)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ}

/-- a vector of Schwartz functions as an element of `L²(ℝ⁴; ℂ^ν)` -/
def emV (u : Fin ν → 𝓢(E4, ℂ)) : H ν := hv fun a => em (u a)

theorem emV_apply (u : Fin ν → 𝓢(E4, ℂ)) (a : Fin ν) : emV u a = em (u a) := rfl

/-- `∂ⱼ` on every component -/
def dV (j : Fin 4) (u : Fin ν → 𝓢(E4, ℂ)) : Fin ν → 𝓢(E4, ℂ) := fun a => ∂_{ej j} (u a)

/-- Cauchy–Schwarz for the form `⟪f, (-Δ+E)⁻¹ k⟫` -/
theorem cs_G0 {E : ℝ} (hE : 0 < E) (f k : H ν) :
    ‖⟪f, dia (G0op E) k⟫‖ ^ 2 ≤ (⟪f, dia (G0op E) f⟫).re * (⟪k, dia (G0op E) k⟫).re := by
  have h1 : ∀ x y : H ν, ⟪x, dia (G0op E) y⟫ = ⟪dia (fm (gh E)) x, dia (fm (gh E)) y⟫ := fun x y => by
    rw [G0op_eq_sq hE, ← dia_mul]
    have h2 := inner_star_left (dia (fm (gh E)) : H ν →L[ℂ] H ν) x (dia (fm (gh E)) y)
    rw [star_dia, star_fm_gh hE] at h2
    exact h2.symm
  rw [h1 f k, h1 f f, h1 k k, re_self, re_self, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

namespace RT
variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ) {E : ℝ}

/-- **Birman–Schwinger.** -/
theorem birman (hE : 0 < E) (u : Fin ν → 𝓢(E4, ℂ))
    (hlt : ∑ j, ‖emV (dV j u)‖ ^ 2 + E * ‖emV u‖ ^ 2 < ‖mF φ (emV u)‖ ^ 2) :
    ‖mF φ (emV u)‖ ^ 2 < (⟪mF φ (emV u), h.op.Q E (mF φ (emV u))⟫).re := by
  have hk1 := fun a => exists_pre hE (u a)
  choose k hk using hk1
  have hG : dia (G0op E) (emV k) = emV u := hk_ext fun a => by
    rw [dia_apply, emV_apply, G0op_em hE, hk]; rfl
  have hD : ∀ j, dia (D0op j E) (emV k) = emV (dV j u) := fun j => hk_ext fun a => by
    rw [dia_apply, emV_apply, D0op_em' hE, hk]; rfl
  set w := mF φ (emV u) with hw
  set d := ∑ j, ‖emV (dV j u)‖ ^ 2 + E * ‖emV u‖ ^ 2 with hd
  have hd0 : 0 ≤ d := by positivity
  have h1 : (⟪emV k, dia (G0op E) (emV k)⟫).re = d := by
    have h2 := h.op.energy hE (emV k)
    change (⟪emV k, dia (G0op E) (emV k)⟫).re
      = ∑ j, ‖dia (D0op j E) (emV k)‖ ^ 2 + E * ‖dia (G0op E) (emV k)‖ ^ 2 at h2
    rw [h2, hG]
    simp only [hD]
    rfl
  have hs : ∀ x y : H ν, ⟪mF φ x, y⟫ = ⟪x, mF φ y⟫ := fun x y => by
    have h2 := inner_star_left (mF φ) x y
    rwa [show star (mF φ) = mF φ from h.op.star_φ] at h2
  have h3 : ⟪mF φ w, dia (G0op E) (emV k)⟫ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [hG, hs, ← hw, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h4 : ⟪mF φ w, dia (G0op E) (mF φ w)⟫ = ⟪w, h.op.Q E w⟫ := by
    rw [hs]; rfl
  have h5 := cs_G0 hE (mF φ w) (emV k)
  rw [h3, h4, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h5
  set X := (⟪w, h.op.Q E w⟫).re with hX
  have hX0 : 0 ≤ X := h.op.re_inner_Q hE w
  have ht : 0 < ‖w‖ ^ 2 := hd0.trans_lt hlt
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_le_mul hcon le_rfl hd0 ht.le]

end RT

end

end BeatLieb.D4.Nd
