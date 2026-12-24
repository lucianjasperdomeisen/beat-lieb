module

public import BeatLieb.Mag.Hs
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Without a field: the resolvent of the form is a Fourier multiplier

`Rm E 0` is defined with the closure of the jets of test functions. If an operator `G` maps Schwartz
functions `f` to Schwartz functions `ψ` with `E ψ - Δψ = f` in the weak sense, then `Rm E 0 = G`.
The jets of Schwartz functions are in the closure, because test functions are dense in `𝓢`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory SchwartzMap
open scoped ContDiff InnerProduct ENNReal LineDeriv

noncomputable section

variable {d : ℕ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the `j`-th unit vector -/
abbrev eu (j : Fin d) : Rd d := EuclideanSpace.single j 1

/-- the embedding into the component `k` -/
def ek (k : Kx d) : ℂ →L[ℂ] Jt ℂ d :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Kx d => ℂ).symm : (Kx d → ℂ) →L[ℂ] Jt ℂ d) ∘L
    ContinuousLinearMap.single ℂ (fun _ : Kx d => ℂ) k

theorem ek_apply (k : Kx d) (y : ℂ) (l : Kx d) : ek k y l = if l = k then y else 0 := by
  change (Pi.single k y : Kx d → ℂ) l = _
  rw [Pi.single_apply]

/-- a Schwartz function in `L²` -/
def es (ψ : 𝓢(Rd d, ℂ)) : Ls d := ψ.toLp 2 volume

theorem es_ae (ψ : 𝓢(Rd d, ℂ)) : es ψ =ᵐ[volume] ψ := ψ.coeFn_toLp (p := 2) two_ne_zero volume

/-- the jet of a Schwartz function -/
def Js (d : ℕ) (E : ℝ) : 𝓢(Rd d, ℂ) →L[ℂ] Lp (Jt ℂ d) 2 (volume : Measure (Rd d)) :=
  ((√E : ℝ) : ℂ) • ((ek none).compLpL 2 volume ∘L toLpCLM ℂ (E := Rd d) ℂ 2 volume)
    + ∑ j : Fin d, (ek (some (some j))).compLpL 2 volume ∘L (toLpCLM ℂ (E := Rd d) ℂ 2 volume
      ∘L LineDeriv.lineDerivOpCLM ℂ 𝓢(Rd d, ℂ) (eu j))

theorem Js_ae (E : ℝ) (ψ : 𝓢(Rd d, ℂ)) : Js d E ψ =ᵐ[volume] jt E (fun _ => 0) (Z0 d) ψ := by
  have h0 : Js d E ψ = ((√E : ℝ) : ℂ) • (ek none).compLpL 2 volume (es ψ)
      + ∑ j : Fin d, (ek (some (some j))).compLpL 2 volume (es (∂_{eu j} ψ)) := by
    rw [Js, _root_.add_apply, _root_.smul_apply, _root_.sum_apply]
    rfl
  have h1 : ∀ᵐ x, ∀ j : Fin d, (ek (some (some j))).compLpL 2 volume (es (∂_{eu j} ψ)) x
      = ek (some (some j)) (pt j ψ x) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (ek (some (some j))) (es (∂_{eu j} ψ)),
      es_ae (∂_{eu j} ψ)] with x h2 h3
    rw [h2, h3]
    congr 1
  rw [h0]
  filter_upwards [h1, Lp.coeFn_add (((√E : ℝ) : ℂ) • (ek none).compLpL 2 volume (es ψ))
      (∑ j : Fin d, (ek (some (some j))).compLpL 2 volume (es (∂_{eu j} ψ))),
    Lp.coeFn_smul ((√E : ℝ) : ℂ) ((ek none).compLpL 2 volume (es ψ)),
    ContinuousLinearMap.coeFn_compLpL (ek (d := d) none) (es ψ), es_ae ψ,
    Lp.coeFn_finsetSum Finset.univ fun j : Fin d =>
      (ek (some (some j))).compLpL 2 volume (es (∂_{eu j} ψ))] with x h2 h3 h4 h5 h6 h7
  rw [h3, Pi.add_apply, h4, h7, Pi.smul_apply, h5, h6, Finset.sum_apply]
  simp_rw [h2]
  refine PiLp.ext fun k => ?_
  rw [PiLp.add_apply, PiLp.smul_apply, ek_apply]
  have h8 : (∑ j : Fin d, ek (some (some j)) (pt j ψ x)) k
      = ∑ j : Fin d, ek (some (some j)) (pt j ψ x) k := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [h8]
  simp_rw [ek_apply]
  match k with
  | none => simp
  | some none => simp
  | some (some j) => simp [Dm_zero (F := ℂ)]

theorem ts_schw {θ : 𝓢(Rd d, ℂ)} (h : HasCompactSupport (θ : Rd d → ℂ)) : Ts (θ : Rd d → ℂ) :=
  ⟨θ.smooth ⊤, h⟩

/-- jets of Schwartz functions are limits of jets of test functions -/
theorem Js_mem (E : ℝ) (ψ : 𝓢(Rd d, ℂ)) :
    Js d E ψ ∈ (Jm E (fun _ => 0) (Z0 d)).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine map_mem_closure (Js d E).continuous (dense_hasCompactSupport ψ) fun θ hθ => ?_
  exact ⟨θ, ts_schw hθ, Js_ae E θ⟩

/-- the inner product of two jets -/
theorem inner_Js {E : ℝ} (hE : 0 ≤ E) (θ ψ : 𝓢(Rd d, ℂ)) :
    ⟪Js d E θ, Js d E ψ⟫ = (E : ℂ) * ⟪es θ, es ψ⟫ + ∑ j : Fin d, ⟪es (∂_{eu j} θ), es (∂_{eu j} ψ)⟫ := by
  have m : ∀ f : 𝓢(Rd d, ℂ), MemLp f 2 (volume : Measure (Rd d)) := fun f => f.memLp 2 two_ne_zero volume
  have e : ∀ f : 𝓢(Rd d, ℂ), es f = (m f).toLp f := fun f => f.toLp_of_ne_zero two_ne_zero
  have h1 := inner_toLp (m θ) (m ψ)
  have h2 := fun j : Fin d => inner_toLp (m (∂_{eu j} θ)) (m (∂_{eu j} ψ))
  simp_rw [e]
  rw [h1.2]
  simp_rw [(h2 _).2]
  rw [L2.inner_def, ← integral_const_mul, ← integral_finsetSum _ fun j _ => (h2 j).1,
    ← integral_add (h1.1.const_mul _) (integrable_finsetSum _ fun j _ => (h2 j).1)]
  refine integral_congr_ae ?_
  filter_upwards [Js_ae E θ, Js_ae E ψ] with x h3 h4
  rw [h3, h4, inner_J]
  simp only [jt_none, jt_some_none, jt_some_some, Complex.ofReal_zero, zero_smul, inner_zero_left, zero_add,
    Dm_zero (F := ℂ)]
  congr 1
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    mul_self_sqrt hE]

theorem cn_Js (E : ℝ) (ψ : 𝓢(Rd d, ℂ)) : cn d ℂ (Js d E ψ) = ((√E : ℝ) : ℂ) • es ψ := by
  refine Lp.ext ?_
  filter_upwards [cn_ae (Js d E ψ), Js_ae E ψ, es_ae ψ, Lp.coeFn_smul ((√E : ℝ) : ℂ) (es ψ)] with x h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, h3, jt_none]

/-- **identification of the resolvent without a field** -/
theorem Rm_eq {E : ℝ} (hE : 0 < E) {G : Ls d →L[ℂ] Ls d}
    (hG : ∀ f : 𝓢(Rd d, ℂ), ∃ ψ : 𝓢(Rd d, ℂ), G (es f) = es ψ ∧ ∀ θ : 𝓢(Rd d, ℂ),
      (E : ℂ) * ⟪es θ, es ψ⟫ + ∑ j : Fin d, ⟪es (∂_{eu j} θ), es (∂_{eu j} ψ)⟫ = ⟪es θ, es f⟫) :
    Rm E (fun _ => 0) (Z0 d) = G := by
  have h0 : DenseRange (toLpCLM ℂ (E := Rd d) ℂ 2 volume) := denseRange_toLpCLM ENNReal.ofNat_ne_top
  have h1 : ∀ f : 𝓢(Rd d, ℂ), Rm E (fun _ => 0) (Z0 d) (es f) = G (es f) := by
    intro f
    obtain ⟨ψ, h2, h3⟩ := hG f
    have h4 : Zm E (fun _ => 0) (Z0 d) (es f) = ((√E : ℝ) : ℂ) • Js d E ψ := by
      refine Zm_unique (Submodule.smul_mem _ _ (Js_mem E ψ)) ?_
      rintro Y ⟨w, hw, hY⟩
      set θ : 𝓢(Rd d, ℂ) := hw.cs.toSchwartzMap hw.sm with hθ
      have hY' : Y = Js d E θ := Lp.ext (hY.trans (Js_ae E θ).symm)
      rw [hY', inner_smul_right, inner_Js hE.le, h3, cn_Js, inner_smul_left, Complex.conj_ofReal]
    rw [h2, Rm, _root_.smul_apply, ContinuousLinearMap.comp_apply, h4, map_smul, cn_Js, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, mul_self_sqrt hE.le,
      inv_mul_cancel₀ hE.ne', Complex.ofReal_one, one_smul]
  exact ContinuousLinearMap.coeFn_injective
    (h0.equalizer (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext h1))

end

end BeatLieb.Mag
