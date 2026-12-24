module

public import BeatLieb.D4.Nd.VEst
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The formula for `R`

`B(α, E) = E tr G + ∫₀^α 2a(α-a) tr (GV)³ da` satisfies `∂_E B = F`, and `B(α, E) = α² E tr G₀VG₀VG₀ + O(1/E)`.
So `∫₀^∞ F dE = α² c - lim_{E → 0} B(α, E)` with `c = lim_{E → ∞} E tr G₀VG₀VG₀`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology Set intervalIntegral
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- `∑ g(αμ_i)` for the eigenvalues `μ_i` of `φG₀φ`, see `BeatLieb.D4.Nd.Eig` -/
def Gf (α E : ℝ) : ℝ := ∫ a in (0 : ℝ)..α, 2 * (a * (α - a)) * tW h a E

/-- the primitive of `F` in the energy -/
def Bf (α E : ℝ) : ℝ := E * tA h α E + Gf h α E

section
variable {a E : ℝ} (ha : 0 ≤ a) (hE : 0 < E)
include ha hE

/-- `tr (GV)³ = tr φGVGVGφ` -/
theorem tW_eq : tW h a E = (KOp.tr (Mr h w1 * (pt ha hE).Gr h * Vr h w1 * (pt ha hE).Gr h
    * star (Mr h w1 * (pt ha hE).Gr h * Vr h w1)) ()).re := by
  have P := pt ha hE
  have h1 := P.tr_vw h [false, true, false, true, false, true] ()
  have h2 : KOp.Pn (-6) (P.vw h [false, true, false, true, false]) :=
    ((P.vw_cls h [false, true, false, true, false]).2.2 (by simp [nv])).mono (by simp [ng])
  have h3 : P.vw h [false, true, false, true, false, true]
      = P.vw h [false, true, false, true, false] * Mr h w1 * Mr h w1 := by
    rw [mul_assoc, Mr_sq h, ← (sm_Vr h).right h2,
      show [false, true, false, true, false, true] = [false, true, false, true, false] ++ [true] from rfl,
      P.vw_append]
    simp [Par.vl]
  rw [h3, ((h2.kn.mul (kn_Mr h)).kn).tr_comm (kn_Mr h) (by norm_num)] at h1
  rw [tW, ← h1]
  congr 2
  simp only [star_mul, star_Vr, star_Mr, P.star_Gr, Par.vw_cons, Par.vw_nil, Par.vl, mul_one, mul_assoc]

/-- `0 ≤ tr (GV)³` -/
theorem tW_nn : 0 ≤ tW h a E := by
  have P := pt ha hE
  rw [tW_eq h ha hE]
  refine pos01 h ha hE (t := -2) ?_ le_rfl
  exact (((kn_Mr h).mul_W (P.W_Gr h)).mul (kn_Vr h)).kn.mono (by norm_num)

end

section
variable {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
include hα hE

theorem tW_meas : AEStronglyMeasurable (fun a => 2 * (a * (α - a)) * tW h a E)
    (volume.restrict (uIoc 0 α)) := by
  rw [uIoc_of_le hα.le]
  refine ContinuousOn.aestronglyMeasurable (fun a ha => ?_) measurableSet_Ioc
  have h1 : ContinuousAt (fun a => tW h a E) a := (tW_da h ha.1 hE).continuousAt
  have h2 : ContinuousAt (fun a : ℝ => 2 * (a * (α - a))) a := by fun_prop
  exact (h2.mul h1).continuousWithinAt

omit hE in
/-- a bounded function of `a` is integrable against the weight -/
theorem wgt_le {a C x : ℝ} (ha : a ∈ uIoc 0 α) (hx : |x| ≤ C) :
    ‖2 * (a * (α - a)) * x‖ ≤ 2 * (α * α) * C := by
  rw [uIoc_of_le hα.le] at ha
  have h1 := ha.1
  have h2 := ha.2
  have h3 : 0 ≤ a * (α - a) := mul_nonneg h1.le (by linarith)
  have h4 : a * (α - a) ≤ α * α := mul_le_mul h2 (by linarith) (by linarith) hα.le
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr

theorem tW_int : IntervalIntegrable (fun a => 2 * (a * (α - a)) * tW h a E) volume 0 α := by
  obtain ⟨C, hC, h1⟩ := tW_small h hα.le hE
  refine (intervalIntegrable_const (c := 2 * (α * α) * (C / E))).mono_fun (tW_meas h hα hE) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun a ha => ?_
  refine (wgt_le hα ha ?_).trans (le_abs_self _)
  rw [uIoc_of_le hα.le] at ha
  exact h1 a E ha.1.le ha.2 le_rfl

/-- the derivative under the integral sign -/
theorem Gf_dE' : IntervalIntegrable (fun a => 2 * (a * (α - a)) * (-3 * tX h a E)) volume 0 α ∧
    HasDerivAt (fun E => Gf h α E) (∫ a in (0 : ℝ)..α, 2 * (a * (α - a)) * (-3 * tX h a E)) E := by
  have hE2 : 0 < E / 2 := by positivity
  obtain ⟨C, hC, h1⟩ := vt_bdd h hα.le hE2 (F := [false, true, false, true, false, true, false])
    (by simp [ng, nv])
  have hs : Ioi (E / 2) ∈ 𝓝 E := Ioi_mem_nhds (by linarith)
  have hX : AEStronglyMeasurable (fun a => 2 * (a * (α - a)) * (-3 * tX h a E))
      (volume.restrict (uIoc 0 α)) := by
    have h2 : AEStronglyMeasurable (fun a => 2 * (a * (α - a)) * deriv (fun a => tU h a E) a)
        (volume.restrict (uIoc 0 α)) := by
      refine Measurable.aestronglyMeasurable ?_
      exact (by fun_prop : Measurable fun a : ℝ => 2 * (a * (α - a))).mul (measurable_deriv _)
    refine h2.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun a ha => ?_
    rw [uIoc_of_le hα.le] at ha
    simp only [(tU_da h ha.1 hE).deriv]
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun E a => 2 * (a * (α - a)) * tW h a E)
    (F' := fun E a => 2 * (a * (α - a)) * (-3 * tX h a E))
    (bound := fun _ => 2 * (α * α) * (3 * C)) hs ?_ (tW_int h hα hE) hX ?_ intervalIntegrable_const ?_
  · filter_upwards [hs] with x hx
    exact tW_meas h hα (hE2.trans hx)
  · refine ae_of_all _ fun a ha x hx => wgt_le hα ha ?_
    rw [uIoc_of_le hα.le] at ha
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (h1 a x ha.1.le ha.2 (mem_Ioi.mp hx).le) (by norm_num)
  · refine ae_of_all _ fun a ha x hx => ?_
    rw [uIoc_of_le hα.le] at ha
    exact (tW_dE h ha.1.le (hE2.trans hx)).const_mul _

/-- integration by parts in the coupling -/
theorem Gf_int : ∫ a in (0 : ℝ)..α, 2 * (a * (α - a)) * (-3 * tX h a E)
    = -α * tB h α E - 2 * tA h α E := by
  let Ψ : ℝ → ℝ := fun a => 2 * (a * (α - a)) * tU h a E + (α - 2 * a) * tB h a E - 2 * tA h a E
  have hd : ∀ a, 0 < a → HasDerivAt Ψ (2 * (a * (α - a)) * (-3 * tX h a E)) a := fun a ha => by
    have h1 : HasDerivAt (fun a : ℝ => 2 * (a * (α - a))) (2 * (α - 2 * a)) a := by
      have := ((hasDerivAt_id a).mul ((hasDerivAt_id a).const_sub α)).const_mul 2
      refine this.congr_deriv ?_
      simp only [id]; ring
    have h2 : HasDerivAt (fun a : ℝ => α - 2 * a) (-2) a := by
      have := ((hasDerivAt_id a).const_mul 2).const_sub α
      refine this.congr_deriv ?_
      simp
    refine (((h1.mul (tU_da h ha hE)).add (h2.mul (tB_da h ha hE))).sub
      ((tA_da h ha hE).const_mul 2)).congr_deriv ?_
    ring
  obtain ⟨C₁, hC₁, h1⟩ := vt_bdd h hα.le hE (F := [false, true, false, true, false]) (by simp [ng, nv])
  obtain ⟨C₂, hC₂, h2⟩ := tB_small h hα.le hE
  obtain ⟨C₃, hC₃, h3⟩ := tA_small h hα.le hE
  have h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 0) := by
    have h4 : Tendsto (fun a : ℝ => (2 * α * C₁ + α * C₂ + 2 * C₃) * a) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun a : ℝ => (2 * α * C₁ + α * C₂ + 2 * C₃) * a) (𝓝 0)
          (𝓝 ((2 * α * C₁ + α * C₂ + 2 * C₃) * 0)) := by
        exact (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h4
    have h5 : Ioo 0 α ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hα
    filter_upwards [h5] with a ha
    have e1 := h1 a E ha.1.le ha.2.le le_rfl
    have e2 := h2 a E ha.1.le ha.2.le le_rfl
    have e3 := h3 a E ha.1.le ha.2.le le_rfl
    have a1 : |2 * (a * (α - a))| ≤ 2 * α * a := by
      have := ha.1
      have := ha.2
      rw [abs_of_nonneg (by have := mul_nonneg ha.1.le (by linarith : 0 ≤ α - a); positivity)]
      nlinarith
    have a2 : |α - 2 * a| ≤ α := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
    calc ‖Ψ a‖ ≤ |2 * (a * (α - a)) * tU h a E| + |(α - 2 * a) * tB h a E| + |2 * tA h a E| :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * α * a * C₁ + α * (C₂ * a) + 2 * (C₃ * a) := by
          rw [abs_mul (2 * (a * (α - a))) (tU h a E), abs_mul (α - 2 * a) (tB h a E),
            abs_mul 2 (tA h a E), abs_two]
          have := ha.1.le
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul a1 e1 (abs_nonneg _) (by positivity)
          · exact mul_le_mul a2 e2 (abs_nonneg _) hα.le
          · exact mul_le_mul_of_nonneg_left e3 two_pos.le
      _ = _ := by ring
  have hb : Tendsto Ψ (𝓝[<] α) (𝓝 (Ψ α)) := (hd α hα).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto hα (fun a ha => hd a ha.1) (Gf_dE' h hα hE).1 h0 hb]
  simp only [Ψ]; ring

theorem Gf_dE : HasDerivAt (fun E => Gf h α E) (-α * tB h α E - 2 * tA h α E) E := by
  rw [← Gf_int h hα hE]; exact (Gf_dE' h hα hE).2

/-- **`∂_E B = F`** -/
theorem Bf_dE : HasDerivAt (fun E => Bf h α E) (Fh h α E) E := by
  have h1 := ((hasDerivAt_id E).mul (tA_dE h hα.le hE)).add (Gf_dE h hα hE)
  refine h1.congr_deriv ?_
  rw [Fh_eq h hα.le hE]
  simp only [id]; ring

theorem Gf_nn : 0 ≤ Gf h α E := by
  refine intervalIntegral.integral_nonneg hα.le fun a ha => ?_
  exact mul_nonneg (mul_nonneg two_pos.le (mul_nonneg ha.1 (by linarith [ha.2]))) (tW_nn h ha.1 hE)

theorem Bf_nn : 0 ≤ Bf h α E := add_nonneg (mul_nonneg hE.le (tA_nn h hα.le hE)) (Gf_nn h hα hE)

end

section
variable {α : ℝ} (hα : 0 < α)
include hα

theorem Bf_mono : MonotoneOn (fun E => Bf h α E) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun E hE => (Bf_dE h hα hE).continuousAt.continuousWithinAt) (fun E hE => ?_) fun E hE => ?_
  · rw [interior_Ioi] at hE
    exact (Bf_dE h hα hE).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hE
    rw [(Bf_dE h hα hE).deriv]
    exact Fh_nn h hα.le hE

/-- `B(α, E) = α² E tr G₀VG₀VG₀ + O(1/E)` -/
theorem Bf_high : ∃ C : ℝ, 0 ≤ C ∧ ∀ E, 1 ≤ E → |Bf h α E - α ^ 2 * (E * tU h 0 E)| ≤ C / E := by
  obtain ⟨C₁, hC₁, h1⟩ := tA_high h hα.le one_pos
  obtain ⟨C₂, hC₂, h2⟩ := tW_small h hα.le one_pos
  refine ⟨C₁ + 2 * (α * α) * C₂ * α, by positivity, fun E hE => ?_⟩
  have hE0 : 0 < E := by linarith
  have e1 : |E * (tA h α E - α ^ 2 * tU h 0 E)| ≤ C₁ / E := by
    rw [abs_mul, abs_of_pos hE0]
    calc E * |tA h α E - α ^ 2 * tU h 0 E| ≤ E * (C₁ / E ^ 2) :=
          mul_le_mul_of_nonneg_left (h1 α E hα.le le_rfl hE) hE0.le
      _ = C₁ / E := by field_simp
  have e2 : |Gf h α E| ≤ 2 * (α * α) * (C₂ / E) * |α - 0| := by
    refine norm_integral_le_of_norm_le_const fun a ha => wgt_le hα ha ?_
    rw [uIoc_of_le hα.le] at ha
    exact h2 a E ha.1.le ha.2 hE
  rw [sub_zero, abs_of_pos hα] at e2
  calc |Bf h α E - α ^ 2 * (E * tU h 0 E)|
      = |E * (tA h α E - α ^ 2 * tU h 0 E) + Gf h α E| := by rw [Bf]; congr 1; ring
    _ ≤ C₁ / E + 2 * (α * α) * (C₂ / E) * α := (abs_add_le _ _).trans (add_le_add e1 e2)
    _ = _ := by ring

theorem Bf_lim0 : Tendsto (fun E => Bf h α E - α ^ 2 * (E * tU h 0 E)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := Bf_high h hα
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun E => C / E) atTop _)
  filter_upwards [eventually_ge_atTop 1] with E hE using h1 E hE

end

/-- **The constant `c = lim E tr G₀VG₀VG₀`** -/
theorem exists_c {K : ℝ} (hK : ∀ E, 0 < E → E * tU h 0 E ≤ K) :
    ∃ c : ℝ, c ≤ K ∧ ∀ α, 0 < α → Tendsto (fun E => Bf h α E) atTop (𝓝 (α ^ 2 * c)) := by
  -- `B(1, ·)` is monotone and bounded
  have m1 : Monotone fun E => Bf h 1 (max E 1) := fun x y hxy =>
    Bf_mono h one_pos (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hxy)
  obtain ⟨C, hC, h1⟩ := Bf_high h one_pos
  have b1 : BddAbove (range fun E => Bf h 1 (max E 1)) := by
    refine ⟨K + C, ?_⟩
    rintro _ ⟨E, rfl⟩
    have h2 : (1 : ℝ) ≤ max E 1 := le_max_right _ _
    have h3 := (abs_le.mp (h1 _ h2)).2
    have h4 := hK (max E 1) (by linarith)
    have h5 : C / max E 1 ≤ C := div_le_self hC h2
    simp only
    linarith
  have t1 := tendsto_atTop_ciSup m1 b1
  set c := ⨆ E, Bf h 1 (max E 1)
  have t2 : Tendsto (fun E => Bf h 1 E) atTop (𝓝 c) := by
    refine t1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with E hE
    rw [max_eq_left hE]
  have t3 : Tendsto (fun E => E * tU h 0 E) atTop (𝓝 c) := by
    have := t2.sub (Bf_lim0 h one_pos)
    simpa using this
  refine ⟨c, ?_, fun α hα => ?_⟩
  · refine le_of_tendsto t3 ?_
    filter_upwards [eventually_gt_atTop 0] with E hE using hK E hE
  · have := (Bf_lim0 h hα).add (t3.const_mul (α ^ 2))
    simpa using this

section
variable {c : ℝ} (hc : ∀ α, 0 < α → Tendsto (fun E => Bf h α E) atTop (𝓝 (α ^ 2 * c)))
include hc

/-- **The formula for `R`**: `F` is integrable, and `B(α, E) → α² c - R(α)` for `E → 0` -/
theorem Rf_formula {α : ℝ} (hα : 0 < α) : IntegrableOn (Fh h α) (Ioi 0) ∧ Rf h α ≤ α ^ 2 * c ∧
    Tendsto (fun E => Bf h α E) (𝓝[>] 0) (𝓝 (α ^ 2 * c - Rf h α)) ∧
    ∀ E, 0 < E → Bf h α E ≤ α ^ 2 * c := by
  have m := Bf_mono h hα
  have b : BddBelow ((fun E => Bf h α E) '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    exact Bf_nn h hα hE
  have t0 : Tendsto (fun E => Bf h α E) (𝓝[>] 0) (𝓝 (sInf ((fun E => Bf h α E) '' Ioi 0))) :=
    m.tendsto_nhdsGT b
  set L := sInf ((fun E => Bf h α E) '' Ioi 0)
  have hL : 0 ≤ L := by
    refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨E, hE, rfl⟩
    exact Bf_nn h hα hE
  let g : ℝ → ℝ := Function.update (fun E => Bf h α E) 0 L
  have hg : ∀ E, 0 < E → g E = Bf h α E := fun E hE => Function.update_of_ne hE.ne' _ _
  have g1 : ContinuousWithinAt g (Ici 0) 0 := by
    have : g = Function.update (fun E => Bf h α E) 0 L := rfl
    rw [this, continuousWithinAt_update_same, Ici_sdiff_left]
    exact t0
  have g2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (Fh h α x) x := fun x hx => by
    refine (Bf_dE h hα hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using hg y hy
  have g3 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Fh h α x := fun x hx => Fh_nn h hα.le hx
  have g4 : Tendsto g atTop (𝓝 (α ^ 2 * c)) := by
    refine (hc α hα).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy using (hg y hy).symm
  have g5 : Rf h α = α ^ 2 * c - L := by
    have := integral_Ioi_of_hasDerivAt_of_nonneg g1 g2 g3 g4
    rw [Rf, this]
    simp [g]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg g1 g2 g3 g4, by linarith, ?_, fun E hE => ?_⟩
  · rw [g5, sub_sub_cancel]; exact t0
  · refine ge_of_tendsto (hc α hα) ?_
    filter_upwards [eventually_ge_atTop E] with y hy
    exact m hE (mem_Ioi.mpr (lt_of_lt_of_le hE hy)) hy

end

end

end BeatLieb.D4.Nd
