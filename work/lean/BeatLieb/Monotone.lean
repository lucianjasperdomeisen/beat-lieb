module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# From Lemmas 2 and 3 to monotonicity (Step 21)

Only calculus. `D(a,e)`, `D'(a,e) = ∂D/∂a`, `S(a,e)` with `∂S/∂e = -D'`, and `f` are functions of the
coupling `a > 0` and the energy `e > 0`. The result: `S₀(a)/√a` is nondecreasing, where
`S₀(a) = lim_{e→0} S(a,e)`.
-/

@[expose] public section

namespace BeatLieb

open Set Filter Topology MeasureTheory Real

noncomputable section

structure EnergyData where
  D : ℝ → ℝ → ℝ
  Dp : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  f : ℝ → ℝ → ℝ
  K : ℝ
  D_nonneg : ∀ {a e}, 0 < a → 0 < e → 0 ≤ D a e
  D_cont : ∀ {a e}, 0 < a → 0 < e → ContinuousAt (D a) e
  Dp_cont : ∀ {a e}, 0 < a → 0 < e → ContinuousAt (Dp a) e
  Dp_nonneg : ∀ {a e}, 0 < a → 0 < e → 0 ≤ Dp a e
  Dp_mono : ∀ {a b e}, 0 < a → a ≤ b → 0 < e → Dp a e ≤ Dp b e
  D_conv : ∀ {a b e}, 0 < a → 0 < b → 0 < e → (b - a) * Dp a e ≤ D b e - D a e
  D_le : ∀ {a e}, 0 < a → 0 < e → D a e ≤ a * Dp a e
  Dp_le : ∀ {a e}, 0 < a → 0 < e → Dp a e ≤ K * e ^ (-(1 / 2) : ℝ)
  S_der : ∀ {a e}, 0 < a → 0 < e → HasDerivAt (S a) (-Dp a e) e
  S_lim : ∀ {a}, 0 < a → Tendsto (S a) atTop (𝓝 0)
  S_lip : ∀ {a b e}, 0 < a → a ≤ b → 0 < e → S b e ≤ b / a * S a e
  ray_der : ∀ {E t}, 0 < E → 0 < t →
    HasDerivAt (fun t => D t (t * E)) ((D t (t * E) + f t (t * E)) / (2 * t)) t
  ray_mono : ∀ {E}, 0 < E → MonotoneOn (fun t => t * f t (t * E)) (Ioi 0)

namespace EnergyData

variable (A : EnergyData)

/-- `S₀(a) = ∫₀^∞ D'(a,e) de` -/
def S0 (a : ℝ) : ℝ := ∫ e in Ioi 0, A.Dp a e
/-- `L(a) = ∫₀^∞ D(a,e) de` -/
def L (a : ℝ) : ℝ := ∫ e in Ioi 0, A.D a e

variable {a b : ℝ}

theorem Dp_integrable (ha : 0 < a) : IntegrableOn (A.Dp a) (Ioi 0) := by
  have hm : ∀ s : Set ℝ, s ⊆ Ioi 0 → MeasurableSet s →
      AEStronglyMeasurable (A.Dp a) (volume.restrict s) := fun s hs hms =>
    ContinuousOn.aestronglyMeasurable
      (fun e he => (A.Dp_cont ha (hs he)).continuousWithinAt) hms
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun e : ℝ => A.K * e ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -(1 / 2)) (by norm_num))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    refine Integrable.mono' h1 (hm _ Ioc_subset_Ioi_self measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun e he => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (A.Dp_nonneg ha he.1)]
    exact A.Dp_le ha he.1
  · have h1 := integrableOn_Ioi_deriv_of_nonpos' (a := 1) (g := A.S a) (g' := fun e => -A.Dp a e)
      (fun x hx => A.S_der ha (lt_of_lt_of_le one_pos hx))
      (fun x hx => neg_nonpos.mpr (A.Dp_nonneg ha (lt_trans one_pos hx))) (A.S_lim ha)
    simpa using h1.neg

theorem S_eq (ha : 0 < a) {e : ℝ} (he : 0 < e) : A.S a e = ∫ x in Ioi e, A.Dp a x := by
  have h1 := integral_Ioi_of_hasDerivAt_of_nonpos' (a := e) (g := A.S a)
    (g' := fun e => -A.Dp a e) (fun x hx => A.S_der ha (lt_of_lt_of_le he hx))
    (fun x hx => neg_nonpos.mpr (A.Dp_nonneg ha (lt_trans he hx))) (A.S_lim ha)
  rw [integral_neg] at h1
  linarith

theorem tendsto_S (ha : 0 < a) : Tendsto (A.S a) (𝓝[>] 0) (𝓝 (A.S0 a)) := by
  have hi := A.Dp_integrable ha
  have h1 : ∀ e : ℝ, 0 < e → A.S0 a - A.S a e = ∫ x in Ioc 0 e, A.Dp a x := fun e he => by
    rw [A.S_eq ha he, S0, ← Ioc_union_Ioi_eq_Ioi he.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi he.le))]
    ring
  have h2 : Tendsto (fun e => ∫ x in (0 : ℝ)..e, A.Dp a x) (𝓝[>] 0) (𝓝 0) := by
    have h3 : IntervalIntegrable (A.Dp a) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hi.mono_set Ioc_subset_Ioi_self
    have h4 := intervalIntegral.continuousOn_primitive_interval' (μ := volume) h3
      (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    have h5 := (h4 0 left_mem_uIcc).tendsto
    rw [intervalIntegral.integral_same] at h5
    refine h5.mono_left ?_
    rw [uIcc_of_le zero_le_one]
    exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos)
  have h3 : Tendsto (fun e => A.S0 a - ∫ x in (0 : ℝ)..e, A.Dp a x) (𝓝[>] 0)
      (𝓝 (A.S0 a - 0)) := h2.const_sub _
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [intervalIntegral.integral_of_le (le_of_lt he), ← h1 e he]; ring

theorem S0_nonneg (ha : 0 < a) : 0 ≤ A.S0 a :=
  setIntegral_nonneg measurableSet_Ioi fun _ he => A.Dp_nonneg ha he

theorem S0_mono (ha : 0 < a) (hab : a ≤ b) : A.S0 a ≤ A.S0 b :=
  setIntegral_mono_on (A.Dp_integrable ha) (A.Dp_integrable (ha.trans_le hab)) measurableSet_Ioi
    fun _ he => A.Dp_mono ha hab he

theorem S0_lip (ha : 0 < a) (hab : a ≤ b) : A.S0 b ≤ b / a * A.S0 a :=
  le_of_tendsto_of_tendsto (A.tendsto_S (ha.trans_le hab)) ((A.tendsto_S ha).const_mul _)
    (by filter_upwards [self_mem_nhdsWithin] with e he using A.S_lip ha hab he)

theorem D_integrable (ha : 0 < a) : IntegrableOn (A.D a) (Ioi 0) := by
  refine Integrable.mono' ((A.Dp_integrable ha).const_mul a) (ContinuousOn.aestronglyMeasurable
    (fun e he => (A.D_cont ha he).continuousWithinAt) measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun e he => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (A.D_nonneg ha he)]
  exact A.D_le ha he

theorem L_sub (ha : 0 < a) (hb : 0 < b) : (b - a) * A.S0 a ≤ A.L b - A.L a := by
  rw [S0, ← integral_const_mul, L, L, ← integral_sub (A.D_integrable hb) (A.D_integrable ha)]
  exact setIntegral_mono_on ((A.Dp_integrable ha).const_mul _)
    ((A.D_integrable hb).sub (A.D_integrable ha)) measurableSet_Ioi fun _ he => A.D_conv ha hb he

theorem S0_cont (ha : 0 < a) : ContinuousAt A.S0 a := by
  have h1 : Tendsto (fun b => max (b / a) (a / b) * A.S0 a) (𝓝 a) (𝓝 (A.S0 a)) := by
    have : ContinuousAt (fun b => max (b / a) (a / b) * A.S0 a) a :=
      ((continuousAt_id.div_const a).max (continuousAt_const.div continuousAt_id ha.ne')).mul_const _
    simpa [ContinuousAt, ha.ne'] using this
  have h2 : Tendsto (fun b => min (b / a) (a / b) * A.S0 a) (𝓝 a) (𝓝 (A.S0 a)) := by
    have : ContinuousAt (fun b => min (b / a) (a / b) * A.S0 a) a :=
      ((continuousAt_id.div_const a).min (continuousAt_const.div continuousAt_id ha.ne')).mul_const _
    simpa [ContinuousAt, ha.ne'] using this
  have h0 := A.S0_nonneg ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [lt_mem_nhds ha] with b hb
    rcases le_total a b with h | h
    · refine le_trans ?_ (A.S0_mono ha h)
      have : min (b / a) (a / b) ≤ 1 := (min_le_right _ _).trans ((div_le_one hb).mpr h)
      nlinarith
    · have h3 := A.S0_lip hb h
      have h4 : b / a * A.S0 a ≤ A.S0 b := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ha]
        rw [div_mul_eq_mul_div, le_div_iff₀ hb] at h3
        linarith
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h0).trans h4
  · filter_upwards [lt_mem_nhds ha] with b hb
    rcases le_total a b with h | h
    · exact (A.S0_lip ha h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · refine (A.S0_mono hb h).trans ?_
      have : 1 ≤ max (b / a) (a / b) := le_max_of_le_right ((one_le_div hb).mpr h)
      nlinarith

theorem hasDerivAt_L (ha : 0 < a) : HasDerivAt A.L (A.S0 a) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun b => min (A.S0 a) (A.S0 b)) (𝓝[≠] a) (𝓝 (A.S0 a)) := by
    have : ContinuousAt (fun b => min (A.S0 a) (A.S0 b)) a := continuousAt_const.min (A.S0_cont ha)
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun b => max (A.S0 a) (A.S0 b)) (𝓝[≠] a) (𝓝 (A.S0 a)) := by
    have : ContinuousAt (fun b => max (A.S0 a) (A.S0 b)) a := continuousAt_const.max (A.S0_cont ha)
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  all_goals
    filter_upwards [(lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with b hb hne
    have h3 := A.L_sub ha hb
    have h4 := A.L_sub hb ha
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with h | h
  · refine (min_le_right _ _).trans ?_
    rw [le_div_iff_of_neg (by linarith)]; linarith
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ (by linarith)]; linarith
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_iff_of_neg (by linarith)]; linarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [div_le_iff₀ (by linarith)]; linarith

/-! ### Convexity in `μ`, where the coupling is `λ = μ^(-2/3)` -/

/-- `λ = μ^(-2/3)` -/
def lam (μ : ℝ) : ℝ := μ ^ (-(2 / 3) : ℝ)

theorem lam_pos {μ : ℝ} (hμ : 0 < μ) : 0 < lam μ := rpow_pos_of_pos hμ _

theorem lam_anti {μ ν : ℝ} (hμ : 0 < μ) (h : μ ≤ ν) : lam ν ≤ lam μ :=
  rpow_le_rpow_of_nonpos hμ h (by norm_num)

theorem lam_inv {a : ℝ} (ha : 0 < a) : lam (a ^ (-(3 / 2) : ℝ)) = a := by
  rw [lam, ← rpow_mul ha.le]; norm_num

theorem hasDerivAt_lam {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt lam (-(2 / 3) * μ ^ (-(2 / 3) - 1 : ℝ)) μ :=
  Real.hasDerivAt_rpow_const (Or.inl hμ.ne')

/-- `λ^(-1/2) D(λ, λE)` as a function of `μ` -/
def sig (E μ : ℝ) : ℝ := μ ^ (1 / 3 : ℝ) * A.D (lam μ) (lam μ * E)

theorem hasDerivAt_sig {E μ : ℝ} (hE : 0 < E) (hμ : 0 < μ) :
    HasDerivAt (A.sig E) (-(1 / 3) * (lam μ * A.f (lam μ) (lam μ * E))) μ := by
  have hl := lam_pos hμ
  have h1 : HasDerivAt (fun x : ℝ => x ^ (1 / 3 : ℝ)) (1 / 3 * μ ^ (1 / 3 - 1 : ℝ)) μ :=
    Real.hasDerivAt_rpow_const (Or.inl hμ.ne')
  have h2 : HasDerivAt (fun x => A.D (lam x) (lam x * E)) _ μ :=
    (A.ray_der hE hl).comp μ (hasDerivAt_lam hμ)
  refine (h1.mul h2).congr_deriv ?_
  have e1 : μ ^ (1 / 3 - 1 : ℝ) = lam μ := by rw [lam]; norm_num
  have e2 : μ ^ (1 / 3 : ℝ) * μ ^ (-(2 / 3) - 1 : ℝ) = lam μ * lam μ := by
    rw [lam, ← rpow_add hμ, ← rpow_add hμ]; norm_num
  rw [e1]
  have e3 : μ ^ (1 / 3 : ℝ) * ((A.D (lam μ) (lam μ * E) + A.f (lam μ) (lam μ * E)) / (2 * lam μ)
      * (-(2 / 3) * μ ^ (-(2 / 3) - 1 : ℝ)))
      = (A.D (lam μ) (lam μ * E) + A.f (lam μ) (lam μ * E)) / (2 * lam μ) * (-(2 / 3))
        * (μ ^ (1 / 3 : ℝ) * μ ^ (-(2 / 3) - 1 : ℝ)) := by ring
  rw [e3, e2]
  field_simp
  ring

theorem convex_sig {E : ℝ} (hE : 0 < E) : ConvexOn ℝ (Ioi 0) (A.sig E) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun μ hμ => (A.hasDerivAt_sig hE hμ).continuousAt.continuousWithinAt) ?_ ?_
  · intro μ hμ
    rw [interior_Ioi] at hμ
    exact (A.hasDerivAt_sig hE hμ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro μ hμ ν hν h
    rw [(A.hasDerivAt_sig hE hμ).deriv, (A.hasDerivAt_sig hE hν).deriv]
    have h1 : lam ν * A.f (lam ν) (lam ν * E) ≤ lam μ * A.f (lam μ) (lam μ * E) :=
      A.ray_mono hE (mem_Ioi.mpr (lam_pos hν)) (mem_Ioi.mpr (lam_pos hμ)) (lam_anti hμ h)
    linarith

theorem sig_integrable {μ : ℝ} (hμ : 0 < μ) : IntegrableOn (fun E => A.sig E μ) (Ioi 0) := by
  have hl := lam_pos hμ
  refine Integrable.const_mul ?_ _
  have := (integrableOn_Ioi_comp_mul_left_iff (A.D (lam μ)) 0 hl).mpr
    (by rw [mul_zero]; exact A.D_integrable hl)
  exact this

theorem integral_sig {μ : ℝ} (hμ : 0 < μ) :
    ∫ E in Ioi 0, A.sig E μ = μ * A.L (lam μ) := by
  have hl := lam_pos hμ
  simp only [sig]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (A.D (lam μ)) 0 hl, mul_zero, smul_eq_mul,
    ← mul_assoc, ← L]
  congr 1
  rw [lam, ← rpow_neg hμ.le, ← rpow_add hμ]; norm_num

theorem convex_Psi : ConvexOn ℝ (Ioi 0) fun μ => μ * A.L (lam μ) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
  simp only
  have hz' : 0 < a • x + b • y := mem_Ioi.mp hz
  rw [← A.integral_sig (mem_Ioi.mp hx), ← A.integral_sig (mem_Ioi.mp hy),
    ← A.integral_sig (μ := a • x + b • y) hz', smul_eq_mul (a := a) (b := ∫ E in Ioi 0, A.sig E x),
    smul_eq_mul (a := b) (b := ∫ E in Ioi 0, A.sig E y), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((A.sig_integrable hx).const_mul a) ((A.sig_integrable hy).const_mul b)]
  exact setIntegral_mono_on (A.sig_integrable hz)
    (((A.sig_integrable hx).const_mul a).add ((A.sig_integrable hy).const_mul b))
    measurableSet_Ioi fun E hE => (A.convex_sig hE).2 hx hy ha hb hab

theorem hasDerivAt_Psi {μ : ℝ} (hμ : 0 < μ) : HasDerivAt (fun μ => μ * A.L (lam μ))
    (A.L (lam μ) - 2 / 3 * (lam μ * A.S0 (lam μ))) μ := by
  have h1 := (hasDerivAt_id μ).mul ((A.hasDerivAt_L (lam_pos hμ)).comp μ (hasDerivAt_lam hμ))
  refine h1.congr_deriv ?_
  have e : μ * μ ^ (-(2 / 3) - 1 : ℝ) = lam μ := by
    rw [lam]; nth_rewrite 1 [← rpow_one μ]; rw [← rpow_add hμ]; norm_num
  simp only [id, one_mul, Function.comp_apply]
  linear_combination (-(2 / 3) * A.S0 (lam μ)) * e

/-- `λS₀(λ) - (3/2)L(λ)` is nondecreasing. -/
theorem R_mono (ha : 0 < a) (hab : a ≤ b) :
    a * A.S0 a - 3 / 2 * A.L a ≤ b * A.S0 b - 3 / 2 * A.L b := by
  have hb := ha.trans_le hab
  have ha' : (0 : ℝ) < a ^ (-(3 / 2) : ℝ) := rpow_pos_of_pos ha _
  have hb' : (0 : ℝ) < b ^ (-(3 / 2) : ℝ) := rpow_pos_of_pos hb _
  have h := A.convex_Psi.monotoneOn_deriv
    (fun μ hμ => (A.hasDerivAt_Psi (mem_Ioi.mp hμ)).differentiableAt)
    (mem_Ioi.mpr hb') (mem_Ioi.mpr ha') (rpow_le_rpow_of_nonpos ha hab (by norm_num))
  rw [(A.hasDerivAt_Psi hb').deriv, (A.hasDerivAt_Psi ha').deriv, lam_inv ha, lam_inv hb] at h
  linarith

/-- **Step 21**: `S₀(a)/√a` is nondecreasing. -/
theorem S0_div_sqrt_mono : MonotoneOn (fun a => A.S0 a / √a) (Ioi 0) := by
  intro a ha b hb hab
  rw [mem_Ioi] at ha hb
  let W : ℝ → ℝ := fun t => a * A.S0 a + 3 / 2 * (A.L t - A.L a)
  have hW : ∀ t, 0 < t → HasDerivAt W (3 / 2 * A.S0 t) t := fun t ht =>
    (((A.hasDerivAt_L ht).sub_const _).const_mul _).const_add _
  have hW' : ∀ t, a ≤ t → W t ≤ t * A.S0 t := fun t ht => by
    have := A.R_mono ha ht
    simp only [W]; linarith
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => t ^ (-(3 / 2) : ℝ) * W t)
      (3 / 2 * t ^ (-(5 / 2) : ℝ) * (t * A.S0 t - W t)) t := fun t ht => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) (-(3 / 2) * t ^ (-(3 / 2) - 1 : ℝ)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    refine (h1.mul (hW t ht)).congr_deriv ?_
    have e1 : t ^ (-(3 / 2) - 1 : ℝ) = t ^ (-(5 / 2) : ℝ) := by norm_num
    have e2 : t ^ (-(3 / 2) : ℝ) = t ^ (-(5 / 2) : ℝ) * t := by
      nth_rewrite 3 [← rpow_one t]; rw [← rpow_add ht]; norm_num
    rw [e1, e2]; ring
  have hmono : MonotoneOn (fun t => t ^ (-(3 / 2) : ℝ) * W t) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t (ha.trans ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 := ha.trans ht.1
      rw [(hd t ht0).deriv]
      have := hW' t ht.1.le
      have h3 : 0 < t ^ (-(5 / 2) : ℝ) := rpow_pos_of_pos ht0 _
      exact mul_nonneg (by positivity) (by linarith)
  have h := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have key : ∀ t, 0 < t → t ^ (-(3 / 2) : ℝ) * (t * A.S0 t) = A.S0 t / √t := fun t ht => by
    have : t ^ (-(3 / 2) : ℝ) * t = (√t)⁻¹ := by
      rw [sqrt_eq_rpow, ← rpow_neg ht.le]
      nth_rewrite 2 [← rpow_one t]; rw [← rpow_add ht]; norm_num
    rw [← mul_assoc, this]; ring
  have hWa : W a = a * A.S0 a := by simp [W]
  simp only [hWa] at h
  rw [key a ha] at h
  have h4 : b ^ (-(3 / 2) : ℝ) * W b ≤ b ^ (-(3 / 2) : ℝ) * (b * A.S0 b) :=
    mul_le_mul_of_nonneg_left (hW' b hab) (rpow_nonneg hb.le _)
  rw [key b hb] at h4
  exact h.trans h4

end EnergyData

end

end BeatLieb
