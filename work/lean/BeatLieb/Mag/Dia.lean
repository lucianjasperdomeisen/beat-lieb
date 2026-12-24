module

public import BeatLieb.Mag.Fd
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The diamagnetic inequality for the resolvents

If `|f| ≤ Re h` almost everywhere, then `|Rm^A f| ≤ Re Rm^0 h` almost everywhere.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory
open scoped ContDiff InnerProduct ENNReal

noncomputable section

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ### Integrals and inner products -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f g h : Rd d → W}

theorem int_inner (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => (⟪f x, g x⟫).re) volume := by
  have h1 := (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).re
  refine h1.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h2 h3
  rw [h2, h3]; rfl

theorem re_inner_toLp (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (⟪hf.toLp f, hg.toLp g⟫).re = ∫ x, (⟪f x, g x⟫).re := by
  rw [L2.inner_def]
  have h1 := integral_re (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g))
  refine h1.symm.trans (integral_congr_ae ?_)
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h2 h3
  rw [h2, h3]; rfl

theorem norm_sq_toLp (hf : MemLp f 2 volume) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← re_self, re_inner_toLp hf hf]
  simp_rw [re_self]

theorem int_sq (hf : MemLp f 2 volume) : Integrable (fun x => ‖f x‖ ^ 2) volume :=
  (int_inner hf hf).congr (Eventually.of_forall fun _ => re_self _)

end

theorem norm_toLp_le {W W₁ W₂ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂]
    {f : Rd d → W} {g : Rd d → W₁} {h : Rd d → W₂}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) {M : ℝ} (hM : 0 ≤ M)
    (H : ∀ x, ‖f x‖ ^ 2 ≤ 2 * M ^ 2 * (‖g x‖ ^ 2 + ‖h x‖ ^ 2)) :
    ‖hf.toLp f‖ ≤ 2 * M * (‖hg.toLp g‖ + ‖hh.toLp h‖) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : ‖hf.toLp f‖ ^ 2 ≤ 2 * M ^ 2 * (‖hg.toLp g‖ ^ 2 + ‖hh.toLp h‖ ^ 2) := by
    rw [norm_sq_toLp, norm_sq_toLp, norm_sq_toLp, ← integral_add (int_sq hg) (int_sq hh),
      ← integral_const_mul]
    exact integral_mono (int_sq hf) (((int_sq hg).add (int_sq hh)).const_mul _) H
  refine h1.trans ?_
  have h2 : 0 ≤ M ^ 2 * (‖hg.toLp g‖ * ‖hh.toLp h‖) := by positivity
  have h3 : 0 ≤ M ^ 2 * (‖hg.toLp g‖ ^ 2 + ‖hh.toLp h‖ ^ 2) := by positivity
  nlinarith

/-! ### The estimate for test functions -/

section
variable {ε E : ℝ} {b : Rd d → ℝ} {u : Rd d → F} {g : Rd d → ℂ} {A : Fin d → Rd d → F →L[ℂ] F}

theorem norm_pe_le (hε : 0 < ε) (x : Rd d) : ‖pe ε u g x‖ ≤ fe ε u g x := by
  have hq := qe_pos hε u x
  rw [pe, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (fe_nonneg x) hq.le), div_mul_eq_mul_div, div_le_iff₀ hq]
  exact mul_le_mul_of_nonneg_left (norm_le_qe u x) (fe_nonneg x)

/-- `φ` as a complex function -/
theorem Ts.fc (hε : 0 < ε) (hu : Ts u) (hg : Ts g) : Ts fun x => ((Mag.fe ε u g x : ℝ) : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp (hu.fe hε hg).sm, (hu.fe hε hg).cs.comp_left Complex.ofReal_zero⟩

theorem Ts.fw (hε : 0 < ε) (hu : Ts u) (hg : Ts g) : Ts fun x => Mag.fe ε u g x * Mag.we ε u g x :=
  ⟨(hu.fe hε hg).sm.mul (hu.we hε hg).sm, (hu.fe hε hg).cs.mul_right⟩

variable [CompleteSpace F]

theorem int_fw (hE : 0 < E) (hε : 0 < ε) (hb : Continuous b) (hA : Fl A) (hu : Ts u) (hg : Ts g)
    (f : Lp F 2 (volume : Measure (Rd d))) (h : Lp ℂ 2 (volume : Measure (Rd d)))
    (hfh : ∀ᵐ x, ‖f x‖ ≤ (h x).re) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t, 0 ≤ deriv smoothTransition t ∧ deriv smoothTransition t ≤ L)
    (hL' : ∀ t, smoothTransition t ≤ L * |t|) :
    E * ∫ x, fe ε u g x * we ε u g x ≤ 2 * (L + 2 / ε) * (‖Jv E hb hA hu‖ + ‖Jv E hb (A := Z0 d) fl_zero hg‖)
      * (‖Jv E hb hA hu - Zm E b A f‖ + ‖Jv E hb (A := Z0 d) fl_zero hg - Zm E b (Z0 d) h‖) := by
  have hM : 0 ≤ L + 2 / ε := by positivity
  set Jp := Jv E hb hA (hu.pe hε hg) with hJp
  set Jf := Jv E hb (A := Z0 d) fl_zero (hu.fc hε hg) with hJf
  -- the bounds for the norms
  have h1 : ‖Jp‖ ≤ 2 * (L + 2 / ε) * (‖Jv E hb hA hu‖ + ‖Jv E hb (A := Z0 d) fl_zero hg‖) :=
    norm_toLp_le _ _ _ hM fun x => norm_le_of_comp fun k => jt_pe_le hε hu hg hA.sa hL0 hL x k
  have h2 : ‖Jf‖ ≤ 2 * (L + 2 / ε) * (‖Jv E hb hA hu‖ + ‖Jv E hb (A := Z0 d) fl_zero hg‖) :=
    norm_toLp_le _ _ _ hM fun x => norm_le_of_comp fun k => jt_fe_le hε hu hg hA.sa hL0 hL hL' x k
  -- the pointwise inequality
  have h3 : E * ∫ x, fe ε u g x * we ε u g x
      ≤ (⟪Jp, Jv E hb hA hu⟫).re - (⟪Jf, Jv E hb (A := Z0 d) fl_zero hg⟫).re := by
    have m1 := memLp_jt E hb hA (hu.pe hε hg)
    have m2 := memLp_jt E hb hA hu
    have m3 := memLp_jt E hb (A := Z0 d) fl_zero (hu.fc hε hg)
    have m4 := memLp_jt E hb (A := Z0 d) fl_zero hg
    have e1 : (⟪Jp, Jv E hb hA hu⟫).re = _ := re_inner_toLp m1 m2
    have e2 : (⟪Jf, Jv E hb (A := Z0 d) fl_zero hg⟫).re = _ := re_inner_toLp m3 m4
    rw [e1, e2, ← integral_sub (int_inner m1 m2) (int_inner m3 m4), ← integral_const_mul]
    refine integral_mono ?_ ((int_inner m1 m2).sub (int_inner m3 m4)) fun x =>
      ineq_pt hE.le hε hu hg hA.sa x
    exact (memLp_one_iff_integrable.1 ((hu.fw hε hg).memLp 1)).const_mul E
  -- the right sides
  have h4 : (⟪Jp, Zm E b A f⟫).re ≤ (⟪Jf, Zm E b (Z0 d) h⟫).re := by
    rw [weak_eq E (Jv_mem E hb hA _), weak_eq E (Jv_mem E hb (A := Z0 d) fl_zero _), cn_Jv, cn_Jv, re_smul1, re_smul1]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg E)
    have mf := Lp.memLp f
    have mh := Lp.memLp h
    have e1 := re_inner_toLp ((hu.pe hε hg).memLp 2) mf
    have e2 := re_inner_toLp ((hu.fc hε hg).memLp 2) mh
    rw [Lp.toLp_coeFn] at e1 e2
    rw [e1, e2]
    refine integral_mono_ae (int_inner ((hu.pe hε hg).memLp 2) mf)
      (int_inner ((hu.fc hε hg).memLp 2) mh) ?_
    filter_upwards [hfh] with x hx
    rw [re_ofReal]
    calc (⟪pe ε u g x, f x⟫).re ≤ ‖pe ε u g x‖ * ‖f x‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ fe ε u g x * (h x).re :=
          mul_le_mul (norm_pe_le hε x) hx (norm_nonneg _) (fe_nonneg x)
  have h5 : (⟪Jp, Jv E hb hA hu⟫).re - (⟪Jp, Zm E b A f⟫).re ≤ ‖Jp‖ * ‖Jv E hb hA hu - Zm E b A f‖ := by
    rw [← Complex.sub_re, ← inner_sub_right]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h6 : (⟪Jf, Zm E b (Z0 d) h⟫).re - (⟪Jf, Jv E hb (A := Z0 d) fl_zero hg⟫).re
      ≤ ‖Jf‖ * ‖Jv E hb (A := Z0 d) fl_zero hg - Zm E b (Z0 d) h‖ := by
    rw [← Complex.sub_re, ← inner_sub_right, norm_sub_rev]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h7 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Jv E hb hA hu - Zm E b A f))
  have h8 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (Jv E hb (A := Z0 d) fl_zero hg - Zm E b (Z0 d) h))
  rw [mul_add]
  linarith

/-- the jets of test functions approximate `Zm f` -/
theorem exists_app (E : ℝ) (hb : Continuous b) (hA : Fl A) (f : Lp F 2 (volume : Measure (Rd d))) :
    ∃ u : ℕ → Rd d → F, ∃ hu : ∀ n, Ts (u n),
      Tendsto (fun n => Jv E hb hA (hu n)) atTop (𝓝 (Zm E b A f)) := by
  have h1 : Zm E b A f ∈ (Jm E b A).topologicalClosure := Submodule.starProjection_apply_mem _ _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h1
  obtain ⟨Z, hZ, hl⟩ := mem_closure_iff_seq_limit.1 h1
  choose u hu hZu using hZ
  refine ⟨u, hu, hl.congr fun n => Lp.ext ((hZu n).trans (Jv_ae E hb hA (hu n)).symm)⟩

end

theorem exists_sub {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f : ℕ → Lp V 2 (volume : Measure (Rd d))} {f₀ : Lp V 2 (volume : Measure (Rd d))}
    (hf : Tendsto f atTop (𝓝 f₀)) {g : ℕ → Lp W 2 (volume : Measure (Rd d))}
    {g₀ : Lp W 2 (volume : Measure (Rd d))} (hg : Tendsto g atTop (𝓝 g₀)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ᵐ x, Tendsto (fun i => f (ns i) x) atTop (𝓝 (f₀ x))) ∧
      ∀ᵐ x, Tendsto (fun i => g (ns i) x) atTop (𝓝 (g₀ x)) := by
  obtain ⟨n1, h1, h2⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨n2, h3, h4⟩ := (tendstoInMeasure_of_tendsto_Lp (hg.comp h1.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨n1 ∘ n2, h1.comp h3, ?_, h4⟩
  filter_upwards [h2] with x hx using hx.comp h3.tendsto_atTop

/-- `p(w) w` as a function of the values -/
def Ph (ε : ℝ) (p : F × ℂ) : ℝ :=
  smoothTransition (√(‖p.1‖ ^ 2 + ε ^ 2) - ε - p.2.re) * (√(‖p.1‖ ^ 2 + ε ^ 2) - ε - p.2.re)

omit [InnerProductSpace ℂ F] in
theorem Ph_cont (ε : ℝ) : Continuous (Ph ε : F × ℂ → ℝ) := by
  have h1 : Continuous fun p : F × ℂ => √(‖p.1‖ ^ 2 + ε ^ 2) - ε - p.2.re := by fun_prop
  exact (smoothTransition.continuous.comp h1).mul h1

/-- **diamagnetic inequality** -/
theorem dia [CompleteSpace F] {E : ℝ} {b : Rd d → ℝ} {A : Fin d → Rd d → F →L[ℂ] F} (hE : 0 < E)
    (hb : Continuous b) (hA : Fl A) (f : Lp F 2 (volume : Measure (Rd d)))
    (h : Lp ℂ 2 (volume : Measure (Rd d))) (hfh : ∀ᵐ x, ‖f x‖ ≤ (h x).re) :
    ∀ᵐ x, ‖Rm E b A f x‖ ≤ (Rm E b (Z0 d) h x).re := by
  obtain ⟨L, hL0, hL, hL'⟩ := exists_L
  obtain ⟨u, hu, hul⟩ := exists_app E hb hA f
  obtain ⟨g, hg, hgl⟩ := exists_app E hb (A := Z0 d) fl_zero h
  have hs : 0 < √E := sqrt_pos.2 hE
  obtain ⟨ns, hns, hu1, hg1⟩ := exists_sub (((cn d F).continuous.tendsto _).comp hul)
    (((cn d ℂ).continuous.tendsto _).comp hgl)
  -- the limits
  set U : Rd d → F := fun x => (((√E)⁻¹ : ℝ) : ℂ) • cn d F (Zm E b A f) x with hU
  set G : Rd d → ℂ := fun x => (((√E)⁻¹ : ℝ) : ℂ) • cn d ℂ (Zm E b (Z0 d) h) x with hG
  have hc : (((√E)⁻¹ : ℝ) : ℂ) * ((√E : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one]
  have hu2 : ∀ᵐ x, Tendsto (fun i => u (ns i) x) atTop (𝓝 (U x)) := by
    have h1 : ∀ᵐ x, ∀ n, cn d F (Jv E hb hA (hu n)) x = ((√E : ℝ) : ℂ) • u n x := by
      refine ae_all_iff.2 fun n => ?_
      rw [cn_Jv]
      filter_upwards [((hu n).memLp 2).coeFn_toLp,
        Lp.coeFn_smul ((√E : ℝ) : ℂ) (((hu n).memLp 2).toLp (u n))] with x h2 h3
      rw [h3, Pi.smul_apply, h2]
    filter_upwards [hu1, h1] with x h2 h3
    have h4 := h2.const_smul (((√E)⁻¹ : ℝ) : ℂ)
    refine h4.congr fun i => ?_
    rw [Function.comp_apply, h3, smul_smul, hc, one_smul]
  have hg2 : ∀ᵐ x, Tendsto (fun i => g (ns i) x) atTop (𝓝 (G x)) := by
    have h1 : ∀ᵐ x, ∀ n, cn d ℂ (Jv E hb (A := Z0 d) fl_zero (hg n)) x = ((√E : ℝ) : ℂ) • g n x := by
      refine ae_all_iff.2 fun n => ?_
      rw [cn_Jv]
      filter_upwards [((hg n).memLp 2).coeFn_toLp,
        Lp.coeFn_smul ((√E : ℝ) : ℂ) (((hg n).memLp 2).toLp (g n))] with x h2 h3
      rw [h3, Pi.smul_apply, h2]
    filter_upwards [hg1, h1] with x h2 h3
    have h4 := h2.const_smul (((√E)⁻¹ : ℝ) : ℂ)
    refine h4.congr fun i => ?_
    rw [Function.comp_apply, h3, smul_smul, hc, one_smul]
  -- the case of a fixed `ε`
  have key : ∀ ε : ℝ, 0 < ε → ∀ᵐ x, ‖U x‖ ≤ (G x).re + ε := by
    intro ε hε
    set K := fun n => E⁻¹ * (2 * (L + 2 / ε) * (‖Jv E hb hA (hu n)‖ + ‖Jv E hb (A := Z0 d) fl_zero (hg n)‖)
      * (‖Jv E hb hA (hu n) - Zm E b A f‖ + ‖Jv E hb (A := Z0 d) fl_zero (hg n) - Zm E b (Z0 d) h‖)) with hK
    have h1 : ∀ n, ∫⁻ x, ENNReal.ofReal (Ph ε (u n x, g n x)) ≤ ENNReal.ofReal (K n) := fun n => by
      have h2 := int_fw hE hε hb hA (hu n) (hg n) f h hfh hL0 hL hL'
      have h3 : Integrable (fun x => fe ε (u n) (g n) x * we ε (u n) (g n) x) volume :=
        memLp_one_iff_integrable.1 (((hu n).fw hε (hg n)).memLp 1)
      have h4 := ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun x => fw_nonneg x)
      refine (le_of_eq h4.symm).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hK]
      calc _ = E⁻¹ * (E * ∫ x, fe ε (u n) (g n) x * we ε (u n) (g n) x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hE.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : Tendsto K atTop (𝓝 0) := by
      have h6 : Tendsto (fun n => ‖Jv E hb hA (hu n) - Zm E b A f‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hul
      have h7 : Tendsto (fun n => ‖Jv E hb (A := Z0 d) fl_zero (hg n) - Zm E b (Z0 d) h‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hgl
      have h8 := (((hul.norm.add hgl.norm).const_mul (2 * (L + 2 / ε))).mul (h6.add h7)).const_mul E⁻¹
      simpa using h8
    have h9 : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (Ph ε (u (ns i) x, g (ns i) x))) atTop (𝓝 0) := by
      have h10 := (ENNReal.tendsto_ofReal h5).comp hns.tendsto_atTop
      rw [ENNReal.ofReal_zero] at h10
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h10
        (fun _ => zero_le) fun i => h1 (ns i)
    have hm : ∀ i, Measurable fun x => ENNReal.ofReal (Ph ε (u (ns i) x, g (ns i) x)) := fun i =>
      (ENNReal.continuous_ofReal.comp
        ((Ph_cont ε).comp ((hu (ns i)).cont.prodMk (hg (ns i)).cont))).measurable
    have h11 := lintegral_liminf_le (μ := volume) (u := atTop) hm
    rw [h9.liminf_eq] at h11
    have h12 := (lintegral_eq_zero_iff (Measurable.liminf hm)).1 (le_antisymm h11 zero_le)
    filter_upwards [h12, hu2, hg2] with x h13 h14 h15
    have h16 := (ENNReal.tendsto_ofReal (((Ph_cont (F := F) ε).tendsto (U x, G x)).comp
      (h14.prodMk_nhds h15))).liminf_eq
    have h17 : ENNReal.ofReal (Ph ε (U x, G x)) = 0 := h16.symm.trans h13
    rw [ENNReal.ofReal_eq_zero] at h17
    have h18 : √(‖U x‖ ^ 2 + ε ^ 2) - ε - (G x).re ≤ 0 := by
      by_contra h19
      rw [not_le] at h19
      exact absurd h17 (not_le.2 (mul_pos (smoothTransition.pos_of_pos h19) h19))
    have h20 : ‖U x‖ ≤ √(‖U x‖ ^ 2 + ε ^ 2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
    linarith
  -- `ε → 0`
  have h1 : ∀ᵐ x, ∀ k : ℕ, ‖U x‖ ≤ (G x).re + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => key _ (by positivity)
  have h2 : (((√E)⁻¹ : ℝ) : ℂ) * (((√E)⁻¹ : ℝ) : ℂ) = ((E⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, mul_self_sqrt hE.le]
  filter_upwards [h1, Lp.coeFn_smul ((E⁻¹ : ℝ) : ℂ) (cn d F (Zm E b A f)),
    Lp.coeFn_smul ((E⁻¹ : ℝ) : ℂ) (cn d ℂ (Zm E b (Z0 d) h))] with x h3 h4 h5
  have h6 : ‖U x‖ ≤ (G x).re := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (h3 k).trans (by linarith)
  have h7 : Rm E b A f x = (((√E)⁻¹ : ℝ) : ℂ) • U x := by
    refine h4.trans ?_
    rw [Pi.smul_apply, hU, smul_smul, h2]
  have h8 : Rm E b (Z0 d) h x = (((√E)⁻¹ : ℝ) : ℂ) * G x := by
    refine h5.trans ?_
    rw [Pi.smul_apply, hG]
    simp only [smul_eq_mul]
    rw [← mul_assoc, h2]
  rw [h7, h8, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left h6 (inv_pos.2 hs).le

end

end BeatLieb.Mag
