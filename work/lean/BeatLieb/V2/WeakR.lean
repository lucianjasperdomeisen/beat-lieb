module

public import BeatLieb.V2.Weak

/-!
# The weak inequality for `R`
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology Set intervalIntegral

noncomputable section

theorem swap_c {F : ℝ → ℝ → ℝ} (hF : Continuous fun z : ℝ × ℝ => F z.1 z.2) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem cont_int {F : ℝ → ℝ → ℝ} (hF : Continuous fun z : ℝ × ℝ => F z.1 z.2) (a b : ℝ) :
    Continuous fun x => ∫ y in a..b, F x y :=
  continuous_parametric_intervalIntegral_of_continuous' (f := F) hF a b

theorem chi_nonneg {S s : ℝ} (hs : s ∈ Icc (-S) S) : 0 ≤ chi S 0 s := by
  rw [chi_zero]
  exact pow_nonneg (by nlinarith [hs.1, hs.2]) _

/-- truncated integrals converge -/
theorem trunc_lim {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hab : ∀ n, a n ≤ b n) (ha0 : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ x in (a n)..(b n), f x) atTop (𝓝 (∫ x in Ioi 0, f x)) := by
  have h1 : AECover (volume.restrict (Ioi (0 : ℝ))) atTop fun n => Ioc (a n) (b n) :=
    ((aecover_Ioi_of_Ioi ha0).inter (aecover_Iic hb)).superset (fun n => by
      rw [Ioi_inter_Iic]) fun n => measurableSet_Ioc
  refine (h1.integral_tendsto_of_countably_generated hf).congr fun n => ?_
  rw [integral_of_le (hab n), Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr fun x (hx : x ∈ Ioc (a n) (b n)) => mem_Ioi.mpr ((ha n).trans hx.1)]

theorem trunc_le {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (h0 : ∀ x, 0 < x → 0 ≤ f x) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : |∫ x in a..b, f x| ≤ ∫ x in Ioi 0, f x := by
  have h1 : Ioc a b ⊆ Ioi 0 := fun x hx => ha.trans hx.1
  rw [integral_of_le hab, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun x hx => h0 x (h1 hx))]
  exact setIntegral_mono_set hf ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h0 x hx)
    (Eventually.of_forall fun x hx => h1 hx)

/-- integration of a pointwise inequality over a box -/
theorem box {P : List ℤ} (hP : P.length ≤ 7) (hP0 : 0 < P.length) {g : ℕ → ℝ → ℝ → ℝ}
    {H H' : ℝ → ℝ → ℝ} (cg : ∀ k < P.length, Continuous fun z : ℝ × ℝ => g k z.1 z.2)
    (cH : Continuous fun z : ℝ × ℝ => H' z.1 z.2)
    (dg : ∀ k, k + 1 < P.length → ∀ s σ, HasDerivAt (fun s => g k s σ) (g (k + 1) s σ) s)
    (dH : ∀ s σ, HasDerivAt (fun σ => H s σ) (H' s σ) σ)
    (hm : ∀ s σ, H' s σ ≤ ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * g k s σ)
    {S : ℝ} (hS : 0 ≤ S) {M : ℝ} (hM : 0 ≤ M) :
    ∫ s in (-S)..S, chi S 0 s * (H s M - H s (-M))
      ≤ ∫ s in (-S)..S, psi P S s * ∫ σ in (-M)..M, g 0 s σ := by
  have c1 : Continuous fun z : ℝ × ℝ => psi P S z.1 * g 0 z.1 z.2 :=
    ((psi_cont P S).comp continuous_fst).mul (cg 0 hP0)
  have c2 : Continuous fun z : ℝ × ℝ => chi S 0 z.1 * H' z.1 z.2 :=
    ((chi_cont S 0).comp continuous_fst).mul cH
  have e1 : ∫ s in (-S)..S, psi P S s * ∫ σ in (-M)..M, g 0 s σ
      = ∫ σ in (-M)..M, ∫ s in (-S)..S, psi P S s * g 0 s σ := by
    rw [← swap_c c1]
    simp only [intervalIntegral.integral_const_mul]
  have e2 : ∫ s in (-S)..S, chi S 0 s * (H s M - H s (-M))
      = ∫ σ in (-M)..M, ∫ s in (-S)..S, chi S 0 s * H' s σ := by
    rw [← swap_c c2]
    simp only [intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    have h1 : Continuous fun σ => H' s σ := cH.comp (Continuous.prodMk_right s)
    change _ = _ * _
    rw [integral_eq_sub_of_hasDerivAt (fun σ _ => dH s σ) (h1.intervalIntegrable _ _)]
  rw [e1, e2]
  have i1 : Continuous fun σ => ∫ s in (-S)..S, chi S 0 s * H' s σ :=
    cont_int (F := fun σ s => chi S 0 s * H' s σ) (c2.comp continuous_swap) _ _
  have i2 : Continuous fun σ => ∫ s in (-S)..S, psi P S s * g 0 s σ :=
    cont_int (F := fun σ s => psi P S s * g 0 s σ) (c1.comp continuous_swap) _ _
  refine integral_mono_on (by linarith) (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _)
    fun σ _ => ?_
  have cs : ∀ k < P.length, Continuous fun s => g k s σ := fun k hk =>
    (cg k hk).comp (Continuous.prodMk_left σ)
  rw [← parts_sum S hP (g := fun k s => g k s σ) (fun k hk s => dg k hk s σ) cs (cs 0 hP0)]
  refine integral_mono_on (by linarith) ?_ ?_ fun s hs => ?_
  · exact (c2.comp (Continuous.prodMk_left σ)).intervalIntegrable _ _
  · exact ((chi_cont S 0).mul (continuous_finsetSum _ fun k hk =>
      (cs k (Finset.mem_range.mp hk)).const_mul _)).intervalIntegrable _ _
  · exact mul_le_mul_of_nonneg_left (hm s σ) (chi_nonneg hs)

section
variable {φ : E3 → ℂ} (h : RT φ)

/-- `R(α) = α S₀(α) - (3/2) L(α)` -/
def Rf (a : ℝ) : ℝ := a * h.en.S0 a - 3 / 2 * h.en.L a

theorem Rf_cont {a : ℝ} (ha : 0 < a) : ContinuousAt (Rf h) a :=
  (continuousAt_id.mul (h.en.S0_cont ha)).sub ((h.en.hasDerivAt_L ha).continuousAt.const_mul _)

theorem f_nn {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 ≤ h.en.f a x := h.op.f_nonneg ha.le hx

/-- the word combination `r` -/
theorem ev_r {δ : ℝ} (hδ : 0 ≤ δ) (s σ : ℝ) : ev (TT h δ s σ) [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])]
    = 1 / 2 * (h.en.f (exp s) (exp s * (exp σ + δ)) * (exp s * exp σ)) := by
  have h1 := Tw_link h (exp_pos s).le (e := exp s * (exp σ + δ)) (by positivity) (exp_pos (s + σ))
  have h2 : ev (TT h δ s σ) [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])]
      = TT h δ s σ 2 [(0, 1)] - TT h δ s σ 2 [(0, 0)] := by
    simp only [ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring
  rw [h2]
  refine h1.trans ?_
  rw [exp_add]
  change _ * h.en.f _ _ = _
  ring

/-- the integral over `σ` is a truncated integral of `f` -/
theorem int_r {δ : ℝ} (hδ : 0 ≤ δ) (s M : ℝ) :
    ∫ σ in (-M)..M, ev (TT h δ s σ) [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])]
      = 1 / 2 * ∫ x in (exp s * (exp (-M) + δ))..(exp s * (exp M + δ)), h.en.f (exp s) x := by
  simp only [ev_r h hδ]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have h1 : ∀ σ, HasDerivAt (fun σ => exp s * (exp σ + δ)) (exp s * exp σ) σ := fun σ =>
    ((Real.hasDerivAt_exp σ).add_const δ).const_mul _
  exact integral_comp_mul_deriv_of_deriv_nonneg (f := fun σ => exp s * (exp σ + δ))
    (f' := fun σ => exp s * exp σ) (g := h.en.f (exp s))
    (fun σ _ => (h1 σ).continuousAt.continuousWithinAt) (fun σ _ => h1 σ) fun σ _ => by positivity

variable {P : List ℤ} (C : Crt P)

omit h in
theorem _root_.BeatLieb.V2.Crt.main' {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) : Hf (omT T) C.hc
    ≤ ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * ev T (C.rs k) := C.main T hT

/-- the shifted combinations -/
def gs0 (δ s₀ : ℝ) (k : ℕ) (s σ : ℝ) : ℝ := ev (TT h δ (s₀ + s) σ) (C.rs k)

theorem gs0_cont {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) {k : ℕ} (hk : k < P.length) :
    Continuous fun z : ℝ × ℝ => gs0 h C δ s₀ k z.1 z.2 := by
  have hsh : Continuous fun z : ℝ × ℝ => (s₀ + z.1, z.2) := by fun_prop
  exact (ev_cont h hδ (C.rsv k hk)).comp hsh

theorem gs0_ds {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) {k : ℕ} (hk : k + 1 < P.length) (s σ : ℝ) :
    HasDerivAt (fun s => gs0 h C δ s₀ k s σ) (gs0 h C δ s₀ (k + 1) s σ) s := by
  have h2 := (ev_ds h hδ.le (C.rsv k (by omega)) (s₀ + s) σ).comp_const_add s₀ s
  rwa [C.step _ (TT_TF h hδ.le _ _) k hk] at h2

/-- the boundary combination -/
def Hs0 (δ s₀ s σ : ℝ) : ℝ := Hf (TT h δ (s₀ + s) σ) C.hc
/-- its derivative in `σ` -/
def Hs1 (δ s₀ s σ : ℝ) : ℝ := Hf (omT (TT h δ (s₀ + s) σ)) C.hc

theorem Hs1_cont {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) :
    Continuous fun z : ℝ × ℝ => Hs1 h C δ s₀ z.1 z.2 := by
  have hsh : Continuous fun z : ℝ × ℝ => (s₀ + z.1, z.2) := by fun_prop
  have h1 : Continuous fun z : ℝ × ℝ => Hf (omT (TT h δ z.1 z.2)) C.hc := Hf_om_cont h C.hcv hδ
  have h2 := h1.comp hsh
  exact h2

theorem Hs0_dσ {δ : ℝ} (hδ : 0 < δ) (s₀ s σ : ℝ) :
    HasDerivAt (fun σ => Hs0 h C δ s₀ s σ) (Hs1 h C δ s₀ s σ) σ :=
  Hf_dσ h C.hcv hδ.le (s₀ + s) σ

theorem Hs1_le {δ : ℝ} (hδ : 0 < δ) (s₀ s σ : ℝ) : Hs1 h C δ s₀ s σ
    ≤ ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gs0 h C δ s₀ k s σ :=
  Crt.main' C (TT_TF h hδ.le _ _)

/-- the inequality on a box, with boundary terms -/
theorem weak_box (hP : P.length ≤ 7) (hP0 : 0 < P.length) {δ : ℝ} (hδ : 0 < δ) {S : ℝ} (hS : 0 ≤ S)
    (s₀ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∫ s in (-S)..S, chi S 0 s * (Hs0 h C δ s₀ s M - Hs0 h C δ s₀ s (-M))
      ≤ ∫ s in (-S)..S, psi P S s * ∫ σ in (-M)..M, gs0 h C δ s₀ 0 s σ :=
  box hP hP0 (fun _ hk => gs0_cont h C hδ s₀ hk) (Hs1_cont h C hδ s₀)
    (fun _ hk s σ => gs0_ds h C hδ s₀ hk s σ) (Hs0_dσ h C hδ s₀) (Hs1_le h C hδ s₀) hS hM

/-- the boundary terms are small -/
theorem bdry {δ : ℝ} (hδ : 0 < δ) {S : ℝ} (hS : 0 ≤ S) (s₀ N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, N ≤ M ∧ 0 ≤ M ∧
      -ε ≤ ∫ s in (-S)..S, chi S 0 s * (Hs0 h C δ s₀ s M - Hs0 h C δ s₀ s (-M)) := by
  obtain ⟨C₁, hC₁, h1⟩ := Hf_low h C.hcv hδ (|s₀| + S)
  obtain ⟨C₂, hC₂, h2⟩ := Hf_high h C.hcv hδ (|s₀| + S)
  have h3 : Tendsto (fun M : ℝ => (S ^ 2) ^ 7 * (C₂ + C₁) * |S - -S| * exp (-(M / 2))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun M : ℝ => exp (-(M / 2))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
    simpa using h4.const_mul ((S ^ 2) ^ 7 * (C₂ + C₁) * |S - -S|)
  obtain ⟨M, hM1, hM2, hM3⟩ := ((h3.eventually (gt_mem_nhds hε)).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop 0))).exists
  refine ⟨M, hM2, hM3, ?_⟩
  have h5 : ‖∫ s in (-S)..S, chi S 0 s * (Hs0 h C δ s₀ s M - Hs0 h C δ s₀ s (-M))‖
      ≤ (S ^ 2) ^ 7 * ((C₂ + C₁) * exp (-(M / 2))) * |S - -S| := by
    refine norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le (by linarith)] at hs
    have hs' : |s| ≤ S := abs_le.mpr ⟨hs.1.le, hs.2⟩
    have h6 : |s₀ + s| ≤ |s₀| + S := (abs_add_le _ _).trans (by linarith)
    have h7 : |Hs0 h C δ s₀ s M| ≤ C₂ * exp (-(M / 2)) := h2 _ _ h6 hM3
    have h8 : |Hs0 h C δ s₀ s (-M)| ≤ C₁ * exp (-M) := h1 _ _ h6 (by linarith [abs_nonneg s₀])
    have h9 : exp (-M) ≤ exp (-(M / 2)) := exp_le_exp.mpr (by linarith)
    have h10 : chi S 0 s ≤ (S ^ 2) ^ 7 := by
      rw [chi_zero]
      have := sq_nonneg s
      have := sq_le_sq' hs.1.le hs.2
      exact pow_le_pow_left₀ (by linarith) (by linarith) 7
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (chi_nonneg ⟨hs.1.le, hs.2⟩)]
    refine mul_le_mul h10 ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left h9 hC₁
    linarith
  have h11 := neg_le_of_abs_le h5
  have h12 : (S ^ 2) ^ 7 * ((C₂ + C₁) * exp (-(M / 2))) * |S - -S|
      = (S ^ 2) ^ 7 * (C₂ + C₁) * |S - -S| * exp (-(M / 2)) := by ring
  rw [h12] at h11
  linarith

theorem gs0_int {δ : ℝ} (hδ : 0 ≤ δ) (s₀ s M : ℝ) : ∫ σ in (-M)..M, gs0 h C δ s₀ 0 s σ
    = 1 / 2 * ∫ x in (exp (s₀ + s) * (exp (-M) + δ))..(exp (s₀ + s) * (exp M + δ)),
        h.en.f (exp (s₀ + s)) x := by
  rw [← int_r h hδ]
  simp only [gs0, C.rs0]

include C in
/-- **the weak form of `p(θ) R ≥ 0`** -/
theorem weak (hP : P.length ≤ 7) (hP0 : 0 < P.length) {S : ℝ} (hS : 0 ≤ S) (s₀ : ℝ) :
    0 ≤ ∫ s in (-S)..S, psi P S s * Rf h (exp (s₀ + s)) := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose M hM1 hM0 hM2 using fun n : ℕ => bdry h C (hδ n) hS s₀ n (hδ n)
  have h1 : ∀ n : ℕ, -(1 / ((n : ℝ) + 1))
      ≤ ∫ s in (-S)..S, psi P S s * ∫ σ in (-M n)..(M n), gs0 h C (1 / ((n : ℝ) + 1)) s₀ 0 s σ :=
    fun n => (hM2 n).trans (weak_box h C hP hP0 (hδ n) hS s₀ (hM0 n))
  have lim0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    rwa [neg_zero] at h2
  have hMi : Tendsto M atTop atTop := tendsto_atTop_mono hM1 tendsto_natCast_atTop_atTop
  have hf : ∀ s, IntegrableOn (h.en.f (exp (s₀ + s))) (Ioi 0) := fun s => h.en.f_integrable (exp_pos _)
  have hab : ∀ (n : ℕ) s, exp (s₀ + s) * (exp (-M n) + 1 / ((n : ℝ) + 1))
      ≤ exp (s₀ + s) * (exp (M n) + 1 / ((n : ℝ) + 1)) := fun n s => by
    have : exp (-M n) ≤ exp (M n) := exp_le_exp.mpr (by linarith [hM0 n])
    gcongr
  have cR : Continuous fun s => Rf h (exp (s₀ + s)) := continuous_iff_continuousAt.mpr fun s =>
    ContinuousAt.comp (f := fun s => exp (s₀ + s)) (Rf_cont h (exp_pos _)) (by fun_prop)
  refine le_of_tendsto_of_tendsto' lim0 ?_ h1
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => |psi P S s| * Rf h (exp (s₀ + s))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
    exact (psi_cont P S).mul (cont_int (gs0_cont h C (hδ n) s₀ hP0) _ _)
  · refine Eventually.of_forall fun n => ae_of_all _ fun s _ => ?_
    rw [norm_mul, Real.norm_eq_abs, gs0_int h C (hδ n).le, Rf, h.en.R_eq (exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (trunc_le (hf s) (fun x hx => f_nn h (exp_pos _) hx)
      (by have := hδ n; positivity) (hab n s)) (by norm_num)
  · exact (((psi_cont P S).abs).mul cR).intervalIntegrable _ _
  · refine ae_of_all _ fun s _ => Tendsto.const_mul _ ?_
    simp only [gs0_int h C (hδ _).le, Rf, h.en.R_eq (exp_pos (s₀ + s))]
    refine Tendsto.const_mul _ (trunc_lim (hf s) (fun n => by have := hδ n; positivity)
      (fun n => hab n s) ?_ ?_)
    · have h2 : Tendsto (fun n : ℕ => exp (-M n)) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp hMi
      simpa using (h2.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (exp (s₀ + s))
    · refine Tendsto.const_mul_atTop (exp_pos _) ?_
      exact tendsto_atTop_mono (fun n => by
        have := hδ n; change exp (M n) ≤ _; linarith) (tendsto_exp_atTop.comp hMi)

end

end

end BeatLieb.V2
