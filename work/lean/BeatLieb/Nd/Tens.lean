module

public import BeatLieb.Nd.Spl
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Finite sums of products are dense

`dense_tn`: every test function on `ℝ^(m+k)` is a limit of finite sums of products `ρ(y) ψ(z)` of test
functions, together with all first derivatives, in `L²`.

Proof. Let `w` be orthogonal to all products. The partial mollification of `u` in the first `m`
variables is an integral of products, so `w` is orthogonal to it; then the mollifier is removed.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal Convolution

noncomputable section

variable {m k : ℕ}

/-- partial convolution in the first variables: `∫ a(y) b(x - (y,0)) dy` -/
def cv (a : Eu m → ℝ) (b : Eu (m + k) → ℝ) (x : Eu (m + k)) : ℝ := ∫ y, a y * b (x - jn y 0)

theorem sub_jn (x : Eu (m + k)) (y : Eu m) : x - jn (p1 x - y) 0 = jn y (p2 x) := by
  nth_rewrite 1 [← jn_p x]
  rw [← jn_sub, sub_sub_cancel]

theorem cv_eq (a : Eu m → ℝ) (b : Eu (m + k) → ℝ) (x : Eu (m + k)) :
    cv a b x = ∫ y, a (p1 x - y) * b (jn y (p2 x)) := by
  rw [cv, ← integral_sub_left_eq_self (fun y => a y * b (x - jn y 0)) volume (p1 x)]
  simp only [sub_jn]

/-- the derivative can be moved from one factor to the other -/
theorem cv_pdv {a : Eu m → ℝ} {b : Eu (m + k) → ℝ} (ha : TF a) (hb : TF b) (i : Fin m)
    (x : Eu (m + k)) : cv (pdv i a) b x = cv a (pdv (Fin.castAdd k i) b) x := by
  let c : Eu m → ℝ := fun y => b (jn y (p2 x))
  have hc : TF c := hb.sl_l (p2 x)
  let g : Eu m → ℝ := fun y => c (p1 x - y)
  have h1 : ∀ y, b (x - jn y 0) = g y := fun y => by
    have := sub_jn x (p1 x - y)
    rw [sub_sub_cancel] at this
    rw [this]
  have h2 : ∀ y, fderiv ℝ g y (eb i) = - pdv (Fin.castAdd k i) b (x - jn y 0) := fun y => by
    have := sub_jn x (p1 x - y)
    rw [sub_sub_cancel] at this
    rw [this, pdv_l hb.diff]
    have h3 : HasFDerivAt g _ y := (hc.diff (p1 x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub (p1 x))
    rw [h3.fderiv]
    simp [pdv, c]
  have hgc : Continuous g := hc.cont.comp (by fun_prop)
  have hgd : Continuous fun y => fderiv ℝ g y (eb i) := by
    simp only [h2]
    exact ((hb.pdv _).cont.comp (by fun_prop)).neg
  have hg : Differentiable ℝ g := hc.diff.comp (by fun_prop)
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Eu m)))
    (f := a) (g := g) (v := eb i)
    (((ha.pdv i).cont.mul hgc).integrable_of_hasCompactSupport (ha.pdv i).cs.mul_right)
    ((ha.cont.mul hgd).integrable_of_hasCompactSupport ha.cs.mul_right)
    ((ha.cont.mul hgc).integrable_of_hasCompactSupport ha.cs.mul_right)
    (fun y _ => ha.diff y) (fun y _ => hg y)
  simp only [h2, mul_neg, integral_neg, neg_inj] at h3
  rw [cv, cv, h3]
  simp only [h1]
  rfl

/-- a product of translated and restricted functions -/
theorem tn_slice (a : Eu m → ℝ) (b : Eu (m + k) → ℝ) (y : Eu m) (x : Eu (m + k)) :
    tn (fun t => a (t - y)) (fun z => b (jn y z)) x = a (p1 x - y) * b (jn y (p2 x)) := rfl

/-- Fubini for the partial convolution -/
theorem int_cv {w : Eu (m + k) → ℝ} (hw : MemLp w 2 volume) {a : Eu m → ℝ}
    {b : Eu (m + k) → ℝ} (ha : TF a) (hb : TF b) :
    Integrable (fun y => ∫ x, w x * tn (fun t => a (t - y)) (fun z => b (jn y z)) x) volume ∧
    ∫ x, w x * cv a b x
      = ∫ y, ∫ x, w x * tn (fun t => a (t - y)) (fun z => b (jn y z)) x := by
  obtain ⟨A, hA0, hA⟩ := ha.exists_bound
  obtain ⟨B, hB0, hB⟩ := hb.exists_bound
  let K₁ : Set (Eu m) := p1 '' tsupport b
  have hK₁ : IsCompact K₁ := hb.cs.isCompact.image cont_p1
  let K₂ : Set (Eu (m + k)) :=
    (fun q : Eu m × Eu (m + k) => jn (q.1 + p1 q.2) (p2 q.2)) '' (tsupport a ×ˢ tsupport b)
  have hK₂ : IsCompact K₂ := (ha.cs.isCompact.prod hb.cs.isCompact).image (by fun_prop)
  let F : Eu (m + k) → Eu m → ℝ := fun x y => w x * (a (p1 x - y) * b (jn y (p2 x)))
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable (K₂.indicator fun x => |w x|) volume := by
      rw [integrable_indicator_iff hK₂.measurableSet]
      exact ((hw.locallyIntegrable (by norm_num)).integrableOn_isCompact hK₂).abs
    have h2 : Integrable (K₁.indicator fun _ => A * B) (volume : Measure (Eu m)) := by
      rw [integrable_indicator_iff hK₁.measurableSet]
      exact integrableOn_const hK₁.measure_lt_top.ne
    refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun q => ?_)
    · refine hw.aestronglyMeasurable.comp_fst.mul (Continuous.aestronglyMeasurable ?_)
      exact (ha.cont.comp (by fun_prop)).mul (hb.cont.comp (by fun_prop))
    · obtain ⟨x, y⟩ := q
      simp only [Function.uncurry, F, norm_mul, Real.norm_eq_abs]
      by_cases h3 : a (p1 x - y) = 0
      · rw [h3, abs_zero, zero_mul, mul_zero]
        exact mul_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)
          (indicator_nonneg (fun _ _ => mul_nonneg hA0 hB0) _)
      by_cases h4 : b (jn y (p2 x)) = 0
      · rw [h4, abs_zero, mul_zero, mul_zero]
        exact mul_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)
          (indicator_nonneg (fun _ _ => mul_nonneg hA0 hB0) _)
      have h5 : y ∈ K₁ := ⟨jn y (p2 x), subset_tsupport _ h4, p1_jn _ _⟩
      have h6 : x ∈ K₂ := ⟨(p1 x - y, jn y (p2 x)), ⟨subset_tsupport _ h3, subset_tsupport _ h4⟩, by
        simp⟩
      rw [indicator_of_mem h5, indicator_of_mem h6]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hB _) (abs_nonneg _) hA0) (abs_nonneg _)
  refine ⟨hF.integral_prod_right, ?_⟩
  simp only [cv_eq, ← integral_const_mul]
  exact integral_integral_swap hF

/-! ### Mollifiers -/

/-- the bump functions -/
def bmp (m n : ℕ) : ContDiffBump (0 : Eu m) where
  rIn := 1 / ((n : ℝ) + 2)
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt <;> [positivity; linarith]

/-- normalized -/
def mo (m n : ℕ) : Eu m → ℝ := (bmp m n).normed volume

theorem TF.mo (m n : ℕ) : TF (mo m n) :=
  ⟨(bmp m n).contDiff_normed, (bmp m n).hasCompactSupport_normed⟩

theorem mo_nonneg (n : ℕ) (y : Eu m) : 0 ≤ mo m n y := (bmp m n).nonneg_normed y

theorem mo_eq_zero (n : ℕ) {y : Eu m} (hy : y ∉ Metric.closedBall 0 1) : mo m n y = 0 := by
  by_contra h
  have h1 : y ∈ Function.support ((bmp m n).normed volume) := h
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball] at h1
  refine hy (Metric.mem_closedBall.mpr (h1.le.trans ?_))
  change 1 / ((n : ℝ) + 1) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem cv_mo_tendsto {b : Eu (m + k) → ℝ} (hb : TF b) (x : Eu (m + k)) :
    Tendsto (fun n => cv (mo m n) b x) atTop (𝓝 (b x)) := by
  have hr : Tendsto (fun n => (bmp m n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure (Eu m)))
    hr (g := fun y : Eu m => b (x + jn y 0)) (hb.cont.comp (by fun_prop)) 0
  have h0 : jn (0 : Eu m) (0 : Eu k) = 0 := map_zero spl.symm
  rw [h0, add_zero] at h1
  refine h1.congr fun n => ?_
  rw [convolution_def, cv]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 : x + jn (0 - y) (0 : Eu k) = x - jn y 0 := by rw [jn_sub, h0, zero_sub, sub_eq_add_neg]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, h2]
  rfl

theorem abs_cv_mo_le {b : Eu (m + k) → ℝ} {B : ℝ} (hB : ∀ x, |b x| ≤ B) (n : ℕ)
    (x : Eu (m + k)) : |cv (mo m n) b x| ≤ B := by
  have h1 : ∫ y, mo m n y * B = B := by
    rw [integral_mul_const]
    change (∫ y, (bmp m n).normed volume y) * B = B
    rw [ContDiffBump.integral_normed, one_mul]
  rw [← h1]
  change ‖∫ y, mo m n y * b (x - jn y 0)‖ ≤ _
  refine norm_integral_le_of_norm_le ((TF.mo m n).int.mul_const B) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mo_nonneg n y)]
  exact mul_le_mul_of_nonneg_left (hB _) (mo_nonneg n y)

theorem int_cv_mo {w : Eu (m + k) → ℝ} (hw : MemLp w 2 volume) {b : Eu (m + k) → ℝ} (hb : TF b) :
    Tendsto (fun n => ∫ x, w x * cv (mo m n) b x) atTop (𝓝 (∫ x, w x * b x)) := by
  obtain ⟨B, hB0, hB⟩ := hb.exists_bound
  let K : Set (Eu (m + k)) := (fun q : Eu m × Eu (m + k) => q.2 + jn q.1 0) ''
    (Metric.closedBall 0 1 ×ˢ tsupport b)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod hb.cs.isCompact).image (by fun_prop)
  have h1 : Integrable (K.indicator fun x => |w x| * B) volume := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact ((hw.locallyIntegrable (by norm_num)).integrableOn_isCompact hK).abs.mul_const B
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) h1
    (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => (cv_mo_tendsto hb x).const_mul _)
  · refine hw.aestronglyMeasurable.mul (StronglyMeasurable.aestronglyMeasurable ?_)
    have h2 : Continuous fun q : Eu (m + k) × Eu m => mo m n q.2 * b (q.1 - jn q.2 0) :=
      ((TF.mo m n).cont.comp continuous_snd).mul (hb.cont.comp (by fun_prop))
    exact h2.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Eu m)))
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_cv_mo_le hB n x) (abs_nonneg _)
    · rw [indicator_of_notMem hx]
      have h2 : cv (mo m n) b x = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Metric.closedBall (0 : Eu m) 1
        · have h3 : b (x - jn y 0) = 0 := by
            by_contra h4
            exact hx ⟨(y, x - jn y 0), ⟨hy, subset_tsupport _ h4⟩, sub_add_cancel _ _⟩
          simp only [h3, mul_zero, Pi.zero_apply]
        · simp only [mo_eq_zero n hy, zero_mul, Pi.zero_apply]
      rw [h2, mul_zero, norm_zero]

/-! ### The dense subspace -/

section jets
variable {d : ℕ}

/-- `f` and its partial derivatives -/
def jt (f : Eu d → ℝ) : Option (Fin d) → Eu d → ℝ
  | none => f
  | some s => pdv s f

theorem TF.jt {f : Eu d → ℝ} (hf : TF f) : ∀ ι, TF (jt f ι)
  | none => hf
  | some s => hf.pdv s

theorem jt_add {f g : Eu d → ℝ} (hf : TF f) (hg : TF g) (ι : Option (Fin d)) (x : Eu d) :
    jt (f + g) ι x = jt f ι x + jt g ι x := by
  cases ι with
  | none => rfl
  | some s => exact pdv_add hf hg s x

theorem jt_smul {f : Eu d → ℝ} (hf : TF f) (c : ℝ) (ι : Option (Fin d)) (x : Eu d) :
    jt (c • f) ι x = c * jt f ι x := by
  cases ι with
  | none => rfl
  | some s => exact pdv_const_mul hf c s x

theorem TF.shift {f : Eu d → ℝ} (hf : TF f) (y : Eu d) : TF fun t => f (t - y) := by
  refine ⟨hf.sm.comp (contDiff_id.sub contDiff_const), ?_⟩
  refine HasCompactSupport.intro (hf.cs.isCompact.image (f := fun t => t + y) (by fun_prop))
    fun t ht => ?_
  by_contra h
  exact ht ⟨t - y, subset_tsupport _ h, sub_add_cancel _ _⟩

theorem pdv_shift (f : Eu d → ℝ) (s : Fin d) (y t : Eu d) :
    pdv s (fun t => f (t - y)) t = pdv s f (t - y) := by
  rw [pdv, pdv, fderiv_comp_sub]

/-- the test functions as a linear space -/
def TS (d : ℕ) : Submodule ℝ (Eu d → ℝ) where
  carrier := {f | TF f}
  add_mem' h1 h2 := h1.add h2
  zero_mem' := TF.zero
  smul_mem' c _ h := h.const_mul c

theorem mem_TS (f : TS d) (ι : Option (Fin d)) :
    MemLp (jt (f : Eu d → ℝ) ι) 2 (volume : Measure (Eu d)) := (TF.jt f.2 ι).memLp 2

/-- `f` and its partial derivatives as an element of a Hilbert space -/
def Jl (d : ℕ) : TS d →ₗ[ℝ] PiLp 2 fun _ : Option (Fin d) => Lp ℝ 2 (volume : Measure (Eu d)) where
  toFun f := WithLp.toLp 2 fun ι => (mem_TS f ι).toLp (jt (f : Eu d → ℝ) ι)
  map_add' f g := PiLp.ext fun ι =>
    (MemLp.toLp_congr (mem_TS (f + g) ι) ((mem_TS f ι).add (mem_TS g ι))
      (Eventually.of_forall fun x => jt_add f.2 g.2 ι x)).trans
        (MemLp.toLp_add (mem_TS f ι) (mem_TS g ι))
  map_smul' c f := PiLp.ext fun ι =>
    (MemLp.toLp_congr (mem_TS (c • f) ι) ((mem_TS f ι).const_smul c)
      (Eventually.of_forall fun x => jt_smul f.2 c ι x)).trans (MemLp.toLp_const_smul c (mem_TS f ι))

theorem Jl_apply (f : TS d) (ι : Option (Fin d)) :
    Jl d f ι = (mem_TS f ι).toLp (jt (f : Eu d → ℝ) ι) := rfl

end jets

/-- a function that is orthogonal to all products is orthogonal to all test functions -/
theorem weak_tn {w : Option (Fin (m + k)) → Eu (m + k) → ℝ} (hw : ∀ ι, MemLp (w ι) 2 volume)
    (h : ∀ (ρ : Eu m → ℝ) (ψ : Eu k → ℝ), TF ρ → TF ψ →
      ∑ ι, ∫ x, w ι x * jt (tn ρ ψ) ι x = 0) {u : Eu (m + k) → ℝ} (hu : TF u) :
    ∑ ι, ∫ x, w ι x * jt u ι x = 0 := by
  let T : ℕ → Eu m → Eu (m + k) → ℝ := fun n y =>
    tn (fun t => mo m n (t - y)) (fun z => u (jn y z))
  have key : ∀ n ι, Integrable (fun y => ∫ x, w ι x * jt (T n y) ι x) volume ∧
      ∫ x, w ι x * cv (mo m n) (jt u ι) x = ∫ y, ∫ x, w ι x * jt (T n y) ι x := by
    intro n ι
    cases ι with
    | none => exact int_cv (hw none) (TF.mo m n) hu
    | some s =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) s
      · have h1 : ∀ y x, jt (T n y) (some (Fin.castAdd k i)) x
            = tn (fun t => pdv i (mo m n) (t - y)) (fun z => u (jn y z)) x := fun y x => by
          change pdv _ _ x = _
          rw [pdv_tn_l ((TF.mo m n).shift y) (hu.sl_r y)]
          simp only [tn, pdv_shift]
        have h2 : ∀ x, cv (mo m n) (jt u (some (Fin.castAdd k i))) x = cv (pdv i (mo m n)) u x :=
          fun x => (cv_pdv (TF.mo m n) hu i x).symm
        simp only [h1, h2]
        exact int_cv (hw _) ((TF.mo m n).pdv i) hu
      · have h1 : ∀ y x, jt (T n y) (some (Fin.natAdd m j)) x
            = tn (fun t => mo m n (t - y)) (fun z => pdv (Fin.natAdd m j) u (jn y z)) x :=
          fun y x => by
          change pdv _ _ x = _
          rw [pdv_tn_r ((TF.mo m n).shift y) (hu.sl_r y)]
          simp only [tn, pdv_r hu.diff]
        simp only [h1]
        exact int_cv (hw _) (TF.mo m n) (hu.pdv _)
  have h1 : ∀ n, ∑ ι, ∫ x, w ι x * cv (mo m n) (jt u ι) x = 0 := fun n => by
    rw [Finset.sum_congr rfl fun ι _ => (key n ι).2, ← integral_finsetSum _ fun ι _ => (key n ι).1]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    exact h _ _ ((TF.mo m n).shift y) (hu.sl_r y)
  have h2 := tendsto_finsetSum Finset.univ fun ι _ => int_cv_mo (hw ι) (hu.jt ι)
  simp only [h1] at h2
  exact (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- **Finite sums of products are dense.** -/
theorem dense_tn {u : Eu (m + k) → ℝ} (hu : TF u) : ∃ f : ℕ → TS (m + k),
    (∀ n, f n ∈ Submodule.span ℝ (Set.range fun p : TS m × TS k =>
      (⟨tn (p.1 : Eu m → ℝ) (p.2 : Eu k → ℝ), TF.tn p.1.2 p.2.2⟩ : TS (m + k)))) ∧
    ∀ ι, Tendsto (fun n => eLpNorm (jt (f n : Eu (m + k) → ℝ) ι - jt u ι) 2 volume) atTop (𝓝 0) := by
  set T : Submodule ℝ (TS (m + k)) := Submodule.span ℝ (Set.range fun p : TS m × TS k =>
      (⟨tn (p.1 : Eu m → ℝ) (p.2 : Eu k → ℝ), TF.tn p.1.2 p.2.2⟩ : TS (m + k))) with hT
  let K := T.map (Jl (m + k))
  have h1 : Jl (m + k) ⟨u, hu⟩ ∈ K.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have h2 : ∀ f : TS (m + k), inner ℝ (Jl (m + k) f) w
        = ∑ ι, ∫ x, w ι x * jt (f : Eu (m + k) → ℝ) ι x := fun f => by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(mem_TS f ι).coeFn_toLp] with x hx
      rw [Jl_apply, hx]
      simp
    rw [real_inner_comm, h2]
    refine weak_tn (fun ι => Lp.memLp (w ι)) (fun ρ ψ hρ hψ => ?_) hu
    have h3 := hw _ (Submodule.mem_map_of_mem (f := Jl (m + k))
      (Submodule.subset_span (Set.mem_range_self ((⟨ρ, hρ⟩, ⟨ψ, hψ⟩) : TS m × TS k))))
    rwa [h2] at h3
  obtain ⟨g, hg1, hg2⟩ := mem_closure_iff_seq_limit.mp h1
  choose f hf1 hf2 using fun n => Submodule.mem_map.mp (hg1 n)
  refine ⟨f, hf1, fun ι => ?_⟩
  have h3 : Tendsto (fun n => Jl (m + k) (f n) ι) atTop (𝓝 (Jl (m + k) ⟨u, hu⟩ ι)) := by
    simp only [hf2]
    exact ((PiLp.continuous_apply 2 _ ι).tendsto _).comp hg2
  simp only [Jl_apply] at h3
  rwa [Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at h3

end

end BeatLieb.V2.Nd
