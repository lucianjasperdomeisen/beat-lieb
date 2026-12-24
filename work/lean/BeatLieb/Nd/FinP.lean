module

public import BeatLieb.Nd.FinO
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From matrix-valued to operator-valued potentials: the limit
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {ι : Type*}

/-! ### Projections to finitely many basis vectors -/

section proj
variable (b : HilbertBasis ι ℝ G)

/-- `∑_{i ∈ s} ⟨bᵢ, g⟩ bᵢ` -/
def Ps (s : Finset ι) (g : G) : G := ∑ i ∈ s, ⟪b i, g⟫_ℝ • b i

theorem cb_co (s : Finset ι) (g : G) : cb b s (fun a => ⟪b (nu s a), g⟫_ℝ) = Ps b s g :=
  sum_nu s fun i => ⟪b i, g⟫_ℝ • b i

theorem Ps_tendsto (g : G) : Tendsto (fun s => Ps b s g) atTop (𝓝 g) := by
  have h1 := b.hasSum_repr g
  simp only [b.repr_apply_apply] at h1
  exact h1

theorem sum_co_sq_le (s : Finset ι) (g : G) : ∑ a, ⟪b (nu s a), g⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 := by
  have h1 := b.orthonormal.sum_inner_products_le (x := g) (s := s)
  rw [sum_nu s fun i => ⟪b i, g⟫_ℝ ^ 2]
  simpa only [Real.norm_eq_abs, sq_abs] using h1

theorem sum_co_mul (s : Finset ι) (f g : G) :
    ∑ a, ⟪b (nu s a), f⟫_ℝ * ⟪b (nu s a), g⟫_ℝ = ⟪Ps b s f, g⟫_ℝ := by
  rw [sum_nu s fun i => ⟪b i, f⟫_ℝ * ⟪b i, g⟫_ℝ, Ps, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left, conj_trivial]

theorem norm_Ps_le (s : Finset ι) (g : G) : ‖Ps b s g‖ ≤ ‖g‖ := by
  have h1 : ‖Ps b s g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← cb_co, inner_cb b.orthonormal]
    refine le_trans (le_of_eq ?_) (sum_co_sq_le b s g)
    exact Finset.sum_congr rfl fun a _ => (sq _).symm
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- the form on the compressed vectors is the form of the matrix -/
theorem form_Ps (A : G →L[ℝ] G) (s : Finset ι) (f g : G) :
    qf (Vm b A s) (fun a => ⟪b (nu s a), f⟫_ℝ) (fun a => ⟪b (nu s a), g⟫_ℝ)
      = ⟪Ps b s f, A (Ps b s g)⟫_ℝ := by
  rw [qf_Vm, cb_co, cb_co]

theorem form_Ps_le {A : G →L[ℝ] G} (hA : A.IsPositive) (s : Finset ι) {p : ℝ} (hp : 1 ≤ p) {T : ℝ}
    (hT : tp p (Vm b A s) ≤ T) (g : G) : ⟪Ps b s g, A (Ps b s g)⟫_ℝ ≤ (1 + T) * ‖g‖ ^ 2 := by
  have h0 := tp_nonneg p (Vm b A s)
  rw [← form_Ps]
  have h1 := qf_le_sn (Vm_herm b hA s) (by linarith : 0 < p) (fun a => ⟪b (nu s a), g⟫_ℝ)
  have h2 : sn p (Vm b A s) ≤ 1 + T := by linarith [sn_le_one_add (Vm b A s) hp]
  exact h1.trans (mul_le_mul h2 (sum_co_sq_le b s g)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith))

end proj

/-! ### The theorem -/

variable {d : ℕ}

theorem pdv_inner {u : Eu d → G} (hu : Differentiable ℝ u) (g : G) (s : Fin d) (x : Eu d) :
    pdv s (fun x => ⟪g, u x⟫_ℝ) x = ⟪g, fderiv ℝ u x (eb s)⟫_ℝ := by
  have h1 : HasFDerivAt (fun x => ⟪g, u x⟫_ℝ) ((innerSL ℝ g) ∘L fderiv ℝ u x) x :=
    (innerSL ℝ g).hasFDerivAt.comp x (hu x).hasFDerivAt
  rw [pdv, h1.fderiv]; rfl

theorem form_combo {n : ℕ} (B : G →L[ℝ] G) (c : Fin n → ℝ) (f : Fin n → G) :
    ⟪∑ i, c i • f i, B (∑ j, c j • f j)⟫_ℝ = ∑ i, ∑ j, c i * c j * ⟪f i, B (f j)⟫_ℝ := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring

theorem int_combo {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} (c : Fin n → ℝ)
    {F : Fin n → Fin n → X → ℝ} (hF : ∀ i j, Integrable (F i j) μ) :
    ∫ x, ∑ i, ∑ j, c i * c j * F i j x ∂μ = ∑ i, ∑ j, c i * c j * ∫ x, F i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hF i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hF i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem aestronglyMeasurable_rt {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : ℕ}
    {S : X → Mt ν} (hS : ∀ a b, AEStronglyMeasurable (fun x => S x a b) μ)
    (hs : ∀ x, (S x).IsHermitian) (a b : Fin ν) :
    AEStronglyMeasurable (fun x => rt (S x) a b) μ := by
  obtain ⟨S', h1, h2, h3⟩ := exists_mk hS hs
  refine ⟨fun x => rt (S' x) a b, (measurable_fc h2 continuous_sqrt h1 a b).stronglyMeasurable, ?_⟩
  filter_upwards [h3] with x hx
  rw [hx]

/-- **Part (b).** -/
theorem op_of_bdG [CompleteSpace G] [TopologicalSpace.SeparableSpace G] (hd : 3 ≤ d) {κ : ℝ}
    (hκ : 0 < κ) (hB : BdG d κ) (V : EuclideanSpace ℝ (Fin d) → G →L[ℝ] G)
    (hV : ∀ x, (V x).IsPositive)
    (hm : ∀ f g : G, AEStronglyMeasurable (fun x => ⟪f, V x g⟫_ℝ) volume) :
    (NOp V : ℝ≥0∞) ≤ ENNReal.ofReal κ * ∫⁻ x, trp (d / 2) (V x) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp1 : (1 : ℝ) ≤ d / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 2 ≤ d)
  have hp0 : (0 : ℝ) < d / 2 := by linarith
  by_cases hI : ∫⁻ x, trp (d / 2) (V x) = ⊤
  · rw [hI, ENNReal.mul_top (by simpa using hκ)]; exact le_top
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ G
  have hw : Countable w := countable_of_orthonormal b.orthonormal
  have hVm : ∀ s a a', AEStronglyMeasurable (fun x => Vm b (V x) s a a') volume :=
    fun s a a' => hm _ _
  -- the measurable majorant
  let T : Eu d → ℝ≥0∞ := fun x => ⨆ s : Finset w, ENNReal.ofReal (tp (d / 2) (Vm b (V x) s))
  have hTm : AEMeasurable T volume := AEMeasurable.iSup fun s =>
    (aemeasurable_trF (hVm s) (fun x => Vm_herm b (hV x) s)
      (continuous_abs_rpow hp0.le)).ennreal_ofReal
  have hTle : ∀ x, T x ≤ trp (d / 2) (V x) := fun x =>
    iSup_le fun s => tp_Vm_le b (hV x) b.orthonormal s _
  have hTI : ∫⁻ x, T x ≠ ⊤ := ne_top_of_le_ne_top hI (lintegral_mono hTle)
  have hTfin : ∀ᵐ x, T x < ⊤ := ae_lt_top' hTm hTI
  have hTr : Integrable (fun x => (T x).toReal) volume := integrable_toReal_of_lintegral_ne_top hTm hTI
  have hle : ∀ᵐ x, ∀ s, tp (d / 2) (Vm b (V x) s) ≤ (T x).toReal := by
    filter_upwards [hTfin] with x hx s
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp
      (le_iSup (fun s : Finset w => ENNReal.ofReal (tp (d / 2) (Vm b (V x) s))) s)
  have hc : ENNReal.ofReal κ * ∫⁻ x, trp (d / 2) (V x)
      = ENNReal.ofReal (κ * (∫⁻ x, trp (d / 2) (V x)).toReal) := by
    rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_toReal hI]
  rw [hc]
  refine cast_floor (mul_nonneg hκ.le ENNReal.toReal_nonneg)
    (iSup₂_le fun M hM => rank_bound M fun n u hu hli => ?_)
  -- the functions and their derivatives
  have hsm : ∀ i, ContDiff ℝ ∞ (u i) := fun i => (hM.1 _ (hu i)).1
  have hcs : ∀ i, HasCompactSupport (u i) := fun i => (hM.1 _ (hu i)).2
  have hdi : ∀ i, Differentiable ℝ (u i) := fun i => (hsm i).differentiable (by simp)
  let D : Fin d → Fin n → Eu d → G := fun r i x => fderiv ℝ (u i) x (eb r)
  have hDc : ∀ r i, Continuous (D r i) := fun r i =>
    ((hsm i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : ∀ r i, HasCompactSupport (D r i) := fun r i => (hcs i).fderiv_apply (𝕜 := ℝ) (eb r)
  -- convergence of the potential terms
  have hpot : ∀ i j, Integrable (fun x => ⟪u i x, V x (u j x)⟫_ℝ) volume ∧
      Tendsto (fun s => ∫ x, ⟪Ps b s (u i x), V x (Ps b s (u j x))⟫_ℝ) atTop
        (𝓝 (∫ x, ⟪u i x, V x (u j x)⟫_ℝ)) := by
    intro i j
    let h : Eu d → ℝ := fun x => (‖u i x‖ ^ 2 + ‖u j x‖ ^ 2) / 2
    have hh : Continuous h := (((hsm i).continuous.norm.pow 2).add
      ((hsm j).continuous.norm.pow 2)).div_const 2
    have hhs : HasCompactSupport h := by
      have e1 : ∀ i, HasCompactSupport fun x => ‖u i x‖ ^ 2 := fun i =>
        (hcs i).comp_left (g := fun t : G => ‖t‖ ^ 2) (by simp)
      exact ((e1 i).add (e1 j)).comp_left (g := fun t : ℝ => t / 2) (by simp)
    obtain ⟨C, hC⟩ := hhs.exists_bound_of_continuous hh
    have hbd : Integrable (fun x => (1 + (T x).toReal) * h x) volume := by
      have e1 : Integrable (fun x => h x + (T x).toReal * h x) volume :=
        (hh.integrable_of_hasCompactSupport hhs).add
          (hTr.mul_bdd hh.aestronglyMeasurable (Eventually.of_forall hC))
      exact e1.congr (Eventually.of_forall fun x => by ring)
    have hFm : ∀ s, AEStronglyMeasurable (fun x => ⟪Ps b s (u i x), V x (Ps b s (u j x))⟫_ℝ)
        volume := fun s => by
      simp only [← form_Ps, qf]
      refine Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun a' _ => ?_
      exact ((continuous_const.inner (hsm i).continuous).aestronglyMeasurable.mul (hVm s a a')).mul
        (continuous_const.inner (hsm j).continuous).aestronglyMeasurable
    have hFb : ∀ s, ∀ᵐ x, ‖⟪Ps b s (u i x), V x (Ps b s (u j x))⟫_ℝ‖ ≤ (1 + (T x).toReal) * h x :=
      fun s => by
      filter_upwards [hle] with x hx
      have e1 := abs_form_le (hV x) (Ps b s (u i x)) (Ps b s (u j x))
      have e2 := form_Ps_le b (hV x) s hp1 (hx s) (u i x)
      have e3 := form_Ps_le b (hV x) s hp1 (hx s) (u j x)
      rw [Real.norm_eq_abs]
      simp only [h]
      linarith
    have hFl : ∀ x, Tendsto (fun s => ⟪Ps b s (u i x), V x (Ps b s (u j x))⟫_ℝ) atTop
        (𝓝 ⟪u i x, V x (u j x)⟫_ℝ) := fun x =>
      (Ps_tendsto b (u i x)).inner (((V x).continuous.tendsto _).comp (Ps_tendsto b (u j x)))
    have hlm : AEStronglyMeasurable (fun x => ⟪u i x, V x (u j x)⟫_ℝ) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop hFm (Eventually.of_forall hFl)
    refine ⟨hbd.mono' hlm ?_, tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hFm) (Eventually.of_forall hFb) hbd (Eventually.of_forall hFl)⟩
    have hall : ∀ᵐ x, ∀ s, ‖⟪Ps b s (u i x), V x (Ps b s (u j x))⟫_ℝ‖ ≤ (1 + (T x).toReal) * h x :=
      ae_all_iff.mpr hFb
    filter_upwards [hall] with x hx
    exact le_of_tendsto (hFl x).norm (Eventually.of_forall hx)
  -- convergence of the gradient terms
  have hgrad : ∀ r i j, Integrable (fun x => ⟪D r i x, D r j x⟫_ℝ) volume ∧
      Tendsto (fun s => ∫ x, ⟪Ps b s (D r i x), D r j x⟫_ℝ) atTop
        (𝓝 (∫ x, ⟪D r i x, D r j x⟫_ℝ)) := by
    intro r i j
    have hbd : Integrable (fun x => ‖D r i x‖ * ‖D r j x‖) volume :=
      ((hDc r i).norm.mul (hDc r j).norm).integrable_of_hasCompactSupport (hDs r i).norm.mul_right
    have hFm : ∀ s, AEStronglyMeasurable (fun x => ⟪Ps b s (D r i x), D r j x⟫_ℝ) volume :=
      fun s => by
      refine Continuous.aestronglyMeasurable (Continuous.inner ?_ (hDc r j))
      exact continuous_finsetSum _ fun i' _ => (continuous_const.inner (hDc r i)).smul
        continuous_const
    refine ⟨((hDc r i).inner (hDc r j)).integrable_of_hasCompactSupport ?_,
      tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hFm)
        (Eventually.of_forall fun s => Eventually.of_forall fun x => ?_) hbd
        (Eventually.of_forall fun x => (Ps_tendsto b (D r i x)).inner tendsto_const_nhds)⟩
    · refine HasCompactSupport.intro (hDs r i).isCompact fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_Ps_le b s _) (norm_nonneg _))
  -- the matrix-valued problems
  have hd2 : (2 : ℝ≥0∞) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  let q : ℝ≥0∞ := (2⁻¹ - (d : ℝ≥0∞)⁻¹)⁻¹
  have hq : ENNReal.HolderTriple d q 2 :=
    ⟨by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_inv.mpr hd2)]⟩
  let S : (s : Finset w) → Eu d → Mt s.card := fun s x => rt (Vm b (V x) s)
  let U : (s : Finset w) → Fin n → Fin s.card → Eu d → ℝ := fun s i a x => ⟪b (nu s a), u i x⟫_ℝ
  have hU : ∀ s i a, TF (U s i a) := fun s i a => ⟨contDiff_const.inner ℝ (hsm i),
    (hcs i).comp_left (g := fun t => ⟪b (nu s a), t⟫_ℝ) (inner_zero_right _)⟩
  have hSh : ∀ s x, (S s x).IsHermitian := fun s x => rt_herm _
  have htp : ∀ s x, tp d (S s x) = tp (d / 2) (Vm b (V x) s) := fun s x =>
    tp_rt_of_qf (Vm_herm b (hV x) s) (Vm_nonneg b (hV x) s) d
  have hSm : ∀ s a a', MemLp (fun x => S s x a a') d volume := fun s a a' => by
    have e1 : AEStronglyMeasurable (fun x => S s x a a') volume :=
      aestronglyMeasurable_rt (hVm s) (fun x => Vm_herm b (hV x) s) a a'
    rw [← integrable_norm_rpow_iff e1 (by simpa using (by omega : d ≠ 0)) (ENNReal.natCast_ne_top d),
      ENNReal.toReal_natCast]
    refine hTr.mono' (e1.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
    calc |S s x a a'| ^ (d : ℝ) ≤ sn d (S s x) ^ (d : ℝ) :=
          rpow_le_rpow (abs_nonneg _) (abs_co_le_sn (hSh s x) hd0 a a') hd0.le
      _ = tp (d / 2) (Vm b (V x) s) := by rw [sn_rpow hd0, htp]
      _ ≤ _ := hx s
  -- the limit form is negative
  let Q : Fin n → Fin n → ℝ := fun i j =>
    (∑ r, ∫ x, ⟪D r i x, D r j x⟫_ℝ) - ∫ x, ⟪u i x, V x (u j x)⟫_ℝ
  have hQ : NegD Q := fun c hc => by
    let v : Eu d → G := ∑ i, c i • u i
    have hvM : v ∈ M := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
    have hv0 : v ≠ 0 := fun h0 => hc (funext fun i => Fintype.linearIndependent_iff.mp hli c h0 i)
    have hvx : ∀ x, v x = ∑ i, c i • u i x := fun x => by simp [v, Finset.sum_apply]
    have hvd : ∀ r x, fderiv ℝ v x (eb r) = ∑ i, c i • D r i x := fun r x => by
      have e1 : HasFDerivAt v (∑ i, c i • fderiv ℝ (u i) x) x := by
        have e2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          ((hdi i x).hasFDerivAt).const_smul (c i)
        rwa [show (fun y => ∑ i, (c i • u i) y) = v from funext fun y => by simp [hvx]] at e2
      rw [e1.fderiv]
      simp [D]
    have h1 : ∫ x, ∑ r, ‖fderiv ℝ v x (eb r)‖ ^ 2
        = ∑ i, ∑ j, c i * c j * ∑ r, ∫ x, ⟪D r i x, D r j x⟫_ℝ := by
      have e1 : ∀ r x, ‖fderiv ℝ v x (eb r)‖ ^ 2
          = ∑ i, ∑ j, c i * c j * ⟪D r i x, D r j x⟫_ℝ := fun r x => by
        rw [← real_inner_self_eq_norm_sq, hvd]
        exact form_combo (ContinuousLinearMap.id ℝ G) c fun i => D r i x
      simp only [e1]
      rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (hgrad r i j).1.const_mul _, sum_quad_comm]
      exact Finset.sum_congr rfl fun r _ => int_combo c fun i j => (hgrad r i j).1
    have h2 : ∫ x, ⟪v x, V x (v x)⟫_ℝ
        = ∑ i, ∑ j, c i * c j * ∫ x, ⟪u i x, V x (u j x)⟫_ℝ := by
      simp only [hvx, form_combo]
      exact int_combo c fun i j => (hpot i j).1
    have h4 : ∫ x, ∑ r, ‖fderiv ℝ v x (eb r)‖ ^ 2 < ∫ x, ⟪v x, V x (v x)⟫_ℝ := hM.2 v hvM hv0
    simp only [Q, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hQs : ∀ i j, Tendsto (fun s => DD (U s) i j - PP (S s) (U s) i j) atTop (𝓝 (Q i j)) := by
    intro i j
    have e1 : ∀ s, DD (U s) i j = ∑ r, ∫ x, ⟪Ps b s (D r i x), D r j x⟫_ℝ := fun s => by
      rw [DD, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have e0 : ∀ a, Integrable (fun x => pdv r (U s i a) x * pdv r (U s j a) x) volume := fun a =>
        (((hU s i a).pdv r).memLp 2).integrable_mul (((hU s j a).pdv r).memLp 2)
      rw [← integral_finsetSum _ fun a _ => e0 a]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [U, pdv_inner (hdi _)]
      exact sum_co_mul b s _ _
    have e2 : ∀ s, PP (S s) (U s) i j = ∫ x, ⟪Ps b s (u i x), V x (Ps b s (u j x))⟫_ℝ := fun s => by
      have e0 : ∀ a, Integrable (fun x => ap (S s) (U s i) a x * ap (S s) (U s j) a x) volume :=
        fun a => (memLp_ap (q := q) (hSm s) (hU s i) a).integrable_mul
          (memLp_ap (q := q) (hSm s) (hU s j) a)
      rw [PP, ← integral_finsetSum _ fun a _ => e0 a]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ap]
      rw [qf_mul_self (hSh s x), rt_sq_of_qf (Vm_herm b (hV x) s) (Vm_nonneg b (hV x) s), form_Ps]
    simp only [e1, e2]
    exact (tendsto_finsetSum _ fun r _ => (hgrad r i j).2).sub (hpot i j).2
  obtain ⟨s, hs⟩ := (hQ.ev hQs).exists
  refine (hB _ n (S s) (hSm s) (hSh s) (U s) (hU s) hs).trans
    (mul_le_mul_of_nonneg_left ?_ hκ.le)
  simp only [htp]
  calc ∫ x, tp (d / 2) (Vm b (V x) s) ≤ ∫ x, (T x).toReal :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => tp_nonneg _ _) hTr
          (hle.mono fun x hx => hx s)
    _ = (∫⁻ x, T x).toReal := integral_toReal hTm hTfin
    _ ≤ _ := ENNReal.toReal_mono hI (lintegral_mono hTle)

end

end BeatLieb.V2.Nd
