module

public import BeatLieb.Mag.Dia
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# The operators `v Rm v`, their powers, and the resolvent identity

`Sv v E b A = v Rm v`. If `|f| ≤ Re h`, then `|(Sv v E b A)^m f| ≤ Re (Sv v E b 0)^m h`. Moreover
`Rm E b A (f + b² Rm E 0 A f) = Rm E 0 A f`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory
open scoped ContDiff InnerProduct ENNReal

noncomputable section

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-! ### Multiplication by a bounded continuous function -/

/-- bounded and continuous -/
structure Bc (v : Rd d → ℝ) : Prop where
  cont : Continuous v
  bdd : ∃ C : ℝ, ∀ x, |v x| ≤ C

theorem Bc.memLp {v : Rd d → ℝ} (hv : Bc v) {f : Rd d → F} (hf : MemLp f 2 volume) :
    MemLp (fun x => ((v x : ℝ) : ℂ) • f x) 2 volume := by
  obtain ⟨C, hC⟩ := hv.bdd
  refine hf.of_le_mul (c := C) ?_ (Eventually.of_forall fun x => ?_)
  · exact (Complex.continuous_ofReal.comp hv.cont).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- multiplication by `v` as a linear map -/
def mvl (v : Rd d → ℝ) (hv : Bc v) :
    Lp F 2 (volume : Measure (Rd d)) →ₗ[ℂ] Lp F 2 (volume : Measure (Rd d)) where
  toFun f := (hv.memLp (Lp.memLp f)).toLp
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(hv.memLp (Lp.memLp (f + g))).coeFn_toLp, Lp.coeFn_add f g,
      (hv.memLp (Lp.memLp f)).coeFn_toLp, (hv.memLp (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add (hv.memLp (Lp.memLp f)).toLp (hv.memLp (Lp.memLp g)).toLp] with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h3, h4, h2, Pi.add_apply, smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(hv.memLp (Lp.memLp (c • f))).coeFn_toLp, Lp.coeFn_smul c f,
      (hv.memLp (Lp.memLp f)).coeFn_toLp, Lp.coeFn_smul c (hv.memLp (Lp.memLp f)).toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h3, h2, Pi.smul_apply, smul_comm]

theorem mvl_bound (v : Rd d → ℝ) (hv : Bc v) (C : ℝ) (hC : ∀ x, |v x| ≤ C)
    (f : Lp F 2 (volume : Measure (Rd d))) : ‖mvl v hv f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(hv.memLp (Lp.memLp f)).coeFn_toLp] with x h1
  change ‖(hv.memLp (Lp.memLp f)).toLp _ x‖ ≤ _
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

open Classical in
/-- multiplication by `v` (for bounded continuous `v`; otherwise `0`) -/
def mv (v : Rd d → ℝ) : Lp F 2 (volume : Measure (Rd d)) →L[ℂ] Lp F 2 (volume : Measure (Rd d)) :=
  if hv : Bc v then (mvl v hv).mkContinuous hv.bdd.choose (mvl_bound v hv _ hv.bdd.choose_spec) else 0

theorem mv_ae {v : Rd d → ℝ} (hv : Bc v) (f : Lp F 2 (volume : Measure (Rd d))) :
    mv v f =ᵐ[volume] fun x => ((v x : ℝ) : ℂ) • f x := by
  rw [mv, dite_eq_left hv]
  exact (hv.memLp (Lp.memLp f)).coeFn_toLp

theorem mv_sym {v : Rd d → ℝ} (hv : Bc v) (f g : Lp F 2 (volume : Measure (Rd d))) :
    ⟪mv v f, g⟫ = ⟪f, mv v g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mv_ae hv f, mv_ae hv g] with x h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem Bc.const_mul {v : Rd d → ℝ} (hv : Bc v) (c : ℝ) : Bc fun x => c * v x := by
  obtain ⟨C, hC⟩ := hv.bdd
  refine ⟨continuous_const.mul hv.cont, |c| * C, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

theorem mv_const_mul {v : Rd d → ℝ} (hv : Bc v) (c : ℝ) (f : Lp F 2 (volume : Measure (Rd d))) :
    mv (fun x => c * v x) f = ((c : ℝ) : ℂ) • mv v f := by
  refine Lp.ext ?_
  filter_upwards [mv_ae (hv.const_mul c) f, mv_ae hv f, Lp.coeFn_smul ((c : ℝ) : ℂ) (mv v f)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_smul, Complex.ofReal_mul]

/-! ### Domination -/

/-- `|f| ≤ Re h` almost everywhere -/
def Le (f : Lp F 2 (volume : Measure (Rd d))) (h : Lp ℂ 2 (volume : Measure (Rd d))) : Prop :=
  ∀ᵐ x, ‖f x‖ ≤ (h x).re

theorem Le.mv {v : Rd d → ℝ} (hv : Bc v) (hv0 : ∀ x, 0 ≤ v x) {f : Lp F 2 (volume : Measure (Rd d))}
    {h : Lp ℂ 2 (volume : Measure (Rd d))} (H : Le f h) : Le (mv v f) (mv v h) := by
  filter_upwards [H, mv_ae hv f, mv_ae hv h] with x h1 h2 h3
  rw [h2, h3, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv0 x), smul_eq_mul,
    Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left h1 (hv0 x)

/-- `|f|` as an element of `L²` -/
def ab (f : Lp F 2 (volume : Measure (Rd d))) : Lp ℂ 2 (volume : Measure (Rd d)) :=
  ((Lp.memLp f).norm.ofReal (K := ℂ)).toLp _

omit [InnerProductSpace ℂ F] in
theorem ab_ae (f : Lp F 2 (volume : Measure (Rd d))) : ab f =ᵐ[volume] fun x => ((‖f x‖ : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

omit [InnerProductSpace ℂ F] in
theorem le_ab (f : Lp F 2 (volume : Measure (Rd d))) : Le f (ab f) := by
  filter_upwards [ab_ae f] with x h1
  rw [h1, Complex.ofReal_re]

omit [InnerProductSpace ℂ F] in
theorem norm_ab (f : Lp F 2 (volume : Measure (Rd d))) : ‖ab f‖ = ‖f‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_)
  · filter_upwards [ab_ae f] with x h1
    rw [h1, Complex.norm_real, norm_norm]
  · filter_upwards [ab_ae f] with x h1
    rw [h1, Complex.norm_real, norm_norm]

variable [CompleteSpace F]

/-- `v Rm v` -/
def Sv (v : Rd d → ℝ) (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F) :
    Lp F 2 (volume : Measure (Rd d)) →L[ℂ] Lp F 2 (volume : Measure (Rd d)) :=
  mv v * (Rm E b A * mv v)

theorem Sv_apply (v : Rd d → ℝ) (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F)
    (f : Lp F 2 (volume : Measure (Rd d))) : Sv v E b A f = mv v (Rm E b A (mv v f)) := rfl

theorem Sv_sym {v : Rd d → ℝ} (hv : Bc v) (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F)
    (f g : Lp F 2 (volume : Measure (Rd d))) : ⟪Sv v E b A f, g⟫ = ⟪f, Sv v E b A g⟫ := by
  rw [Sv_apply, Sv_apply, mv_sym hv, Rm_sym, mv_sym hv]

theorem Le.Sv {v : Rd d → ℝ} (hv : Bc v) (hv0 : ∀ x, 0 ≤ v x) {E : ℝ} (hE : 0 < E) {b : Rd d → ℝ}
    (hb : Continuous b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)
    {f : Lp F 2 (volume : Measure (Rd d))} {h : Lp ℂ 2 (volume : Measure (Rd d))} (H : Le f h) :
    Le (Sv v E b A f) (Sv v E b (Z0 d) h) :=
  Le.mv hv hv0 (dia hE hb hA _ _ (H.mv hv hv0))

/-- the domination of the powers -/
theorem Le.pow {v : Rd d → ℝ} (hv : Bc v) (hv0 : ∀ x, 0 ≤ v x) {E : ℝ} (hE : 0 < E) {b : Rd d → ℝ}
    (hb : Continuous b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A) (m : ℕ)
    {f : Lp F 2 (volume : Measure (Rd d))} {h : Lp ℂ 2 (volume : Measure (Rd d))} (H : Le f h) :
    Le ((Mag.Sv v E b A ^ m) f) ((Mag.Sv v E b (Z0 d) ^ m) h) := by
  induction m generalizing f h with
  | zero => exact H
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih (H.Sv hv hv0 hE hb hA)

/-! ### The resolvent identity -/

/-- an element of the closure that satisfies the weak equation is `Zm f` -/
theorem Zm_unique {E : ℝ} {b : Rd d → ℝ} {A : Fin d → Rd d → F →L[ℂ] F}
    {Z : Lp (Jt F d) 2 (volume : Measure (Rd d))} (hZ : Z ∈ (Jm E b A).topologicalClosure)
    {f : Lp F 2 (volume : Measure (Rd d))} (h : ∀ Y ∈ Jm E b A, ⟪Y, Z⟫ = ⟪cn d F Y, f⟫) :
    Zm E b A f = Z := by
  refine Submodule.eq_starProjection_of_mem_orthogonal hZ ?_
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro Y hY
  rw [inner_sub_right, h Y hY]
  exact sub_eq_zero.2 (ContinuousLinearMap.adjoint_inner_right (cn d F) Y f)

variable (F d) in
/-- the embedding into the second component -/
def e2 : F →L[ℂ] Jt F d :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Kx d => F).symm : (Kx d → F) →L[ℂ] Jt F d) ∘L
    ContinuousLinearMap.single ℂ (fun _ : Kx d => F) (some none)

omit [CompleteSpace F] in
theorem e2_apply (y : F) (k : Kx d) : e2 d F y k = if k = some none then y else 0 := by
  change (Pi.single (some none) y : Kx d → F) k = _
  rw [Pi.single_apply]

variable (F) in
/-- the change of the second component -/
def Qb (E : ℝ) (b : Rd d → ℝ) :
    Lp (Jt F d) 2 (volume : Measure (Rd d)) →L[ℂ] Lp (Jt F d) 2 (volume : Measure (Rd d)) :=
  1 + (((√E)⁻¹ : ℝ) : ℂ) • ((e2 d F).compLpL 2 volume ∘L (mv b ∘L cn d F))

omit [CompleteSpace F] in
theorem Qb_J {E : ℝ} (hE : 0 < E) {b : Rd d → ℝ} (hb : Bc b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)
    {u : Rd d → F} (hu : Ts u) :
    Qb F E b (Jv E (b := fun _ => 0) continuous_const hA hu) = Jv E hb.cont hA hu := by
  have hs : 0 < √E := sqrt_pos.2 hE
  set J := Jv E (b := fun _ => 0) continuous_const hA hu with hJ
  set K := (e2 d F).compLpL 2 volume (mv b (cn d F J)) with hK
  refine Lp.ext ?_
  have h0 : Qb F E b J = J + (((√E)⁻¹ : ℝ) : ℂ) • K := rfl
  rw [h0]
  filter_upwards [Lp.coeFn_add J ((((√E)⁻¹ : ℝ) : ℂ) • K), Lp.coeFn_smul (((√E)⁻¹ : ℝ) : ℂ) K,
    ContinuousLinearMap.coeFn_compLpL (e2 d F) (mv b (cn d F J)), mv_ae hb (cn d F J), cn_ae J,
    Jv_ae E (b := fun _ => 0) continuous_const hA hu, Jv_ae E hb.cont hA hu] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, hK, h3, h4, h5, h7, hJ, h6]
  refine PiLp.ext fun k => ?_
  rw [PiLp.add_apply, PiLp.smul_apply, e2_apply]
  match k with
  | none => simp
  | some (some j) => simp
  | some none =>
    rw [ite_eq_left rfl, jt_some_none, jt_some_none, jt_none, Complex.ofReal_zero, zero_smul, zero_add,
      smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    field_simp

omit [CompleteSpace F] in
theorem cn_Qb {E : ℝ} {b : Rd d → ℝ} (Z : Lp (Jt F d) 2 (volume : Measure (Rd d))) :
    cn d F (Qb F E b Z) = cn d F Z := by
  set K := (e2 d F).compLpL 2 volume (mv b (cn d F Z)) with hK
  have h0 : Qb F E b Z = Z + (((√E)⁻¹ : ℝ) : ℂ) • K := rfl
  have h1 : cn d F K = 0 := by
    refine Lp.ext ?_
    filter_upwards [cn_ae K, ContinuousLinearMap.coeFn_compLpL (e2 d F) (mv b (cn d F Z)),
      Lp.coeFn_zero F 2 (volume : Measure (Rd d))] with x h1 h2 h3
    rw [h1, h2, h3, e2_apply]; simp
  rw [h0, map_add, map_smul, h1, smul_zero, add_zero]

omit [CompleteSpace F] in
theorem inner_toLp {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f g : Rd d → W}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => ⟪f x, g x⟫) volume ∧ ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, ⟪f x, g x⟫ := by
  have h1 : (fun x => ⟪hf.toLp f x, hg.toLp g x⟫) =ᵐ[volume] fun x => ⟪f x, g x⟫ := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h2 h3
    rw [h2, h3]
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr h1, by rw [L2.inner_def]; exact integral_congr_ae h1⟩

omit [CompleteSpace F] in
theorem mv_toLp {v : Rd d → ℝ} (hv : Bc v) {f : Rd d → F} (hf : MemLp f 2 volume) :
    mv v (hf.toLp f) = (hv.memLp hf).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [mv_ae hv (hf.toLp f), hf.coeFn_toLp, (hv.memLp hf).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]

omit [CompleteSpace F] in
theorem inner_Jb {E : ℝ} {b : Rd d → ℝ} (hb : Bc b) {A : Fin d → Rd d → F →L[ℂ] F}
    (hA : Fl A) {w u : Rd d → F} (hw : Ts w) (hu : Ts u) :
    ⟪Jv E hb.cont hA hw, Jv E hb.cont hA hu⟫
      = ⟪Jv E (b := fun _ => 0) continuous_const hA hw, Jv E (b := fun _ => 0) continuous_const hA hu⟫
        + ⟪mv b ((hw.memLp 2).toLp w), mv b ((hu.memLp 2).toLp u)⟫ := by
  have h1 := inner_toLp (memLp_jt E hb.cont hA hw) (memLp_jt E hb.cont hA hu)
  have h2 := inner_toLp (memLp_jt E (b := fun _ => 0) continuous_const hA hw)
    (memLp_jt E (b := fun _ => 0) continuous_const hA hu)
  have h3 := inner_toLp (hb.memLp (hw.memLp 2)) (hb.memLp (hu.memLp 2))
  rw [mv_toLp hb, mv_toLp hb, h3.2, Jv, Jv, Jv, Jv, h1.2, h2.2, ← integral_add h2.1 h3.1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ⟪jt E b A w x, jt E b A u x⟫ = ⟪jt E (fun _ => 0) A w x, jt E (fun _ => 0) A u x⟫ + _
  rw [inner_J, inner_J]
  simp only [jt_none, jt_some_none, jt_some_some, Complex.ofReal_zero, zero_smul, inner_zero_left]
  ring

/-- **the resolvent identity** -/
theorem Rm_res {E : ℝ} (hE : 0 < E) {b : Rd d → ℝ} (hb : Bc b) {A : Fin d → Rd d → F →L[ℂ] F}
    (hA : Fl A) (f : Lp F 2 (volume : Measure (Rd d))) :
    Rm E b A (f + mv b (mv b (Rm E (fun _ => 0) A f))) = Rm E (fun _ => 0) A f := by
  have hs : 0 < √E := sqrt_pos.2 hE
  have hsc : ((√E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  obtain ⟨u, hu, hl⟩ := exists_app E (b := fun _ => (0 : ℝ)) continuous_const hA f
  set Z := Zm E (fun _ => 0) A f with hZ
  have h1 : Tendsto (fun n => Jv E hb.cont hA (hu n)) atTop (𝓝 (Qb F E b Z)) := by
    have h2 := ((Qb F E b).continuous.tendsto _).comp hl
    refine h2.congr fun n => Qb_J hE hb hA (hu n)
  have hmem : Qb F E b Z ∈ (Jm E b A).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto h1 (Eventually.of_forall fun n => Jv_mem E hb.cont hA (hu n))
  have h3 : Zm E b A (f + mv b (mv b (Rm E (fun _ => 0) A f))) = Qb F E b Z := by
    refine Zm_unique hmem ?_
    rintro Y ⟨w, hw, hY⟩
    have hY' : Y = Jv E hb.cont hA hw := Lp.ext (hY.trans (Jv_ae E hb.cont hA hw).symm)
    set w' := (hw.memLp 2).toLp w with hw'
    -- the left side as a limit
    have h4 : Tendsto (fun n => ⟪Jv E hb.cont hA hw, Jv E hb.cont hA (hu n)⟫) atTop
        (𝓝 ⟪Jv E hb.cont hA hw, Qb F E b Z⟫) := tendsto_const_nhds.inner h1
    have h5 : Tendsto (fun n => ⟪Jv E (b := fun _ => 0) continuous_const hA hw,
        Jv E (b := fun _ => 0) continuous_const hA (hu n)⟫) atTop
        (𝓝 ⟪Jv E (b := fun _ => 0) continuous_const hA hw, Z⟫) := tendsto_const_nhds.inner hl
    have h6 : Tendsto (fun n => mv b (((hu n).memLp 2).toLp (u n))) atTop
        (𝓝 (mv b ((((√E)⁻¹ : ℝ) : ℂ) • cn d F Z))) := by
      have h7 := (((mv (F := F) b).continuous.tendsto _).comp
        ((((cn d F).continuous.tendsto _).comp hl).const_smul (((√E)⁻¹ : ℝ) : ℂ)))
      refine h7.congr fun n => ?_
      rw [Function.comp_apply, Function.comp_apply, cn_Jv, smul_smul, Complex.ofReal_inv,
        inv_mul_cancel₀ hsc, one_smul]
    have h8 := tendsto_nhds_unique h4 ((h5.add (tendsto_const_nhds (x := mv b w').inner h6)).congr
      fun n => (inner_Jb hb hA hw (hu n)).symm)
    have h9 := weak_eq E (Jv_mem E (b := fun _ => 0) continuous_const hA hw) f
    rw [← hZ, cn_Jv, inner_smul_left, Complex.conj_ofReal] at h9
    rw [hY', h8, h9, cn_Jv, inner_smul_left, Complex.conj_ofReal, inner_add_right, mul_add, mv_sym hb]
    congr 1
    rw [Rm, smul_apply, ContinuousLinearMap.comp_apply, ← hZ, map_smul, map_smul, map_smul, map_smul,
      inner_smul_right, inner_smul_right, ← mul_assoc]
    congr 1
    rw [Complex.ofReal_inv, Complex.ofReal_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ (by exact_mod_cast hE.ne'),
      eq_comm, inv_mul_eq_iff_eq_mul₀ hsc, ← Complex.ofReal_mul, mul_self_sqrt hE.le]
  rw [Rm, smul_apply, ContinuousLinearMap.comp_apply, h3, cn_Qb, Rm, smul_apply, ContinuousLinearMap.comp_apply]

/-- for `K = v Rm E 0 v` and `S = v Rm E (c v) v`: `S (1 + c² K) = K` -/
theorem Sv_res {E : ℝ} (hE : 0 < E) {v : Rd d → ℝ} (hv : Bc v) (c : ℝ) {A : Fin d → Rd d → F →L[ℂ] F}
    (hA : Fl A) (g : Lp F 2 (volume : Measure (Rd d))) :
    Sv v E (fun x => c * v x) A (g + ((c ^ 2 : ℝ) : ℂ) • Sv v E (fun _ => 0) A g)
      = Sv v E (fun _ => 0) A g := by
  have h1 := Rm_res hE (hv.const_mul c) hA (mv v g)
  rw [mv_const_mul hv, mv_const_mul hv, map_smul, smul_smul, ← Complex.ofReal_mul, ← sq] at h1
  rw [Sv_apply v E _ A g, Sv_apply, map_add, map_smul, h1]

/-- the eigenvalues of `S` -/
theorem Sv_eig {E : ℝ} (hE : 0 < E) {v : Rd d → ℝ} (hv : Bc v) (c : ℝ) {A : Fin d → Rd d → F →L[ℂ] F}
    (hA : Fl A) {g : Lp F 2 (volume : Measure (Rd d))} {μ : ℝ} (hμ : 0 ≤ μ)
    (hg : Sv v E (fun _ => 0) A g = ((μ : ℝ) : ℂ) • g) :
    Sv v E (fun x => c * v x) A g = ((μ / (1 + c ^ 2 * μ) : ℝ) : ℂ) • g := by
  have h1 := Sv_res hE hv c hA g
  have h0 : (0 : ℝ) < 1 + c ^ 2 * μ := by positivity
  rw [hg, smul_smul, ← Complex.ofReal_mul] at h1
  have h2 : g + ((c ^ 2 * μ : ℝ) : ℂ) • g = ((1 + c ^ 2 * μ : ℝ) : ℂ) • g := by
    rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  rw [h2, map_smul] at h1
  have h3 : Sv v E (fun x => c * v x) A g
      = (((1 + c ^ 2 * μ)⁻¹ : ℝ) : ℂ) • (((1 + c ^ 2 * μ : ℝ) : ℂ) • Sv v E (fun x => c * v x) A g) := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h0.ne', Complex.ofReal_one, one_smul]
  rw [h3, h1, smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]

end

end BeatLieb.Mag
