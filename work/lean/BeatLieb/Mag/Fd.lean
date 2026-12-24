module

public import BeatLieb.Mag.Jt
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Magnetic fields and the resolvent of the form

`A_j` is symmetric, strongly measurable and `|A_j|²` is integrable on compact sets. `Jm E b A` is the space
of the jets of test functions in `L²`, `Pm` the projection onto its closure, and
`Rm = E⁻¹ ι* Pm ι`, where `ι*` takes the first component. So `Rm` is the resolvent of the form
`‖D u‖² + ‖b u‖² + E ‖u‖²`; it is defined without operator domains.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory
open scoped ContDiff InnerProduct ENNReal

noncomputable section

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the fields: symmetric, measurable, square integrable on compact sets -/
structure Fl (A : Fin d → Rd d → F →L[ℂ] F) : Prop where
  sa : Sa A
  ms : ∀ j, AEStronglyMeasurable (A j) volume
  li : ∀ j, LocallyIntegrable (fun x => ‖A j x‖ ^ 2) volume

theorem fl_zero : Fl (0 : Fin d → Rd d → F →L[ℂ] F) where
  sa := fun j x y z => by simp
  ms := fun j => aestronglyMeasurable_zero
  li := fun j => by simpa using (locallyIntegrable_zero : LocallyIntegrable (fun _ : Rd d => (0 : ℝ)) volume)

/-- no field, scalar functions -/
abbrev Z0 (d : ℕ) : Fin d → Rd d → ℂ →L[ℂ] ℂ := 0

/-! ### Test functions -/

section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {u v : Rd d → W}

theorem Ts.cont (hu : Ts u) : Continuous u := hu.sm.continuous

theorem Ts.memLp (hu : Ts u) (p : ℝ≥0∞) : MemLp u p volume := hu.cont.memLp_of_hasCompactSupport hu.cs

theorem Ts.pt (hu : Ts u) (j : Fin d) : Ts (pt j u) := by
  refine ⟨?_, ?_⟩
  · exact (hu.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · refine hu.cs.fderiv (𝕜 := ℝ) |>.comp_left (g := fun T => T (EuclideanSpace.single j 1)) ?_
    simp

theorem Ts.add (hu : Ts u) (hv : Ts v) : Ts (u + v) := ⟨hu.sm.add hv.sm, hu.cs.add hv.cs⟩

theorem ts_zero : Ts (0 : Rd d → W) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem pt_add (hu : Ts u) (hv : Ts v) (j : Fin d) (x : Rd d) : Mag.pt j (u + v) x = Mag.pt j u x + Mag.pt j v x := by
  rw [Mag.pt, fderiv_add (hu.diff x) (hv.diff x)]; rfl

theorem Ts.smul {u : Rd d → F} (c : ℂ) (hu : Ts u) : Ts (c • u) :=
  ⟨contDiff_const.smul hu.sm, hu.cs.smul_left (f := fun _ => c)⟩

theorem pt_smul {u : Rd d → F} (c : ℂ) (hu : Ts u) (j : Fin d) (x : Rd d) :
    Mag.pt j (c • u) x = c • Mag.pt j u x := by
  rw [Mag.pt, fderiv_const_smul (hu.diff x)]; rfl

end

/-! ### Jets are in `L²` -/

theorem memLp_Au {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A) {u : Rd d → F} (hu : Ts u) (j : Fin d) :
    MemLp (fun x => A j x (u x)) 2 volume := by
  have hK : IsCompact (tsupport u) := hu.cs.isCompact
  have h1 : MemLp (A j) 2 (volume.restrict (tsupport u)) :=
    (memLp_two_iff_integrable_sq_norm (hA.ms j).restrict).2 ((hA.li j).integrableOn_isCompact hK)
  have h2 : MemLp ((tsupport u).indicator (A j)) 2 volume :=
    (memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet).2 h1
  obtain ⟨C, hC⟩ := hu.cont.bounded_above_of_compact_support hu.cs
  refine h2.of_le_mul (c := C) ?_ (Eventually.of_forall fun x => ?_)
  · exact (ContinuousLinearMap.id ℂ (F →L[ℂ] F)).aestronglyMeasurable_comp₂ (hA.ms j)
      hu.cont.aestronglyMeasurable
  · by_cases hx : x ∈ tsupport u
    · rw [Set.indicator_of_mem hx, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, map_zero, norm_zero, norm_zero,
        mul_zero]

theorem memLp_jt (E : ℝ) {b : Rd d → ℝ} (hb : Continuous b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)
    {u : Rd d → F} (hu : Ts u) : MemLp (jt E b A u) 2 volume := by
  refine MemLp.of_eval_piLp fun k => ?_
  match k with
  | none => exact (hu.memLp 2).const_smul ((√E : ℝ) : ℂ)
  | some none =>
    exact ((Complex.continuous_ofReal.comp hb).smul hu.cont).memLp_of_hasCompactSupport hu.cs.smul_left
  | some (some j) => exact ((hu.pt j).memLp 2).sub ((memLp_Au hA hu j).const_smul Complex.I)

/-- the jet as an element of `L²` -/
def Jv (E : ℝ) {b : Rd d → ℝ} (hb : Continuous b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)
    {u : Rd d → F} (hu : Ts u) : Lp (Jt F d) 2 (volume : Measure (Rd d)) := (memLp_jt E hb hA hu).toLp _

theorem Jv_ae (E : ℝ) {b : Rd d → ℝ} (hb : Continuous b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)
    {u : Rd d → F} (hu : Ts u) : Jv E hb hA hu =ᵐ[volume] jt E b A u := MemLp.coeFn_toLp _

/-- the jets of test functions -/
def Jm (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F) :
    Submodule ℂ (Lp (Jt F d) 2 (volume : Measure (Rd d))) where
  carrier := {Z | ∃ u, Ts u ∧ Z =ᵐ[volume] jt E b A u}
  add_mem' := by
    rintro Z Z' ⟨u, hu, h⟩ ⟨u', hu', h'⟩
    refine ⟨u + u', hu.add hu', ?_⟩
    filter_upwards [h, h', Lp.coeFn_add Z Z'] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
    refine PiLp.ext fun k => ?_
    match k with
    | none => simp [smul_add]
    | some none => simp [smul_add]
    | some (some j) =>
      simp only [PiLp.add_apply, jt_some_some, Dm, pt_add hu hu', Pi.add_apply, map_add, smul_add]
      abel
  zero_mem' := by
    refine ⟨0, ts_zero, ?_⟩
    filter_upwards [Lp.coeFn_zero (Jt F d) 2 (volume : Measure (Rd d))] with x h1
    rw [h1]
    refine PiLp.ext fun k => ?_
    match k with
    | none => simp
    | some none => simp
    | some (some j) => simp [Dm, Mag.pt]
  smul_mem' := by
    rintro c Z ⟨u, hu, h⟩
    refine ⟨c • u, hu.smul c, ?_⟩
    filter_upwards [h, Lp.coeFn_smul c Z] with x h1 h3
    rw [h3, Pi.smul_apply, h1]
    refine PiLp.ext fun k => ?_
    match k with
    | none => simp [smul_comm c]
    | some none => simp [smul_comm c]
    | some (some j) =>
      simp only [PiLp.smul_apply, jt_some_some, Dm, pt_smul c hu, Pi.smul_apply, map_smul, smul_sub,
        smul_comm c Complex.I]

theorem Jv_mem (E : ℝ) {b : Rd d → ℝ} (hb : Continuous b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)
    {u : Rd d → F} (hu : Ts u) : Jv E hb hA hu ∈ Jm E b A := ⟨u, hu, Jv_ae E hb hA hu⟩

variable (F d) in
/-- the first component -/
def cn : Lp (Jt F d) 2 (volume : Measure (Rd d)) →L[ℂ] Lp F 2 (volume : Measure (Rd d)) :=
  (PiLp.proj 2 (fun _ : Kx d => F) none : Jt F d →L[ℂ] F).compLpL 2 volume

theorem cn_ae (Z : Lp (Jt F d) 2 (volume : Measure (Rd d))) : cn d F Z =ᵐ[volume] fun x => Z x none :=
  ContinuousLinearMap.coeFn_compLpL _ Z

variable [CompleteSpace F]

/-- the projection onto the closure of the jets -/
def Pm (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F) :
    Lp (Jt F d) 2 (volume : Measure (Rd d)) →L[ℂ] Lp (Jt F d) 2 (volume : Measure (Rd d)) :=
  (Jm E b A).topologicalClosure.starProjection

/-- `Pm ι f` -/
def Zm (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F) :
    Lp F 2 (volume : Measure (Rd d)) →L[ℂ] Lp (Jt F d) 2 (volume : Measure (Rd d)) :=
  Pm E b A ∘L (cn d F)†

/-- the resolvent of the form `‖D u‖² + ‖b u‖² + E ‖u‖²` -/
def Rm (E : ℝ) (b : Rd d → ℝ) (A : Fin d → Rd d → F →L[ℂ] F) :
    Lp F 2 (volume : Measure (Rd d)) →L[ℂ] Lp F 2 (volume : Measure (Rd d)) :=
  ((E⁻¹ : ℝ) : ℂ) • (cn d F ∘L Zm E b A)

section
variable (E : ℝ) {b : Rd d → ℝ} (hb : Continuous b) {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)

theorem Pm_sym (Y Z : Lp (Jt F d) 2 (volume : Measure (Rd d))) : ⟪Pm E b A Y, Z⟫ = ⟪Y, Pm E b A Z⟫ :=
  Submodule.inner_starProjection_left_eq_right _ _ _

theorem Pm_J {Z : Lp (Jt F d) 2 (volume : Measure (Rd d))} (hZ : Z ∈ Jm E b A) : Pm E b A Z = Z :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.le_topologicalClosure _ hZ)

theorem Pm_Zm (f : Lp F 2 (volume : Measure (Rd d))) : Pm E b A (Zm E b A f) = Zm E b A f :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)

/-- the weak equation -/
theorem weak_eq {Z : Lp (Jt F d) 2 (volume : Measure (Rd d))} (hZ : Z ∈ Jm E b A)
    (f : Lp F 2 (volume : Measure (Rd d))) : ⟪Z, Zm E b A f⟫ = ⟪cn d F Z, f⟫ := by
  rw [Zm, ContinuousLinearMap.comp_apply, ← Pm_sym, Pm_J E hZ, ContinuousLinearMap.adjoint_inner_right]

theorem Zm_sym (f g : Lp F 2 (volume : Measure (Rd d))) :
    ⟪cn d F (Zm E b A f), g⟫ = ⟪f, cn d F (Zm E b A g)⟫ :=
  ((ContinuousLinearMap.adjoint_inner_right (cn d F) (Zm E b A f) g).symm.trans
    (Pm_sym E _ _)).trans (ContinuousLinearMap.adjoint_inner_left (cn d F) (Zm E b A g) f)

theorem Rm_sym (f g : Lp F 2 (volume : Measure (Rd d))) : ⟪Rm E b A f, g⟫ = ⟪f, Rm E b A g⟫ := by
  rw [Rm, smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact congrArg _ (Zm_sym E f g)

variable {E}

theorem inner_Rm (f : Lp F 2 (volume : Measure (Rd d))) :
    ⟪f, Rm E b A f⟫ = ((E⁻¹ * ‖Zm E b A f‖ ^ 2 : ℝ) : ℂ) := by
  rw [Rm, smul_apply, inner_smul_right, Complex.ofReal_mul]
  congr 1
  have h1 : ⟪Zm E b A f, Zm E b A f⟫ = ((‖Zm E b A f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪Zm E b A f, Zm E b A f⟫ = ⟪ContinuousLinearMap.adjoint (cn d F) f, Pm E b A (Zm E b A f)⟫ := Pm_sym E _ _
  rw [Pm_Zm, ContinuousLinearMap.adjoint_inner_left] at h2
  exact h2.symm.trans h1

omit [CompleteSpace F] in
variable (E) in
theorem cn_Jv {u : Rd d → F} (hu : Ts u) :
    cn d F (Jv E hb hA hu) = ((√E : ℝ) : ℂ) • (hu.memLp 2).toLp u := by
  refine Lp.ext ?_
  filter_upwards [cn_ae (Jv E hb hA hu), Jv_ae E hb hA hu, (hu.memLp 2).coeFn_toLp,
    Lp.coeFn_smul ((√E : ℝ) : ℂ) ((hu.memLp 2).toLp u)] with x h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, h3, jt_none]

/-- the variational inequality -/
theorem abs_inner_le (hE : 0 < E) {u : Rd d → F} (hu : Ts u) (f : Lp F 2 (volume : Measure (Rd d))) :
    ‖⟪(hu.memLp 2).toLp u, f⟫‖ ^ 2 ≤ ‖Jv E hb hA hu‖ ^ 2 * (⟪f, Rm E b A f⟫).re := by
  have h1 := cn_Jv E hb hA hu
  have h2 := weak_eq E (Jv_mem E hb hA hu) f
  rw [h1, inner_smul_left, Complex.conj_ofReal] at h2
  have h3 : √E * ‖⟪(hu.memLp 2).toLp u, f⟫‖ ≤ ‖Jv E hb hA hu‖ * ‖Zm E b A f‖ := by
    rw [← abs_of_nonneg (sqrt_nonneg E), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, ← h2]
    exact norm_inner_le_norm _ _
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, mul_pow, sq_sqrt hE.le] at h4
  rw [inner_Rm, Complex.ofReal_re]
  rw [mul_comm E⁻¹, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hE]
  linarith

end

end

end BeatLieb.Mag
