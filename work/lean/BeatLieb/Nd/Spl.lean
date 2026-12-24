module

public import BeatLieb.Nd.Fam
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The splitting `ℝ^(m+k) = ℝ^m × ℝ^k`

`p1 x`, `p2 x` are the first `m` and the last `k` coordinates, `jn y z` is the point with these
coordinates. Products `ρ(p1 x) ψ(p2 x)` of test functions are test functions.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

noncomputable section

variable {m k : ℕ}

/-- `ℝ^(m+k) = ℝ^m × ℝ^k` -/
def spl : Eu (m + k) ≃L[ℝ] Eu m × Eu k := EuclideanSpace.finAddEquivProd

/-- the first `m` coordinates -/
def p1 (x : Eu (m + k)) : Eu m := (spl x).1

/-- the last `k` coordinates -/
def p2 (x : Eu (m + k)) : Eu k := (spl x).2

/-- the point with given coordinates -/
def jn (y : Eu m) (z : Eu k) : Eu (m + k) := spl.symm (y, z)

@[simp] theorem p1_jn (y : Eu m) (z : Eu k) : p1 (jn y z) = y := by simp [p1, jn]
@[simp] theorem p2_jn (y : Eu m) (z : Eu k) : p2 (jn y z) = z := by simp [p2, jn]
@[simp] theorem jn_p (x : Eu (m + k)) : jn (p1 x) (p2 x) = x := by simp [p1, p2, jn]

theorem jn_add (y y' : Eu m) (z z' : Eu k) : jn (y + y') (z + z') = jn y z + jn y' z' := by
  simp only [jn, ← map_add, Prod.mk_add_mk]

theorem jn_sub (y y' : Eu m) (z : Eu k) : jn (y - y') z = jn y z - jn y' 0 := by
  simp only [jn, ← map_sub, Prod.mk_sub_mk, sub_zero]

theorem p1_add (x x' : Eu (m + k)) : p1 (x + x') = p1 x + p1 x' := by simp [p1]
theorem p2_add (x x' : Eu (m + k)) : p2 (x + x') = p2 x + p2 x' := by simp [p2]
theorem p1_sub (x x' : Eu (m + k)) : p1 (x - x') = p1 x - p1 x' := by simp [p1]
theorem p2_sub (x x' : Eu (m + k)) : p2 (x - x') = p2 x - p2 x' := by simp [p2]

theorem cd_p1 : ContDiff ℝ ∞ (p1 : Eu (m + k) → Eu m) := contDiff_fst.comp spl.contDiff
theorem cd_p2 : ContDiff ℝ ∞ (p2 : Eu (m + k) → Eu k) := contDiff_snd.comp spl.contDiff

theorem cd_jn : ContDiff ℝ ∞ (fun p : Eu m × Eu k => jn p.1 p.2) := spl.symm.contDiff

@[fun_prop] theorem cont_p1 : Continuous (p1 : Eu (m + k) → Eu m) := cd_p1.continuous
@[fun_prop] theorem cont_p2 : Continuous (p2 : Eu (m + k) → Eu k) := cd_p2.continuous

@[fun_prop] theorem cont_jn {X : Type*} [TopologicalSpace X] {f : X → Eu m} {g : X → Eu k}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => jn (f x) (g x) :=
  spl.symm.continuous.comp (hf.prodMk hg)

theorem mp_spl : MeasurePreserving (spl : Eu (m + k) → Eu m × Eu k) volume volume := by
  have h1 := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := m) (n := k)).symm).measurePreserving
  have h2 := (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) (ι := Fin m) (κ := Fin k) 2
    fun _ => ℝ).measurePreserving
  exact (WithLp.volume_preserving_ofLp (Eu m) (Eu k)).comp (h2.comp h1)

/-- Fubini -/
theorem int_jn {f : Eu (m + k) → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ y, ∫ z, f (jn y z) := by
  have he : MeasurableEmbedding (spl : Eu (m + k) → Eu m × Eu k) :=
    spl.toHomeomorph.measurableEmbedding
  have h1 : ∀ x, f x = (fun p : Eu m × Eu k => f (jn p.1 p.2)) (spl x) := fun x => by
    change f x = f (jn (p1 x) (p2 x)); rw [jn_p]
  have h2 : Integrable (fun p : Eu m × Eu k => f (jn p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← mp_spl.integrable_comp_emb he]
    exact hf.congr (Eventually.of_forall h1)
  rw [integral_congr_ae (Eventually.of_forall h1),
    mp_spl.integral_comp he fun p : Eu m × Eu k => f (jn p.1 p.2),
    Measure.volume_eq_prod, integral_prod _ h2]

theorem jn_eb_l (i : Fin m) : jn (eb i) (0 : Eu k) = eb (Fin.castAdd k i) := by
  rw [jn, ContinuousLinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · ext a
    change (eb i : Eu m) a = (eb (Fin.castAdd k i) : Eu (m + k)) (Fin.castAdd k a)
    simp [eb, Fin.ext_iff]
  · ext a
    change (0 : ℝ) = (eb (Fin.castAdd k i) : Eu (m + k)) (Fin.natAdd m a)
    have : Fin.natAdd m a ≠ Fin.castAdd k i := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [eb, this]

theorem jn_eb_r (j : Fin k) : jn (0 : Eu m) (eb j) = eb (Fin.natAdd m j) := by
  rw [jn, ContinuousLinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · ext a
    change (0 : ℝ) = (eb (Fin.natAdd m j) : Eu (m + k)) (Fin.castAdd k a)
    have : Fin.castAdd k a ≠ Fin.natAdd m j := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [eb, this]
  · ext a
    change (eb j : Eu k) a = (eb (Fin.natAdd m j) : Eu (m + k)) (Fin.natAdd m a)
    simp [eb, Fin.ext_iff]

/-! ### Slices -/

theorem hasFDerivAt_jn_l (y : Eu m) (z : Eu k) :
    HasFDerivAt (fun y => jn y z) (((spl (m := m) (k := k)).symm : Eu m × Eu k →L[ℝ] Eu (m + k)) ∘L
      ContinuousLinearMap.inl ℝ (Eu m) (Eu k)) y :=
  (spl (m := m) (k := k)).symm.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y z)

theorem hasFDerivAt_jn_r (y : Eu m) (z : Eu k) :
    HasFDerivAt (fun z => jn y z) (((spl (m := m) (k := k)).symm : Eu m × Eu k →L[ℝ] Eu (m + k)) ∘L
      ContinuousLinearMap.inr ℝ (Eu m) (Eu k)) z :=
  (spl (m := m) (k := k)).symm.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)

theorem pdv_l {f : Eu (m + k) → ℝ} (hf : Differentiable ℝ f) (i : Fin m) (y : Eu m) (z : Eu k) :
    pdv (Fin.castAdd k i) f (jn y z) = pdv i (fun y => f (jn y z)) y := by
  have h1 := HasFDerivAt.comp (g := f) (f := fun y => jn y z) y (hf (jn y z)).hasFDerivAt
    (hasFDerivAt_jn_l y z)
  have h2 : fderiv ℝ (fun y => f (jn y z)) y = _ := h1.fderiv
  rw [pdv, pdv, h2, ← jn_eb_l]
  rfl

theorem pdv_r {f : Eu (m + k) → ℝ} (hf : Differentiable ℝ f) (j : Fin k) (y : Eu m) (z : Eu k) :
    pdv (Fin.natAdd m j) f (jn y z) = pdv j (fun z => f (jn y z)) z := by
  have h1 := HasFDerivAt.comp (g := f) (f := fun z => jn y z) z (hf (jn y z)).hasFDerivAt
    (hasFDerivAt_jn_r y z)
  have h2 : fderiv ℝ (fun z => f (jn y z)) z = _ := h1.fderiv
  rw [pdv, pdv, h2, ← jn_eb_r]
  rfl

theorem cd_jn_l (z : Eu k) : ContDiff ℝ ∞ fun y : Eu m => jn y z :=
  (cd_jn (m := m) (k := k)).comp (f := fun y : Eu m => (y, z)) (contDiff_id.prodMk contDiff_const)

theorem cd_jn_r (y : Eu m) : ContDiff ℝ ∞ fun z : Eu k => jn y z :=
  (cd_jn (m := m) (k := k)).comp (f := fun z : Eu k => (y, z)) (contDiff_const.prodMk contDiff_id)

theorem TF.sl_l {f : Eu (m + k) → ℝ} (hf : TF f) (z : Eu k) : TF fun y => f (jn y z) := by
  refine ⟨hf.sm.comp (cd_jn_l z), ?_⟩
  refine HasCompactSupport.intro (hf.cs.isCompact.image cont_p1) fun y hy => ?_
  by_contra h
  exact hy ⟨jn y z, subset_tsupport _ h, p1_jn y z⟩

theorem TF.sl_r {f : Eu (m + k) → ℝ} (hf : TF f) (y : Eu m) : TF fun z => f (jn y z) := by
  refine ⟨hf.sm.comp (cd_jn_r y), ?_⟩
  refine HasCompactSupport.intro (hf.cs.isCompact.image cont_p2) fun z hz => ?_
  by_contra h
  exact hz ⟨jn y z, subset_tsupport _ h, p2_jn y z⟩

/-! ### Products -/

/-- `(ρ ⊗ ψ)(x) = ρ(p1 x) ψ(p2 x)` -/
def tn (ρ : Eu m → ℝ) (ψ : Eu k → ℝ) (x : Eu (m + k)) : ℝ := ρ (p1 x) * ψ (p2 x)

theorem tn_jn (ρ : Eu m → ℝ) (ψ : Eu k → ℝ) (y : Eu m) (z : Eu k) :
    tn ρ ψ (jn y z) = ρ y * ψ z := by rw [tn, p1_jn, p2_jn]

theorem TF.tn {ρ : Eu m → ℝ} {ψ : Eu k → ℝ} (hρ : TF ρ) (hψ : TF ψ) : TF (tn ρ ψ) := by
  refine ⟨(hρ.sm.comp cd_p1).mul (hψ.sm.comp cd_p2), ?_⟩
  refine HasCompactSupport.intro ((hρ.cs.isCompact.prod hψ.cs.isCompact).image
    (f := fun p : Eu m × Eu k => jn p.1 p.2) (by fun_prop)) fun x hx => ?_
  by_contra h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  exact hx ⟨(p1 x, p2 x), ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, jn_p x⟩

theorem pdv_tn_l {ρ : Eu m → ℝ} {ψ : Eu k → ℝ} (hρ : TF ρ) (hψ : TF ψ) (i : Fin m)
    (x : Eu (m + k)) : pdv (Fin.castAdd k i) (tn ρ ψ) x = tn (pdv i ρ) ψ x := by
  rw [← jn_p x, pdv_l (hρ.tn hψ).diff, tn_jn]
  simp only [tn_jn, mul_comm _ (ψ (p2 x))]
  exact pdv_const_mul hρ _ _ _

theorem pdv_tn_r {ρ : Eu m → ℝ} {ψ : Eu k → ℝ} (hρ : TF ρ) (hψ : TF ψ) (j : Fin k)
    (x : Eu (m + k)) : pdv (Fin.natAdd m j) (tn ρ ψ) x = tn ρ (pdv j ψ) x := by
  rw [← jn_p x, pdv_r (hρ.tn hψ).diff, tn_jn]
  simp only [tn_jn]
  exact pdv_const_mul hψ _ _ _

end

end BeatLieb.V2.Nd
