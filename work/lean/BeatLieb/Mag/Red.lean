module

public import BeatLieb.Mag.Count
public import BeatLieb.Mag.Stat
public import BeatLieb.Stab
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# From smooth potentials to `V₊ ∈ L^(d/2)`, `V₋ ∈ L¹_loc`

`NA_le_of_bdM`: the bound `n ≤ C ∫ v^d` for `V = v²` with `0 ≤ v ∈ C_c^∞` and an energy `E > 0` gives
`N_A(V) ≤ C ∫ V₊^(d/2)`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory
open scoped ContDiff InnerProduct ENNReal Matrix

noncomputable section

variable {d ν : ℕ}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `ℂ^ν` -/
abbrev Cn (ν : ℕ) := EuclideanSpace ℂ (Fin ν)

/-- the bound for the potentials `v²`, `0 ≤ v ∈ C_c^∞`, at an energy `E > 0` -/
def BdM (d ν : ℕ) (C : ℝ) : Prop :=
  ∀ A : Fin d → Rd d → Cn ν →L[ℂ] Cn ν, Fl A → ∀ v : Rd d → ℝ, Ts v → (∀ x, 0 ≤ v x) → ∀ E : ℝ, 0 < E →
    ∀ (n : ℕ) (u : (Fin n → ℂ) →ₗ[ℂ] Rd d → Cn ν), (∀ c, Ts (u c)) →
      (∀ c, c ≠ 0 → En A (u c) + E * ∫ x, ‖u c x‖ ^ 2 < ∫ x, v x ^ 2 * ‖u c x‖ ^ 2) →
        (n : ℝ) ≤ C * ∫ x, v x ^ d

/-! ### Matrices as operators -/

theorem fl_of_potential {A : Fin d → Rd d → Matrix (Fin ν) (Fin ν) ℂ} (hA : IsPotential A) :
    Fl fun j x => Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (A j x) := by
  let T : Fin ν → Fin ν → Cn ν →L[ℂ] Cn ν := fun a b =>
    Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (Matrix.single a b 1)
  have h1 : ∀ j x, Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (A j x) = ∑ a, ∑ b, A j x a b • T a b := by
    intro j x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (A j x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hm : ∀ j, AEStronglyMeasurable
      (fun x => Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (A j x)) volume := fun j => by
    simp_rw [h1]
    exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => Finset.aestronglyMeasurable_fun_sum _ fun b _ =>
      (hA.measurable j a b).smul_const _
  refine ⟨fun j x y z => ?_, hm, fun j => ?_⟩
  · have h2 : star (Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (A j x))
        = Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (A j x) := by
      rw [← map_star]; congr 1; exact hA.hermitian j x
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h2]
  · -- `|A|² ≤ C ∑ |A_ab|²`
    set K : ℝ := ∑ a, ∑ b, ‖T a b‖ ^ 2 with hK
    have h3 : LocallyIntegrable (fun x => ∑ a, ∑ b, K * ‖A j x a b‖ ^ 2) (volume : Measure (Rd d)) :=
      locallyIntegrable_finsetSum _ fun a _ => locallyIntegrable_finsetSum _ fun b _ =>
        (hA.sq_loc j a b).smul K
    refine h3.mono ((hm j).norm.pow 2) (Eventually.of_forall fun x => ?_)
    have h4 : ‖Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (A j x)‖
        ≤ ∑ p : Fin ν × Fin ν, ‖T p.1 p.2‖ * ‖A j x p.1 p.2‖ := by
      rw [h1, ← Finset.univ_product_univ, Finset.sum_product]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun b _ => ?_))
      rw [norm_smul, mul_comm]
    have h5 := (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product] at h5
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    refine (h5.trans (le_of_eq ?_)).trans (le_abs_self _)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _

theorem covD_eq (A : Fin d → Rd d → Matrix (Fin ν) (Fin ν) ℂ) (j : Fin d) (u : Rd d → Cn ν) (x : Rd d) :
    covD A j u x = Dm (fun j x => Matrix.toEuclideanCLM (n := Fin ν) (𝕜 := ℂ) (A j x)) j u x := rfl

/-! ### The approximation by `0 ≤ φ ∈ C_c^∞` -/

theorem exists_phi {w : Rd d → ℝ} (hw0 : ∀ x, 0 ≤ w x) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hw : MemLp w p volume) {η : ℝ} (hη : 0 < η) : ∃ φ : Rd d → ℝ, Ts φ ∧ (∀ x, 0 ≤ φ x) ∧
      eLpNorm (fun x => φ x - w x) p volume ≤ ENNReal.ofReal η := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hw.exist_eLpNorm_sub_le hp hp1 (half_pos hη)
  set K := tsupport g with hK
  have hKc : IsCompact K := hg1.isCompact
  set m := (volume K ^ (1 / p.toReal)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmt : volume K ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hKc.measure_lt_top.ne
  set δ := η / 2 / (m + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hs : ∀ x, 0 < g x ^ 2 + δ ^ 2 := fun x => by positivity
  set φ : Rd d → ℝ := fun x => g x ^ 2 / √(g x ^ 2 + δ ^ 2) with hφ
  have h0 : ∀ x, 0 ≤ φ x := fun x => by positivity
  have h1 : Ts φ := by
    refine ⟨?_, ?_⟩
    · exact (hg2.pow 2).div (((hg2.pow 2).add contDiff_const).sqrt fun x => (hs x).ne')
        fun x => (sqrt_pos.2 (hs x)).ne'
    · refine hg1.mono' ?_
      intro x hx
      refine subset_tsupport _ ?_
      intro h2
      apply hx
      simp only [hφ, h2]; simp
  -- the distance at a point
  have h2 : ∀ x, ‖φ x - w x‖ ≤ ‖w x - g x‖ + ‖K.indicator (fun _ => δ) x‖ := by
    intro x
    have h3 : |(|g x| - w x)| ≤ |w x - g x| := by
      have := abs_abs_sub_abs_le_abs_sub (g x) (w x)
      rwa [abs_of_nonneg (hw0 x), abs_sub_comm (g x)] at this
    have h4 : |φ x - (|g x|)| ≤ ‖K.indicator (fun _ => δ) x‖ := by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos hδ0]
        set r := √(g x ^ 2 + δ ^ 2) with hr
        have hr0 : 0 < r := sqrt_pos.2 (hs x)
        have hr2 : r ^ 2 = g x ^ 2 + δ ^ 2 := sq_sqrt (hs x).le
        have hr1 : |g x| ≤ r := by
          rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
        have hr3 : r ≤ |g x| + δ := by
          rw [hr, sqrt_le_left (by positivity)]
          nlinarith [abs_nonneg (g x), sq_abs (g x), mul_nonneg (abs_nonneg (g x)) hδ0.le]
        have h5 : φ x - |g x| = -(|g x| * (r - |g x|) / r) := by
          have : g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
          simp only [hφ]
          rw [← hr, this]; field_simp; ring
        rw [h5, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hr0.le),
          div_le_iff₀ hr0]
        nlinarith [abs_nonneg (g x)]
      · have h5 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [Set.indicator_of_notMem hx, norm_zero]
        simp only [hφ, h5]; simp
    calc ‖φ x - w x‖ = |(φ x - |g x|) + (|g x| - w x)| := by rw [Real.norm_eq_abs]; congr 1; ring
      _ ≤ |φ x - (|g x|)| + |(|g x| - w x)| := abs_add_le _ _
      _ ≤ _ := by rw [add_comm, Real.norm_eq_abs (w x - g x)]; exact add_le_add h3 h4
  have hgm : MemLp g p (volume : Measure (Rd d)) := hg2.continuous.memLp_of_hasCompactSupport hg1
  have hi : AEStronglyMeasurable (K.indicator fun _ : Rd d => δ) volume :=
    aestronglyMeasurable_const.indicator hKc.isClosed.measurableSet
  refine ⟨φ, h1, h0, ?_⟩
  have h3 : eLpNorm (fun x => φ x - w x) p volume
      ≤ eLpNorm (fun x => ‖w x - g x‖ + ‖K.indicator (fun _ => δ) x‖) p volume := by
    refine eLpNorm_mono ((h1.memLp p).sub hw).aestronglyMeasurable fun x => (h2 x).trans (le_abs_self _)
  refine h3.trans ((eLpNorm_add_le hp1).trans ?_)
  have e1 : eLpNorm (fun x => ‖w x - g x‖) p volume = eLpNorm (w - g) p volume :=
    eLpNorm_norm _ (hw.sub hgm).aestronglyMeasurable
  rw [e1, eLpNorm_norm _ hi]
  have h4 : eLpNorm (K.indicator fun _ : Rd d => δ) p volume ≤ ENNReal.ofReal (η / 2) := by
    refine (eLpNorm_indicator_const_le (s := K) δ p hKc.isClosed.measurableSet.nullMeasurableSet).trans ?_
    rw [← ENNReal.ofReal_toReal hmt, ← hm, Real.eNorm_eq_ofReal hδ0.le, ← ENNReal.ofReal_mul hδ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hg3 h4
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### The bound for `V = w²`, `0 ≤ w ∈ L^d` -/

section
variable {n : ℕ}

/-- a linear map with values in `L^p` -/
def lpL {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (K : (Fin n → ℂ) → Rd d → F) (ha : ∀ c c', K (c + c') = K c + K c')
    (hs : ∀ (r : ℂ) c, K (r • c) = r • K c) (h : ∀ c, MemLp (K c) p volume) :
    (Fin n → ℂ) →ₗ[ℂ] Lp F p (volume : Measure (Rd d)) where
  toFun c := (h c).toLp _
  map_add' c c' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [ha])
  map_smul' r c := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [hs])

theorem int_pow {w : Rd d → ℝ} (hd : 0 < d) (hw0 : ∀ x, 0 ≤ w x) (hw : MemLp w d volume) :
    ∫ x, w x ^ d = (eLpNorm w d volume).toReal ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ ∫ x, ‖w x‖ ^ (d : ℝ) := integral_nonneg fun x => rpow_nonneg (norm_nonneg _) _
  have h1 : ∫ x, w x ^ d = ∫ x, ‖w x‖ ^ (d : ℝ) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      change w x ^ d = ‖w x‖ ^ (d : ℝ)
      rw [rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (hw0 x)])
  have hd1 : ((d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [h1, hw.eLpNorm_eq_integral_rpow_norm hd1 (ENNReal.natCast_ne_top d), ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (rpow_nonneg h0 _), ← rpow_natCast, ← rpow_mul h0,
    inv_mul_cancel₀ hd0.ne', rpow_one]

theorem count_w (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) (hB : BdM d ν C)
    {A : Fin d → Rd d → Cn ν →L[ℂ] Cn ν} (hA : Fl A) {w : Rd d → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : MemLp w d volume) (u : (Fin n → ℂ) →ₗ[ℂ] Rd d → Cn ν) (hu : ∀ c, Ts (u c))
    (hlt : ∀ c, c ≠ 0 → En A (u c) < ∫ x, w x ^ 2 * ‖u c x‖ ^ 2) : (n : ℝ) ≤ C * ∫ x, w x ^ d := by
  have hd1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (2 : ℝ≥0∞) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  -- the second exponent in Hölder's inequality
  let q : ℝ≥0∞ := (2⁻¹ - (d : ℝ≥0∞)⁻¹)⁻¹
  have hq : ENNReal.HolderTriple d q 2 :=
    ⟨by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_inv.mpr hd2)]⟩
  have hq1 : Fact (1 ≤ q) := ⟨by
    rw [ENNReal.one_le_inv]
    exact tsub_le_self.trans (by norm_num)⟩
  -- products with functions in `L^d`
  have hmul : ∀ f : Rd d → ℝ, MemLp f d volume → ∀ c, MemLp (fun x => ((f x : ℝ) : ℂ) • u c x) 2 volume :=
    fun f hf c => MemLp.smul (hf.ofReal (K := ℂ)) ((hu c).memLp q)
  have hma : ∀ (f : Rd d → ℝ) (c c' : Fin n → ℂ), (fun x => ((f x : ℝ) : ℂ) • u (c + c') x)
      = (fun x => ((f x : ℝ) : ℂ) • u c x) + fun x => ((f x : ℝ) : ℂ) • u c' x := fun f c c' => by
    funext x; rw [map_add, Pi.add_apply, Pi.add_apply, smul_add]
  have hms : ∀ (f : Rd d → ℝ) (r : ℂ) (c : Fin n → ℂ), (fun x => ((f x : ℝ) : ℂ) • u (r • c) x)
      = r • fun x => ((f x : ℝ) : ℂ) • u c x := fun f r c => by
    funext x; rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_comm]
  have hD : ∀ j c, MemLp (Dm A j (u c)) 2 volume := fun j c =>
    (memLp_jt 0 (b := fun _ => 0) continuous_const hA (hu c)).eval_piLp (some (some j))
  let LA := lpL (p := 2) (fun c x => ((w x : ℝ) : ℂ) • u c x) (hma w) (hms w) (hmul w hw)
  let LN := lpL (p := 2) (fun c => u c) (map_add u) (fun r c => map_smul u r c) fun c => (hu c).memLp 2
  let LB : Fin d → (Fin n → ℂ) →ₗ[ℂ] Lp (Cn ν) 2 (volume : Measure (Rd d)) := fun j =>
    lpL (p := 2) (fun c => Dm A j (u c)) (fun c c' => by
        funext x
        rw [map_add, Pi.add_apply, Dm, Dm, Dm, pt_add (hu c) (hu c'), Pi.add_apply, map_add, smul_add]
        abel)
      (fun r c => by
        funext x
        rw [map_smul, Pi.smul_apply, Dm, Dm, pt_smul r (hu c), Pi.smul_apply, map_smul, smul_sub,
          smul_comm r Complex.I]) (hD j)
  have nA : ∀ (f : Rd d → ℝ) (hf : MemLp f d volume) c, ‖(hmul f hf c).toLp _‖ ^ 2
      = ∫ x, f x ^ 2 * ‖u c x‖ ^ 2 := fun f hf c => by
    rw [norm_sq_toLp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖((f x : ℝ) : ℂ) • u c x‖ ^ 2 = _
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have nN : ∀ c, ‖LN c‖ ^ 2 = ∫ x, ‖u c x‖ ^ 2 := fun c =>
    norm_sq_toLp ((hu c).memLp 2)
  have nB : ∀ c, ∑ j, ‖LB j c‖ ^ 2 = En A (u c) := fun c => by
    rw [En, integral_finsetSum _ fun j _ => int_sq (hD j c)]
    exact Finset.sum_congr rfl fun j _ => norm_sq_toLp (hD j c)
  obtain ⟨ε, hε, E, hE, hst⟩ := BeatLieb.stab LA LN LB fun c hc => by
    rw [nB]
    exact (hlt c hc).trans_eq (nA w hw c).symm
  -- `‖u c‖_q ≤ T ‖c‖`
  let T : (Fin n → ℂ) →L[ℂ] Lp (Cn ν) q (volume : Measure (Rd d)) := LinearMap.toContinuousLinearMap
    (lpL (p := q) (fun c => u c) (map_add u) (fun r c => map_smul u r c) fun c => (hu c).memLp q)
  have hT : ∀ c, (eLpNorm (u c) q volume).toReal ≤ ‖T‖ * ‖c‖ := fun c => by
    have h1 := T.le_opNorm c
    have h2 : ‖T c‖ = (eLpNorm (u c) q volume).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((hu c).memLp q).coeFn_toLp)
    rwa [h2] at h1
  set a := (eLpNorm w d volume).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have key : ∀ η : ℝ, 0 < η → η * ‖T‖ ≤ ε → (n : ℝ) ≤ C * (a + η) ^ d := by
    intro η hη hηT
    obtain ⟨φ, h1, h2, h3⟩ := exists_phi hw0 hd1 (ENNReal.natCast_ne_top d) hw hη
    have hφm := h1.memLp (d : ℝ≥0∞)
    have h4 := hst (lpL (p := 2) (fun c x => ((φ x : ℝ) : ℂ) • u c x) (hma φ) (hms φ) (hmul φ hφm))
      fun c => by
        have e1 : lpL (p := 2) (fun c x => ((φ x : ℝ) : ℂ) • u c x) (hma φ) (hms φ) (hmul φ hφm) c - LA c
            = (hmul (fun x => φ x - w x) (hφm.sub hw) c).toLp _ := by
          change (hmul φ hφm c).toLp _ - (hmul w hw c).toLp _ = _
          rw [← MemLp.toLp_sub]
          refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
          change ((φ x : ℝ) : ℂ) • u c x - ((w x : ℝ) : ℂ) • u c x = ((φ x - w x : ℝ) : ℂ) • u c x
          rw [Complex.ofReal_sub, sub_smul]
        rw [e1, Lp.norm_toLp]
        have e2 : eLpNorm (fun x => ((φ x - w x : ℝ) : ℂ) • u c x) 2 volume
            ≤ ENNReal.ofReal η * eLpNorm (u c) q volume := by
          have e3 := eLpNorm_smul_le_mul_eLpNorm (p := d) (q := q) (r := 2)
            ((hφm.sub hw).ofReal (K := ℂ)).aestronglyMeasurable (hu c).cont.aestronglyMeasurable
          refine e3.trans (mul_le_mul_left ?_ _)
          refine le_trans (le_of_eq ?_) h3
          refine eLpNorm_congr_norm_ae ((hφm.sub hw).ofReal (K := ℂ)).aestronglyMeasurable
            (hφm.sub hw).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
          exact Complex.norm_real _
        have e4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((hu c).memLp q).eLpNorm_ne_top) e2
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le] at e4
        calc _ ≤ η * (‖T‖ * ‖c‖) := e4.trans (mul_le_mul_of_nonneg_left (hT c) hη.le)
          _ = η * ‖T‖ * ‖c‖ := by ring
          _ ≤ ε * ‖c‖ := by gcongr
    have h5 := hB A hA φ h1 h2 E hE n u hu fun c hc => by
      have h6 := h4 c hc
      rw [nB, nN] at h6
      exact h6.trans_eq (nA φ hφm c)
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [int_pow (by omega) h2 hφm]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ d
    have h7 : eLpNorm φ d volume ≤ eLpNorm w d volume + ENNReal.ofReal η := by
      have e1 : φ = w + fun x => φ x - w x := by funext x; simp
      nth_rewrite 1 [e1]
      exact (eLpNorm_add_le hd1).trans (add_le_add le_rfl h3)
    have h8 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hw.eLpNorm_ne_top, ENNReal.ofReal_ne_top⟩) h7
    rwa [ENNReal.toReal_add hw.eLpNorm_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h8
  rw [int_pow (by omega) hw0 hw, ← ha]
  have hlim : Tendsto (fun η : ℝ => C * (a + η) ^ d) (𝓝[>] 0) (𝓝 (C * (a + 0) ^ d)) := by
    have : Continuous fun η : ℝ => C * (a + η) ^ d := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  have hT0 : 0 < ε / (‖T‖ + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hT0] with η hη
  refine key η hη.1 ?_
  have h1 := hη.2
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith [hη.1, norm_nonneg T]

end

/-! ### The final form -/

/-- a bound for all linearly independent families is a bound for the dimension -/
theorem rank_boundC {X : Type*} [AddCommGroup X] [Module ℂ X] (M : Submodule ℂ X) {c : ℝ}
    (h : ∀ (n : ℕ) (u : Fin n → X), (∀ i, u i ∈ M) → LinearIndependent ℂ u →
      (n : ℝ) ≤ c) : Cardinal.toENat (Module.rank ℂ M) ≤ ((⌊c⌋₊ : ℕ) : ℕ∞) := by
  have h1 : Module.rank ℂ M ≤ (⌊c⌋₊ : ℕ) := rank_le fun s hs => by
    let e := s.equivFin.symm
    have h2 : LinearIndependent ℂ fun i => ((e i : M) : X) :=
      (hs.comp e e.injective).map' M.subtype (Submodule.ker_subtype M)
    exact Nat.le_floor (h s.card _ (fun i => (e i : M).2) h2)
  have h2 : FiniteDimensional ℂ M :=
    Module.rank_lt_aleph0_iff.mp (h1.trans_lt Cardinal.natCast_lt_aleph0)
  have h3 := Module.finrank_le_of_rank_le h1
  rw [← Module.finrank_eq_rank ℂ M, Cardinal.toENat_nat]
  exact_mod_cast h3

theorem cast_floor {c : ℝ} (hc : 0 ≤ c) {a : ℕ∞} (h : a ≤ ((⌊c⌋₊ : ℕ) : ℕ∞)) :
    (a : ℝ≥0∞) ≤ ENNReal.ofReal c := by
  calc (a : ℝ≥0∞) ≤ (((⌊c⌋₊ : ℕ) : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h
    _ = ENNReal.ofReal (⌊c⌋₊ : ℝ) := by rw [ENNReal.ofReal_natCast]; rfl
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (Nat.floor_le hc)

/-- **From smooth potentials to `V₊ ∈ L^(d/2)`, `V₋ ∈ L¹_loc`.** -/
theorem NA_le_of_bdM (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) (hB : BdM d ν C)
    {A : Fin d → Rd d → Matrix (Fin ν) (Fin ν) ℂ} (hA : IsPotential A) (V : Rd d → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (NA A V : ℝ≥0∞) ≤ ENNReal.ofReal (C * ∫ x, max (V x) 0 ^ (d / 2 : ℝ)) := by
  have hint : 0 ≤ ∫ x, max (V x) 0 ^ (d / 2 : ℝ) :=
    integral_nonneg fun _ => rpow_nonneg (le_max_right _ _) _
  refine cast_floor (mul_nonneg hC hint) (iSup₂_le fun M hM => rank_boundC M fun n f hf hli => ?_)
  -- `w = √V₊`
  set w : Rd d → ℝ := fun x => √(max (V x) 0) with hwd
  have hw0 : ∀ x, 0 ≤ w x := fun x => sqrt_nonneg _
  have hw2 : ∀ x, w x ^ 2 = max (V x) 0 := fun x => sq_sqrt (le_max_right _ _)
  have hw : MemLp w d (volume : Measure (Rd d)) := by
    have h1 : AEStronglyMeasurable w (volume : Measure (Rd d)) :=
      continuous_sqrt.comp_aestronglyMeasurable hplus.aestronglyMeasurable
    rw [← memLp_norm_rpow_iff h1 (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    refine hplus.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
    rw [rpow_ofNat, hw2]
  -- the linear map onto the span
  let u : (Fin n → ℂ) →ₗ[ℂ] Rd d → Cn ν := Fintype.linearCombination ℂ f
  have huM : ∀ c, u c ∈ M := fun c => by
    change Fintype.linearCombination ℂ f c ∈ M
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
  have hu : ∀ c, Ts (u c) := fun c => ⟨(hM.1 _ (huM c)).1, (hM.1 _ (huM c)).2⟩
  have h1 := count_w hd hC hB (fl_of_potential hA) hw0 hw u hu fun c hc => by
    have h2 : u c ≠ 0 := fun h0 => hc (funext fun i => by
      have h3 : ∑ i, c i • f i = 0 := by rw [← Fintype.linearCombination_apply]; exact h0
      exact Fintype.linearIndependent_iff.mp hli c h3 i)
    have h4 := hM.2 _ (huM c) h2
    refine lt_of_lt_of_le h4 ?_
    simp only [hw2]
    have hI : Integrable (fun x => max (V x) 0 * ‖u c x‖ ^ 2) (volume : Measure (Rd d)) := by
      let q : ℝ≥0∞ := (2⁻¹ - (d : ℝ≥0∞)⁻¹)⁻¹
      have hd2 : (2 : ℝ≥0∞) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      have hq : ENNReal.HolderTriple d q 2 :=
        ⟨by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_inv.mpr hd2)]⟩
      have e1 : MemLp (fun x => ((w x : ℝ) : ℂ) • u c x) 2 volume :=
        MemLp.smul (hw.ofReal (K := ℂ)) ((hu c).memLp q)
      refine (int_sq e1).congr (Eventually.of_forall fun x => ?_)
      change ‖((w x : ℝ) : ℂ) • u c x‖ ^ 2 = _
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hw2]
    have hI' : Integrable (fun x => max (-V x) 0 * ‖u c x‖ ^ 2) (volume : Measure (Rd d)) := by
      refine hminus.integrable_smul_right_of_hasCompactSupport ((hu c).cont.norm.pow 2) ?_
      exact (hu c).cs.comp_left (g := fun y : Cn ν => ‖y‖ ^ 2) (by simp)
    have e1 : ∀ x, V x * ‖u c x‖ ^ 2 = max (V x) 0 * ‖u c x‖ ^ 2 - max (-V x) 0 * ‖u c x‖ ^ 2 :=
      fun x => by
        rcases le_total (V x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    simp only [e1]
    refine integral_mono (hI.sub hI') hI fun x => ?_
    exact sub_le_self _ (mul_nonneg (le_max_right _ _) (sq_nonneg _))
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change √(max (V x) 0) ^ d = max (V x) 0 ^ (d / 2 : ℝ)
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (le_max_right _ _)]
  congr 1; ring

end

end BeatLieb.Mag
