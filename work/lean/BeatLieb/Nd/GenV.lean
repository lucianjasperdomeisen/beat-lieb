module

public import BeatLieb.Nd.Fam
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# From smooth `S` to `S ∈ L^d`

`bdG_of_bdS`: the bound `n ≤ κ ∫ tr |S|^d` for smooth compactly supported symmetric `S` gives the same
bound for every symmetric `S` with entries in `L^d`, `d ≥ 2`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

noncomputable section

variable {d ν n : ℕ}

/-! ### Measurability -/

section meas
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : X → Mt ν}

/-- a measurable version that is symmetric everywhere -/
theorem exists_mk (hS : ∀ a b, AEStronglyMeasurable (fun x => S x a b) μ)
    (hs : ∀ x, (S x).IsHermitian) : ∃ S' : X → Mt ν, (∀ a b, Measurable fun x => S' x a b) ∧
      (∀ x, (S' x).IsHermitian) ∧ ∀ᵐ x ∂μ, S' x = S x := by
  refine ⟨fun x => Matrix.of fun a b => (hS (min a b) (max a b)).mk _ x, fun a b => ?_,
    fun x => ?_, ?_⟩
  · exact (hS (min a b) (max a b)).stronglyMeasurable_mk.measurable
  · ext a b
    rw [Matrix.conjTranspose_apply, star_trivial]
    simp only [Matrix.of_apply, min_comm b a, max_comm b a]
  · have h1 : ∀ᵐ x ∂μ, ∀ a b, S x a b = (hS a b).mk _ x := by
      rw [ae_all_iff]; intro a
      rw [ae_all_iff]; intro b
      exact (hS a b).ae_eq_mk
    filter_upwards [h1] with x hx
    ext a b
    rw [Matrix.of_apply, ← hx]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      have h2 := (hs x).apply a b
      rwa [star_trivial] at h2

theorem aemeasurable_trF (hS : ∀ a b, AEStronglyMeasurable (fun x => S x a b) μ)
    (hs : ∀ x, (S x).IsHermitian) {F : ℝ → ℝ} (hF : Continuous F) :
    AEMeasurable (fun x => trF F (S x)) μ := by
  obtain ⟨S', h1, h2, h3⟩ := exists_mk hS hs
  refine ⟨fun x => trF F (S' x), measurable_trF h2 hF h1, ?_⟩
  filter_upwards [h3] with x hx
  rw [hx]

theorem aemeasurable_sn (hS : ∀ a b, AEStronglyMeasurable (fun x => S x a b) μ)
    (hs : ∀ x, (S x).IsHermitian) {p : ℝ} (hp : 0 ≤ p) : AEMeasurable (fun x => sn p (S x)) μ :=
  (aemeasurable_trF hS hs (continuous_abs_rpow hp)).pow_const _

theorem memLp_l1 {p : ℝ≥0∞} (hS : ∀ a b, MemLp (fun x => S x a b) p μ) :
    MemLp (fun x => l1 (S x)) p μ :=
  memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => (hS a b).norm

theorem memLp_sn {p : ℝ} (hp : 0 < p) (hS : ∀ a b, MemLp (fun x => S x a b) (ENNReal.ofReal p) μ)
    (hs : ∀ x, (S x).IsHermitian) : MemLp (fun x => sn p (S x)) (ENNReal.ofReal p) μ := by
  refine ((memLp_l1 hS).const_mul ((ν : ℝ) ^ (1 / p))).mono'
    (aemeasurable_sn (fun a b => (hS a b).aestronglyMeasurable) hs hp.le).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sn_nonneg _ _)]
  exact sn_le (hs x) hp

/-- `∫ tr |S|^p` is a norm to the power `p` -/
theorem int_tp {p : ℝ} (hp : 0 < p) (hS : ∀ a b, MemLp (fun x => S x a b) (ENNReal.ofReal p) μ)
    (hs : ∀ x, (S x).IsHermitian) :
    ∫ x, tp p (S x) ∂μ = (eLpNorm (fun x => sn p (S x)) (ENNReal.ofReal p) μ).toReal ^ p := by
  have h1 : ∀ x, tp p (S x) = ‖sn p (S x)‖ ^ p := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sn_nonneg _ _), sn_rpow hp]
  have h0 : 0 ≤ ∫ x, ‖sn p (S x)‖ ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  simp only [h1]
  rw [(memLp_sn hp hS hs).eLpNorm_eq_integral_rpow_norm (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _),
    ← Real.rpow_mul h0, inv_mul_cancel₀ hp.ne', Real.rpow_one]

theorem integrable_tp {p : ℝ} (hp : 0 < p)
    (hS : ∀ a b, MemLp (fun x => S x a b) (ENNReal.ofReal p) μ) (hs : ∀ x, (S x).IsHermitian) :
    Integrable (fun x => tp p (S x)) μ := by
  have h1 := (memLp_sn hp hS hs).integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  refine h1.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, abs_of_nonneg (sn_nonneg _ _), sn_rpow hp]

/-- Schatten norms of nearby functions -/
theorem norm_sn_le {p : ℝ} (hp : 1 ≤ p) {S' : X → Mt ν}
    (hS : ∀ a b, MemLp (fun x => S x a b) (ENNReal.ofReal p) μ) (hs : ∀ x, (S x).IsHermitian)
    (hS' : ∀ a b, MemLp (fun x => S' x a b) (ENNReal.ofReal p) μ)
    (hs' : ∀ x, (S' x).IsHermitian) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ a b, eLpNorm (fun x => S x a b - S' x a b) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal η) :
    (eLpNorm (fun x => sn p (S' x)) (ENNReal.ofReal p) μ).toReal
      ≤ (eLpNorm (fun x => sn p (S x)) (ENNReal.ofReal p) μ).toReal
        + (ν : ℝ) ^ (1 / p) * (ν * ν) * η := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by rwa [ENNReal.one_le_ofReal]
  have h1 := memLp_sn hp0 hS hs
  have h2 := memLp_sn hp0 hS' hs'
  have hd : ∀ a b, MemLp (fun x => (S x - S' x) a b) (ENNReal.ofReal p) μ := fun a b =>
    (hS a b).sub (hS' a b)
  have h3 := (memLp_l1 hd).const_mul ((ν : ℝ) ^ (1 / p))
  have h4 : ∀ x, ‖sn p (S' x)‖ ≤ ‖sn p (S x) + (ν : ℝ) ^ (1 / p) * l1 (S x - S' x)‖ := fun x => by
    have e1 : 0 ≤ (ν : ℝ) ^ (1 / p) * l1 (S x - S' x) := mul_nonneg (by positivity) (l1_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sn_nonneg _ _),
      abs_of_nonneg (add_nonneg (sn_nonneg _ _) e1)]
    have e2 : S' x = S x + (S' x - S x) := by abel
    have e3 : l1 (S' x - S x) = l1 (S x - S' x) := by
      simp only [l1, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => abs_sub_comm _ _
    have e4 := sn_add_le (hs x) ((hs' x).sub (hs x)) hp
    rw [← e2] at e4
    have e5 := sn_le ((hs' x).sub (hs x)) hp0
    rw [e3] at e5
    linarith
  have h5 : eLpNorm (fun x => l1 (S x - S' x)) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal ((ν * ν) * η) := by
    calc eLpNorm (fun x => l1 (S x - S' x)) (ENNReal.ofReal p) μ
        ≤ ∑ a : Fin ν, eLpNorm (fun x => ∑ b, |(S x - S' x) a b|) (ENNReal.ofReal p) μ := by
          have e1 : (fun x => l1 (S x - S' x)) = ∑ a, fun x => ∑ b, |(S x - S' x) a b| := by
            funext x; rw [Finset.sum_apply]; rfl
          rw [e1]
          exact eLpNorm_sum_le hp1
      _ ≤ ∑ a : Fin ν, ∑ b : Fin ν, ENNReal.ofReal η := by
          refine Finset.sum_le_sum fun a _ => ?_
          have e1 : (fun x => ∑ b, |(S x - S' x) a b|) = ∑ b, fun x => |(S x - S' x) a b| := by
            funext x; rw [Finset.sum_apply]
          rw [e1]
          refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun b _ => ?_)
          refine le_trans (le_of_eq ?_) (h a b)
          exact eLpNorm_norm _ (hd a b).aestronglyMeasurable
      _ = ENNReal.ofReal ((ν * ν) * η) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
  have h6 : eLpNorm (fun x => sn p (S' x)) (ENNReal.ofReal p) μ
      ≤ eLpNorm (fun x => sn p (S x)) (ENNReal.ofReal p) μ
        + ENNReal.ofReal ((ν : ℝ) ^ (1 / p) * (ν * ν) * η) := by
    refine (eLpNorm_mono h2.aestronglyMeasurable h4).trans ((eLpNorm_add_le hp1).trans
      (add_le_add le_rfl ?_))
    have e1 : (fun x => (ν : ℝ) ^ (1 / p) * l1 (S x - S' x))
        = (ν : ℝ) ^ (1 / p) • fun x => l1 (S x - S' x) := rfl
    rw [e1, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), mul_assoc ((ν : ℝ) ^ (1 / p)),
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right h5 _
  have h7 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top, ENNReal.ofReal_ne_top⟩) h6
  rwa [ENNReal.toReal_add h1.eLpNorm_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h7

end meas

/-! ### The approximation -/

theorem exists_symm_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {S : Eu d → Mt ν}
    (hS : ∀ a b, MemLp (fun x => S x a b) p volume) (hs : ∀ x, (S x).IsHermitian) {η : ℝ}
    (hη : 0 < η) : ∃ Φ : Eu d → Mt ν, (∀ a b, TF fun x => Φ x a b) ∧ (∀ x, (Φ x).IsHermitian) ∧
      ∀ a b, eLpNorm (fun x => S x a b - Φ x a b) p volume ≤ ENNReal.ofReal η := by
  choose g h1 h2 h3 using fun a b => (hS a b).exist_eLpNorm_sub_le hp hp1 hη
  refine ⟨fun x => Matrix.of fun a b => g (min a b) (max a b) x, fun a b => ⟨h2 _ _, h1 _ _⟩,
    fun x => ?_, fun a b => ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply, star_trivial]
    simp only [Matrix.of_apply, min_comm b a, max_comm b a]
  · have h4 : ∀ x, S x a b = S x (min a b) (max a b) := fun x => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        have h2 := (hs x).apply a b
        rw [star_trivial] at h2
        exact h2.symm
    simp only [h4, Matrix.of_apply]
    exact h3 (min a b) (max a b)

theorem memLp_ap {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2] {S : Eu d → Mt ν}
    (hS : ∀ a b, MemLp (fun x => S x a b) p volume) {u : Fin ν → Eu d → ℝ} (hu : ∀ a, TF (u a))
    (a : Fin ν) : MemLp (ap S u a) 2 volume :=
  memLp_finsetSum _ fun b _ => (hS a b).mul (hu b |>.memLp q)

/-- **From smooth `S` to `S ∈ L^d`.** -/
theorem bdG_of_bdS (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (h : BdS d κ) : BdG d κ := by
  intro ν n S hS hs u hu hneg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hde : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := (ENNReal.ofReal_natCast d).symm
  have hd1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (2 : ℝ≥0∞) ≤ d := by exact_mod_cast hd
  choose Φ hΦ hΦs hΦe using fun m : ℕ =>
    exists_symm_approx hd1 (ENNReal.natCast_ne_top d) hS hs (η := 1 / ((m : ℝ) + 1)) (by positivity)
  have hη : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the second exponent in Hölder's inequality
  let q : ℝ≥0∞ := (2⁻¹ - (d : ℝ≥0∞)⁻¹)⁻¹
  have hq : ENNReal.HolderTriple d q 2 :=
    ⟨by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_inv.mpr hd2)]⟩
  have hΦm : ∀ m a b, MemLp (fun x => Φ m x a b) d volume := fun m a b => (hΦ m a b).memLp d
  have h1 : ∀ i a, Tendsto (fun m => eLpNorm (ap (Φ m) (u i) a - ap S (u i) a) 2 volume) atTop
      (𝓝 0) := fun i a => by
    have h2 : Tendsto (fun m : ℕ => ∑ b, ENNReal.ofReal (1 / ((m : ℝ) + 1))
        * eLpNorm (u i b) q volume) atTop (𝓝 0) := by
      have h3 : Tendsto (fun m : ℕ => ∑ b, ENNReal.ofReal (1 / ((m : ℝ) + 1))
          * eLpNorm (u i b) q volume) atTop (𝓝 (∑ b, ENNReal.ofReal 0 * eLpNorm (u i b) q volume)) :=
        tendsto_finsetSum _ fun b _ => ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_ofReal.tendsto 0).comp hη) (Or.inr ((hu i b).memLp q).eLpNorm_ne_top)
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun m => ?_
    have h3 : ap (Φ m) (u i) a - ap S (u i) a
        = ∑ b, (fun x => Φ m x a b - S x a b) • u i b := by
      funext x
      simp only [ap, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => (sub_mul _ _ _).symm
    rw [h3]
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (eLpNorm_smul_le_mul_eLpNorm (p := d) (q := q)
      ((hΦm m a b).sub (hS a b)).aestronglyMeasurable (hu i b).cont.aestronglyMeasurable).trans ?_
    refine mul_le_mul_left ?_ _
    have h4 : eLpNorm (fun x => Φ m x a b - S x a b) d volume
        = eLpNorm (fun x => S x a b - Φ m x a b) d volume := eLpNorm_sub_comm _ _ _ _
    exact h4.le.trans (hΦe m a b)
  have h2 : ∀ᶠ m in atTop, NegD fun i j => DD u i j - PP (Φ m) u i j := by
    refine hneg.ev fun i j => tendsto_const_nhds.sub (tendsto_finsetSum _ fun a _ => ?_)
    exact tendsto_int_mul (fun m => memLp_ap (q := q) (hΦm m) (hu i) a)
      (memLp_ap (q := q) hS (hu i) a) (fun m => memLp_ap (q := q) (hΦm m) (hu j) a)
      (memLp_ap (q := q) hS (hu j) a) (h1 i a) (h1 j a)
  rw [hde] at hΦe
  simp only [hde] at hS hΦm
  set a := (eLpNorm (fun x => sn d (S x)) (ENNReal.ofReal (d : ℝ)) volume).toReal with ha
  set C := (ν : ℝ) ^ (1 / (d : ℝ)) * (ν * ν)
  have h3 : ∀ᶠ m : ℕ in atTop, (n : ℝ) ≤ κ * (a + C * (1 / ((m : ℝ) + 1))) ^ (d : ℝ) := by
    filter_upwards [h2] with m hm
    refine (h _ _ _ (hΦ m) (hΦs m) _ hu hm).trans (mul_le_mul_of_nonneg_left ?_ hκ)
    rw [int_tp hd0 (hΦm m) (hΦs m)]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (norm_sn_le hdr hS hs (hΦm m) (hΦs m) (by positivity) (hΦe m)) hd0.le
  rw [int_tp hd0 hS hs, ← ha]
  have h4 : Tendsto (fun m : ℕ => κ * (a + C * (1 / ((m : ℝ) + 1))) ^ (d : ℝ)) atTop
      (𝓝 (κ * (a + C * 0) ^ (d : ℝ))) :=
    ((((hη.const_mul C).const_add a).rpow_const (Or.inr hd0.le))).const_mul κ
  rw [mul_zero, add_zero] at h4
  exact ge_of_tendsto h4 h3

end

end BeatLieb.V2.Nd
