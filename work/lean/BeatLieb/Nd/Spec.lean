module

public import BeatLieb.MulOp
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Functions of real symmetric matrices

`ev A c` are the eigenvalues, `vc A c` the eigenvectors, `fc F A = ∑_c F(λ_c) v_c v_cᵀ` and
`trF F A = ∑_c F(λ_c)`. If `F` is continuous, then `fc F (A x)` and `trF F (A x)` depend continuously
(measurably) on `x` if `A` does. Each eigenvalue is a measurable function of the matrix.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Polynomial
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ}

/-- real `ν × ν` matrices -/
abbrev Mt (ν : ℕ) := Matrix (Fin ν) (Fin ν) ℝ

open Classical in
/-- the eigenvalues of a symmetric matrix -/
def ev (A : Mt ν) (c : Fin ν) : ℝ := if h : A.IsHermitian then h.eigenvalues c else 0

open Classical in
/-- orthonormal eigenvectors of a symmetric matrix -/
def vc (A : Mt ν) (c a : Fin ν) : ℝ :=
  if h : A.IsHermitian then WithLp.ofLp (h.eigenvectorBasis c) a else if c = a then 1 else 0

/-- `v_1, …, v_ν` is an orthonormal basis of `ℝ^ν` -/
structure ON (v : Fin ν → Fin ν → ℝ) : Prop where
  col : ∀ a b, ∑ c, v c a * v c b = if a = b then 1 else 0
  row : ∀ c d, ∑ a, v c a * v d a = if c = d then 1 else 0

theorem on_of_row {v : Fin ν → Fin ν → ℝ} (h : ∀ c d, ∑ a, v c a * v d a = if c = d then 1 else 0) :
    ON v := by
  refine ⟨fun a b => ?_, h⟩
  have h1 : (Matrix.of v : Mt ν) * (Matrix.of v).transpose = 1 := by
    ext c d
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h c d
  have h0 := mul_eq_one_comm.mp h1
  have h2 := congrFun (congrFun h0 a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  exact h2

theorem on_vc (A : Mt ν) : ON (vc A) := by
  refine on_of_row fun c d => ?_
  by_cases h : A.IsHermitian
  · have h1 := h.eigenvectorBasis.inner_eq_ite c d
    rw [PiLp.inner_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [vc, dite_eq_left h]
    simp [mul_comm]
  · simp only [vc, dite_eq_right h]
    simp

theorem ON.abs_le {v : Fin ν → Fin ν → ℝ} (hv : ON v) (c a : Fin ν) : |v c a| ≤ 1 := by
  have h1 := hv.row c c
  rw [ite_eq_left rfl] at h1
  have h2 : v c a * v c a ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun a => v c a * v c a) (fun b _ => mul_self_nonneg _)
      (Finset.mem_univ a)
  rw [← sq] at h2
  exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact h2)

/-- `∑_c μ_c v_c v_cᵀ` -/
def dgm (μ : Fin ν → ℝ) (v : Fin ν → Fin ν → ℝ) : Mt ν :=
  Matrix.of fun a b => ∑ c, μ c * (v c a * v c b)

theorem dgm_apply (μ : Fin ν → ℝ) (v : Fin ν → Fin ν → ℝ) (a b : Fin ν) :
    dgm μ v a b = ∑ c, μ c * (v c a * v c b) := rfl

theorem dgm_symm (μ : Fin ν → ℝ) (v : Fin ν → Fin ν → ℝ) (a b : Fin ν) :
    dgm μ v a b = dgm μ v b a := by
  rw [dgm_apply, dgm_apply]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem dgm_herm (μ : Fin ν → ℝ) (v : Fin ν → Fin ν → ℝ) : (dgm μ v).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, star_trivial, dgm_symm]

/-- the spectral theorem -/
theorem spec {A : Mt ν} (h : A.IsHermitian) : A = dgm (ev A) (vc A) := by
  have h1 : ∀ c a, ∑ b, A a b * vc A c b = ev A c * vc A c a := fun c a => by
    have h2 := congrFun (h.mulVec_eigenvectorBasis c) a
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    simp only [vc, ev, dite_eq_left h]
    exact h2
  ext a b
  have h3 := (on_vc A).col
  calc A a b = ∑ d, A a d * (if d = b then 1 else 0) := by simp
    _ = ∑ d, A a d * ∑ c, vc A c d * vc A c b := by simp only [h3]
    _ = ∑ c, (∑ d, A a d * vc A c d) * vc A c b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by
        rw [dgm_apply]
        exact Finset.sum_congr rfl fun c _ => by rw [h1]; ring

theorem dgm_mul {v : Fin ν → Fin ν → ℝ} (hv : ON v) (μ μ' : Fin ν → ℝ) :
    dgm μ v * dgm μ' v = dgm (fun c => μ c * μ' c) v := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [dgm_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have h1 : ∀ d, ∑ e, μ c * (v c a * v c e) * (μ' d * (v d e * v d b))
      = μ c * μ' d * v c a * v d b * if c = d then 1 else 0 := fun d => by
    rw [← hv.row c d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem dgm_const {v : Fin ν → Fin ν → ℝ} (hv : ON v) (r : ℝ) :
    dgm (fun _ => r) v = algebraMap ℝ (Mt ν) r := by
  ext a b
  rw [dgm_apply, ← Finset.mul_sum, hv.col, Matrix.algebraMap_matrix_apply]
  split_ifs
  · rw [mul_one]; rfl
  · rw [mul_zero]

theorem dgm_add (μ μ' : Fin ν → ℝ) (v : Fin ν → Fin ν → ℝ) :
    dgm (fun c => μ c + μ' c) v = dgm μ v + dgm μ' v := by
  ext a b
  rw [Matrix.add_apply]
  rw [dgm_apply, dgm_apply, dgm_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem trace_dgm {v : Fin ν → Fin ν → ℝ} (hv : ON v) (μ : Fin ν → ℝ) :
    ∑ a, dgm μ v a a = ∑ c, μ c := by
  simp only [dgm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, hv.row, ite_eq_left rfl, mul_one]

theorem aeval_dgm {v : Fin ν → Fin ν → ℝ} (hv : ON v) (μ : Fin ν → ℝ) (p : ℝ[X]) :
    aeval (dgm μ v) p = dgm (fun c => p.eval (μ c)) v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, eval_add, dgm_add]
  | monomial n r =>
    rw [aeval_monomial]
    have h1 : ∀ n : ℕ, dgm μ v ^ n = dgm (fun c => μ c ^ n) v := fun n => by
      induction n with
      | zero => simp only [pow_zero]; rw [dgm_const hv, map_one]
      | succ n ih => rw [pow_succ, ih, dgm_mul hv]; simp only [pow_succ]
    rw [h1, ← dgm_const hv, dgm_mul hv]
    simp only [eval_monomial]

/-- `F(A) = ∑_c F(λ_c) v_c v_cᵀ` -/
def fc (F : ℝ → ℝ) (A : Mt ν) : Mt ν := dgm (fun c => F (ev A c)) (vc A)

/-- `tr F(A) = ∑_c F(λ_c)` -/
def trF (F : ℝ → ℝ) (A : Mt ν) : ℝ := ∑ c, F (ev A c)

theorem fc_herm (F : ℝ → ℝ) (A : Mt ν) : (fc F A).IsHermitian := dgm_herm _ _

theorem trace_fc (F : ℝ → ℝ) (A : Mt ν) : ∑ a, fc F A a a = trF F A := trace_dgm (on_vc A) _

theorem fc_poly {A : Mt ν} (h : A.IsHermitian) (p : ℝ[X]) : fc (fun t => p.eval t) A = aeval A p := by
  conv_rhs => rw [spec h, aeval_dgm (on_vc A)]
  rfl

theorem exists_interp (s : Finset ℝ) (F : ℝ → ℝ) : ∃ p : ℝ[X], ∀ t ∈ s, p.eval t = F t :=
  ⟨Lagrange.interpolate s id F, fun _ ht =>
    Lagrange.eval_interpolate_at_node F (Function.injective_id.injOn) ht⟩

/-- the functional calculus does not depend on the choice of the eigenvectors -/
theorem fc_dgm {v : Fin ν → Fin ν → ℝ} (hv : ON v) (μ : Fin ν → ℝ) (F : ℝ → ℝ) :
    fc F (dgm μ v) = dgm (fun c => F (μ c)) v := by
  obtain ⟨p, hp⟩ := exists_interp (Finset.univ.image (ev (dgm μ v)) ∪ Finset.univ.image μ) F
  have h1 : fc F (dgm μ v) = fc (fun t => p.eval t) (dgm μ v) := by
    simp only [fc]; congr 1; funext c
    exact (hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).symm
  rw [h1, fc_poly (dgm_herm _ _), aeval_dgm hv]
  congr 1; funext c
  exact hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))

theorem trF_dgm {v : Fin ν → Fin ν → ℝ} (hv : ON v) (μ : Fin ν → ℝ) (F : ℝ → ℝ) :
    trF F (dgm μ v) = ∑ c, F (μ c) := by rw [← trace_fc, fc_dgm hv, trace_dgm hv]

theorem trF_fc (F G : ℝ → ℝ) (A : Mt ν) : trF F (fc G A) = trF (fun t => F (G t)) A :=
  trF_dgm (on_vc A) _ F

theorem fc_fc (F G : ℝ → ℝ) (A : Mt ν) : fc F (fc G A) = fc (fun t => F (G t)) A :=
  fc_dgm (on_vc A) _ F

theorem fc_mul (F G : ℝ → ℝ) (A : Mt ν) : fc F A * fc G A = fc (fun t => F t * G t) A :=
  dgm_mul (on_vc A) _ _

theorem fc_congr {F G : ℝ → ℝ} {A : Mt ν} (h : ∀ c, F (ev A c) = G (ev A c)) : fc F A = fc G A := by
  simp only [fc, h]

theorem fc_id {A : Mt ν} (h : A.IsHermitian) : fc (fun t => t) A = A := (spec h).symm

/-! ### Continuity and measurability -/

theorem abs_fc_sub_le {F G : ℝ → ℝ} {A : Mt ν} {ε : ℝ} (h : ∀ c, |F (ev A c) - G (ev A c)| ≤ ε)
    (a b : Fin ν) : |fc F A a b - fc G A a b| ≤ ν * ε := by
  have h1 : fc F A a b - fc G A a b = ∑ c, (F (ev A c) - G (ev A c)) * (vc A c a * vc A c b) := by
    simp only [fc, dgm_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ c ∈ Finset.univ, |(F (ev A c) - G (ev A c)) * (vc A c a * vc A c b)| ≤ ε := fun c _ => by
    rw [abs_mul, abs_mul]
    have e1 := (on_vc A).abs_le c a
    have e2 := (on_vc A).abs_le c b
    have e3 := h c
    calc _ ≤ ε * (1 * 1) := by gcongr; exact (abs_nonneg _).trans e3
      _ = ε := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  simp

/-- the eigenvalues are bounded by the entries -/
theorem abs_ev_le {A : Mt ν} (h : A.IsHermitian) (c : Fin ν) : |ev A c| ≤ ∑ a, ∑ b, |A a b| := by
  have hv := on_vc A
  have h1 : ev A c = ∑ a, ∑ b, vc A c a * A a b * vc A c b := by
    have h2 : ∀ a, ∑ b, vc A c a * A a b * vc A c b = ev A c * (vc A c a * vc A c a) := fun a => by
      have h3 : ∀ b, vc A c a * A a b * vc A c b
          = ∑ d, ev A d * vc A c a * vc A d a * (vc A c b * vc A d b) := fun b => by
        conv_lhs => rw [spec h]
        rw [dgm_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← spec h]; ring
      simp only [h3]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hv.row, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      ring
    simp only [h2]
    rw [← Finset.mul_sum, hv.row, ite_eq_left rfl, mul_one]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have e1 := hv.abs_le c a
  have e2 := hv.abs_le c b
  calc _ ≤ 1 * |A a b| * 1 := by gcongr
    _ = _ := by ring

theorem exists_poly {F : ℝ → ℝ} (hF : Continuous F) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ t, |t| ≤ R → |p.eval t - F t| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R F hF.continuousOn ε hε
  exact ⟨p, fun t ht => hp t (abs_le.mp ht)⟩

theorem continuous_poly (p : ℝ[X]) (a b : Fin ν) :
    Continuous fun B : Fin ν → Fin ν → ℝ => (aeval (Matrix.of B : Mt ν) p) a b := by
  have h1 : Continuous fun B : Mt ν => aeval B p := p.continuous_aeval
  have h2 : Continuous fun B : Fin ν → Fin ν → ℝ => (Matrix.of B : Mt ν) := continuous_id
  exact (h1.comp h2).matrix_elem a b

section
variable {X : Type*} {A : X → Mt ν} (hs : ∀ x, (A x).IsHermitian) {F : ℝ → ℝ} (hF : Continuous F)
include hs hF

theorem continuous_fc [TopologicalSpace X] (hA : ∀ a b, Continuous fun x => A x a b) (a b : Fin ν) :
    Continuous fun x => fc F (A x) a b := by
  rw [Metric.continuous_iff']
  intro x₀ ε hε
  have hN : Continuous fun x => ∑ a, ∑ b, |A x a b| :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hA a b).abs
  set R := ∑ a, ∑ b, |A x₀ a b| + 1 with hR
  have hU : ∀ᶠ x in 𝓝 x₀, ∑ a, ∑ b, |A x a b| < R :=
    (hN.tendsto x₀).eventually (gt_mem_nhds (by rw [hR]; linarith))
  have hδ : 0 < ε / (3 * (ν + 1)) := by positivity
  obtain ⟨p, hp⟩ := exists_poly hF R hδ
  have hc : Continuous fun x => (aeval (A x) p) a b :=
    (continuous_poly p a b).comp (continuous_pi fun a => continuous_pi fun b => hA a b)
  have h1 : ∀ x, ∑ a, ∑ b, |A x a b| ≤ R →
      |fc F (A x) a b - (aeval (A x) p) a b| ≤ ε / 3 := fun x hx => by
    rw [← fc_poly (hs x) p]
    refine (abs_fc_sub_le (ε := ε / (3 * (ν + 1))) (fun c => ?_) a b).trans ?_
    · rw [abs_sub_comm]; exact (hp _ ((abs_ev_le (hs x) c).trans hx)).le
    · have h0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have h2 := (Metric.continuous_iff'.mp hc) x₀ (ε / 3) (by positivity)
  filter_upwards [hU, h2] with x h3 h4
  have h5 := h1 x h3.le
  have h6 := h1 x₀ (by rw [hR]; linarith)
  rw [Real.dist_eq] at h4 ⊢
  rw [abs_sub_comm] at h6
  calc |fc F (A x) a b - fc F (A x₀) a b|
      = |(fc F (A x) a b - (aeval (A x) p) a b) + ((aeval (A x) p) a b - (aeval (A x₀) p) a b)
        + ((aeval (A x₀) p) a b - fc F (A x₀) a b)| := by congr 1; ring
    _ ≤ |fc F (A x) a b - (aeval (A x) p) a b| + |(aeval (A x) p) a b - (aeval (A x₀) p) a b|
        + |(aeval (A x₀) p) a b - fc F (A x₀) a b| := abs_add_three _ _ _
    _ < ε := by linarith

theorem continuous_trF [TopologicalSpace X] (hA : ∀ a b, Continuous fun x => A x a b) :
    Continuous fun x => trF F (A x) := by
  simp only [← trace_fc]
  exact continuous_finsetSum _ fun a _ => continuous_fc hs hF hA a a

theorem measurable_fc [MeasurableSpace X] (hA : ∀ a b, Measurable fun x => A x a b) (a b : Fin ν) :
    Measurable fun x => fc F (A x) a b := by
  have h1 : ∀ n : ℕ, ∃ p : ℝ[X], ∀ t : ℝ, |t| ≤ (n : ℝ) → |p.eval t - F t| < 1 / ((n : ℝ) + 1) := fun n =>
    exists_poly hF n (by positivity)
  choose p hp using h1
  refine measurable_of_tendsto_metrizable (f := fun n x => (aeval (A x) (p n)) a b) (fun n => ?_) ?_
  · exact (continuous_poly (p n) a b).measurable.comp
      (Measurable.of_eval fun a => Measurable.of_eval fun b => hA a b)
  · rw [tendsto_pi_nhds]
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (ν : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ν : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h2
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ a, ∑ b, |A x a b|)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_eq_abs, ← fc_poly (hs x) (p n)]
    refine abs_fc_sub_le (fun c => (hp n _ ?_).le) a b
    exact (abs_ev_le (hs x) c).trans (hN.trans (by exact_mod_cast hn))

theorem measurable_trF [MeasurableSpace X] (hA : ∀ a b, Measurable fun x => A x a b) :
    Measurable fun x => trF F (A x) := by
  simp only [← trace_fc]
  exact Finset.measurable_sum _ fun a _ => measurable_fc hs hF hA a a

omit hF in
/-- each eigenvalue (they are ordered) is a measurable function of the matrix -/
theorem measurable_ev [MeasurableSpace X] (hA : ∀ a b, Measurable fun x => A x a b) (c : Fin ν) :
    Measurable fun x => ev (A x) c := by
  -- the number of eigenvalues above `t` is measurable
  have h1 : ∀ t : ℝ, Measurable fun x => ∑ d, if t < ev (A x) d then (1 : ℝ) else 0 := fun t => by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) x => trF (fun s => min 1 (n * max (s - t) 0)) (A x)) (fun n => ?_) ?_
    · exact measurable_trF hs (by fun_prop) hA
    · rw [tendsto_pi_nhds]
      intro x
      refine tendsto_finsetSum _ fun d _ => ?_
      split_ifs with h
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ev (A x) d - t))
        filter_upwards [eventually_ge_atTop N] with n hn
        have h2 : 0 < ev (A x) d - t := sub_pos.mpr h
        rw [max_eq_left h2.le, min_eq_left]
        rw [div_le_iff₀ h2] at hN
        have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      · refine tendsto_const_nhds.congr fun n => ?_
        change 0 = min 1 ((n : ℝ) * max (ev (A x) d - t) 0)
        rw [max_eq_right (by linarith [not_lt.mp h]), mul_zero, min_eq_right zero_le_one]
  refine measurable_of_Ioi fun t => ?_
  set e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin ν)))).symm with he
  have h2 : (fun x => ev (A x) c) ⁻¹' Set.Ioi t
      = {x | ((e c : ℕ) : ℝ) < ∑ d, if t < ev (A x) d then (1 : ℝ) else 0} := by
    ext x
    have h3 : ∀ d, ev (A x) d = (hs x).eigenvalues₀ (e d) := fun d => by
      rw [ev, dite_eq_left (hs x)]; rfl
    have h4 : ∑ d, (if t < ev (A x) d then (1 : ℝ) else 0)
        = ((Finset.univ.filter fun d => t < (hs x).eigenvalues₀ d).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun d _ => by rw [h3 d]
    rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, h4, h3 c, Nat.cast_lt]
    constructor
    · intro h5
      have h6 : Finset.Iic (e c) ⊆ Finset.univ.filter fun d => t < (hs x).eigenvalues₀ d := by
        intro d hd
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h5.trans_le ((hs x).eigenvalues₀_antitone (Finset.mem_Iic.mp hd))⟩
      have h7 := Finset.card_le_card h6
      rw [Fin.card_Iic] at h7
      omega
    · intro h5
      by_contra h6
      have h7 : (Finset.univ.filter fun d => t < (hs x).eigenvalues₀ d) ⊆ Finset.Iio (e c) := by
        intro d hd
        rw [Finset.mem_filter] at hd
        rw [Finset.mem_Iio]
        by_contra h8
        exact h6 (hd.2.trans_le ((hs x).eigenvalues₀_antitone (not_lt.mp h8)))
      have h8 := Finset.card_le_card h7
      rw [Fin.card_Iio] at h8
      omega
  rw [h2]
  exact measurableSet_lt measurable_const (h1 t)

end

/-! ### Vectors with values in a Hilbert space -/

section hilbert
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem ON.iso {v : Fin ν → Fin ν → ℝ} (hv : ON v) (η : Fin ν → K) :
    ∑ a, ‖∑ c, (v c a : ℂ) • η c‖ ^ 2 = ∑ c, ‖η c‖ ^ 2 := by
  have h1 : ∀ x : K, ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h5 : ∀ a, inner ℂ (∑ c, (v c a : ℂ) • η c) (∑ c, (v c a : ℂ) • η c)
      = ∑ c, ∑ d, ((v c a * v d a : ℝ) : ℂ) * inner ℂ (η c) (η d) := fun a => by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast; ring
  have h2 : ((∑ a, ‖∑ c, (v c a : ℂ) • η c‖ ^ 2 : ℝ) : ℂ) = ((∑ c, ‖η c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp only [h1, h5]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    have h3 : ∀ d, ∑ a, ((v c a * v d a : ℝ) : ℂ) * inner ℂ (η c) (η d)
        = if c = d then inner ℂ (η c) (η d) else 0 := fun d => by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hv.row c d]
      split_ifs <;> simp
    simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact_mod_cast h2

theorem sum_sq_dgm {v : Fin ν → Fin ν → ℝ} (hv : ON v) (μ : Fin ν → ℝ) (γ : Fin ν → K) :
    ∑ a, ‖∑ b, ((dgm μ v a b : ℝ) : ℂ) • γ b‖ ^ 2
      = ∑ c, μ c ^ 2 * ‖∑ b, (v c b : ℂ) • γ b‖ ^ 2 := by
  have h1 : ∀ a, ∑ b, ((dgm μ v a b : ℝ) : ℂ) • γ b
      = ∑ c, (v c a : ℂ) • ((μ c : ℂ) • ∑ b, (v c b : ℂ) • γ b) := fun a => by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul, dgm_apply, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by push_cast; ring
  simp only [h1]
  rw [hv.iso]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end hilbert

end

end BeatLieb.V2.Nd
