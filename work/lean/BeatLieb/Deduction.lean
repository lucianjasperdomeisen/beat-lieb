module

public import BeatLieb.CertificateLong
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Field

/-!
# Theorem 2 implies the bound of Theorem 1 (Sections 3 and 8 of `proof.tex`)

Here `κ : ι → ℝ` is an arbitrary family of positive numbers with `∑ κ_j⁻² < ∞`. No operator occurs.
The two statements of Theorem 2 (monotonicity and upper bound of `P`) are hypotheses.
-/

@[expose] public section

namespace BeatLieb

noncomputable section

open Set Filter Topology

variable {ι : Type*} {κ : ι → ℝ}

/-- `P(α) = ∑ⱼ √α / (κⱼ (κⱼ + α))` -/
def P (κ : ι → ℝ) (α : ℝ) : ℝ := ∑' j, √α / (κ j * (κ j + α))

/-- the term by term derivative of `P` -/
def dP (κ : ι → ℝ) (α : ℝ) : ℝ := ∑' j, (κ j - α) / (2 * √α * κ j * (κ j + α) ^ 2)

theorem summable_inv_mul (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2) {a : ℝ}
    (ha : 0 ≤ a) : Summable fun j => 1 / (κ j * (κ j + a)) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hs
  · have := hκ j; positivity
  · have := hκ j
    rw [sq]
    gcongr
    linarith

theorem abs_term_le {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    |(k - a) / (k * (k + a) ^ 2)| ≤ 1 / k ^ 2 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < k * (k + a) ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |k - a| ≤ k + a := by rw [abs_le]; constructor <;> linarith
  calc |k - a| * k ^ 2 ≤ (k + a) * k ^ 2 := by gcongr
    _ = (k * (k + a)) * k := by ring
    _ ≤ (k * (k + a)) * (k + a) := by gcongr; linarith
    _ = 1 * (k * (k + a) ^ 2) := by ring

theorem summable_diff (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2) {a : ℝ}
    (ha : 0 < a) : Summable fun j => (κ j - a) / (κ j * (κ j + a) ^ 2) :=
  Summable.of_norm_bounded hs fun j => abs_term_le (hκ j) ha

/-- `P` may be differentiated term by term. -/
theorem hasDerivAt_P (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2) {α : ℝ}
    (hα : 0 < α) : HasDerivAt (P κ) (dP κ α) α := by
  have hu : Summable fun j => 1 / (2 * √(α / 2)) * (1 / κ j ^ 2) := hs.mul_left _
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioi (α / 2)) (y₀ := α) hu isOpen_Ioi
    isPreconnected_Ioi (g := fun j y => √y / (κ j * (κ j + y)))
    (g' := fun j y => (κ j - y) / (2 * √y * κ j * (κ j + y) ^ 2)) ?_ ?_ ?_ ?_ ?_
  · intro j y hy
    have h0 : 0 < α / 2 := by positivity
    have hy0 : 0 < y := lt_trans h0 hy
    have hk := hκ j
    have hsq : 0 < √y := Real.sqrt_pos.mpr hy0
    have h1 := (Real.hasDerivAt_sqrt hy0.ne').div
      (((hasDerivAt_id y).const_add (κ j)).const_mul (κ j)) (by simp only [id]; positivity)
    refine h1.congr_deriv ?_
    simp only [id]
    have hs2 : √y ^ 2 = y := Real.sq_sqrt hy0.le
    field_simp
    rw [hs2]; ring
  · intro j y hy
    have h0 : 0 < α / 2 := by positivity
    have hy0 : 0 < y := lt_trans h0 hy
    have hk := hκ j
    have h2 : 0 < √(α / 2) := Real.sqrt_pos.mpr (by positivity)
    have h3 : √(α / 2) ≤ √y := Real.sqrt_le_sqrt (le_of_lt hy)
    have h4 : (κ j - y) / (2 * √y * κ j * (κ j + y) ^ 2)
        = 1 / (2 * √y) * ((κ j - y) / (κ j * (κ j + y) ^ 2)) := by
      have : 0 < √y := h2.trans_le h3
      field_simp
    rw [h4, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * √y))]
    exact mul_le_mul (by gcongr) (abs_term_le hk hy0) (abs_nonneg _) (by positivity)
  · simp only [mem_Ioi]; linarith
  · have := (summable_inv_mul hκ hs hα.le).mul_left √α
    refine this.congr fun j => ?_
    rw [mul_one_div]
  · simp only [mem_Ioi]; linarith

/-- If `P` is nondecreasing on `(0,∞)`, its derivative is nonnegative. -/
theorem dP_nonneg (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2)
    (hmono : MonotoneOn (P κ) (Ioi 0)) {α : ℝ} (hα : 0 < α) : 0 ≤ dP κ α := by
  have h := hasDerivAt_P hκ hs hα
  have h1 : derivWithin (P κ) (Ioi 0) α = dP κ α :=
    h.hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hα)
  rw [← h1]
  exact hmono.derivWithin_nonneg

theorem finite_lt_one (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2) :
    {j | κ j < 1}.Finite := by
  have h : ∀ᶠ j in cofinite, 1 / κ j ^ 2 < 1 := (hs.tendsto_cofinite_zero).eventually (gt_mem_nhds one_pos)
  refine (Filter.eventually_cofinite.mp h).subset fun j hj => ?_
  have hk := hκ j
  simp only [mem_ofPred_eq, not_lt] at hj ⊢
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Proposition of Section 8.** Theorem 2 for the family `κ` (hypotheses `hmono`, `hbd`) and a
certificate `g` give a bound on the number of `κ_j` below `1`. -/
theorem count_le {K : Type*} [Fintype K] (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2)
    {I : ℝ} (hmono : MonotoneOn (P κ) (Ioi 0)) (hbd : ∀ α, 0 < α → P κ α ≤ 1 / (4 * Real.pi) * I)
    {B M : ℝ} (hB : 0 < B) (hM : 0 < M) (a b : K → ℝ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (hg1 : ∀ x, 0 < x → x ≤ 1 → x ≤ B / (x + M) + ∑ k, b k * ((a k - x) / (x + a k) ^ 2))
    (hg0 : ∀ x, 1 ≤ x → 0 ≤ B / (x + M) + ∑ k, b k * ((a k - x) / (x + a k) ^ 2)) :
    {j | κ j < 1}.Finite ∧ ({j | κ j < 1}.ncard : ℝ) ≤ B / (4 * Real.pi * √M) * I := by
  have hfin := finite_lt_one hκ hs
  refine ⟨hfin, ?_⟩
  set G : ℝ → ℝ := fun x => B / (x + M) + ∑ k, b k * ((a k - x) / (x + a k) ^ 2) with hG
  have hsM := summable_inv_mul hκ hs hM.le
  have hsa := fun k => summable_diff hκ hs (ha k)
  -- the summand `g(κ)/κ` as a combination of the summands of `P(M)` and `P'(a_k)`
  have hterm : ∀ j, G (κ j) / κ j = B * (1 / (κ j * (κ j + M)))
      - ∑ k, b k * ((κ j - a k) / (κ j * (κ j + a k) ^ 2)) := by
    intro j
    have hk := hκ j
    have hsum : (∑ k, b k * ((a k - κ j) / (κ j + a k) ^ 2)) / κ j
        = - ∑ k, b k * ((κ j - a k) / (κ j * (κ j + a k) ^ 2)) := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := ha k
      field_simp
      ring
    rw [hG]; simp only
    rw [add_div, hsum, ← sub_eq_add_neg]
    congr 1
    field_simp
  have hS1 : Summable fun j => ∑ k, b k * ((κ j - a k) / (κ j * (κ j + a k) ^ 2)) :=
    summable_sum fun k _ => (hsa k).mul_left _
  have hS : Summable fun j => G (κ j) / κ j := by
    simp_rw [hterm]; exact (hsM.mul_left B).sub hS1
  have hnonneg : ∀ j, 0 ≤ G (κ j) / κ j := by
    intro j
    have hk := hκ j
    refine div_nonneg ?_ hk.le
    rcases le_or_gt (κ j) 1 with h | h
    · exact hk.le.trans (hg1 _ hk h)
    · exact hg0 _ h.le
  -- the count is at most the sum of `g(κ)/κ`
  have hcount : ({j | κ j < 1}.ncard : ℝ) ≤ ∑' j, G (κ j) / κ j := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    calc ((hfin.toFinset.card : ℕ) : ℝ) = ∑ j ∈ hfin.toFinset, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ hfin.toFinset, G (κ j) / κ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : κ j < 1 := by simpa using hj
          rw [le_div_iff₀ (hκ j), one_mul]
          exact hg1 _ (hκ j) hj1.le
      _ ≤ ∑' j, G (κ j) / κ j := hS.sum_le_tsum _ fun j _ => hnonneg j
  -- evaluate the sum
  have hPM : ∑' j, 1 / (κ j * (κ j + M)) = P κ M / √M := by
    unfold P
    rw [← tsum_div_const]
    refine tsum_congr fun j => ?_
    have := hκ j
    have : 0 < √M := Real.sqrt_pos.mpr hM
    field_simp
  have hdP : ∀ k, ∑' j, (κ j - a k) / (κ j * (κ j + a k) ^ 2) = 2 * √(a k) * dP κ (a k) := by
    intro k
    unfold dP
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have := hκ j
    have : 0 < √(a k) := Real.sqrt_pos.mpr (ha k)
    field_simp
  have hval : ∑' j, G (κ j) / κ j
      = B * (P κ M / √M) - ∑ k, b k * (2 * √(a k) * dP κ (a k)) := by
    simp_rw [hterm]
    rw [(hsM.mul_left B).tsum_sub hS1, tsum_mul_left, hPM,
      Summable.tsum_finsetSum fun k _ => (hsa k).mul_left _]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left, hdP]
  have hdrop : 0 ≤ ∑ k, b k * (2 * √(a k) * dP κ (a k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hb k)
      (mul_nonneg (by positivity) (dP_nonneg hκ hs hmono (ha k)))
  have hsqM : 0 < √M := Real.sqrt_pos.mpr hM
  calc ({j | κ j < 1}.ncard : ℝ) ≤ B * (P κ M / √M) - ∑ k, b k * (2 * √(a k) * dP κ (a k)) :=
        hcount.trans hval.le
    _ ≤ B * (P κ M / √M) := by linarith
    _ ≤ B * (1 / (4 * Real.pi) * I / √M) := by gcongr; exact hbd M hM
    _ = B / (4 * Real.pi * √M) * I := by
        have := Real.pi_pos
        field_simp

/-- **Theorem 1 from Theorem 2, short certificate**: the constant `444925/(1259712 π)`. -/
theorem count_le_short (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2)
    {I : ℝ} (hmono : MonotoneOn (P κ) (Ioi 0)) (hbd : ∀ α, 0 < α → P κ α ≤ 1 / (4 * Real.pi) * I) :
    {j | κ j < 1}.Finite ∧
      ({j | κ j < 1}.ncard : ℝ) ≤ 444925 / (1259712 * Real.pi) * I := by
  have key : ∀ x : ℝ, 0 < x → (34225 / 729 / 8 * (13 / 9)) / (x + 36)
      + ∑ k : Fin 2, (![34225 / 729 / 8 * (4 / 9), 34225 / 729 / 8] k)
        * ((![36, 4] k - x) / (x + ![36, 4] k) ^ 2) = x * Psi x := by
    intro x hx
    rw [Psi_eq hx]
    simp [Fin.sum_univ_two]
    field_simp
    ring
  have h := count_le hκ hs hmono hbd (B := 34225 / 729 / 8 * (13 / 9)) (M := 36)
    (by norm_num) (by norm_num) ![36, 4] ![34225 / 729 / 8 * (4 / 9), 34225 / 729 / 8]
    (by intro k; fin_cases k <;> norm_num) (by intro k; fin_cases k <;> norm_num)
    (by intro x hx hx1; rw [key x hx]; nlinarith [one_le_Psi hx hx1])
    (by intro x hx; rw [key x (by linarith)]; exact mul_nonneg (by linarith) (Psi_nonneg (by linarith)))
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  have h36 : √(36 : ℝ) = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h36]
  have := Real.pi_pos
  field_simp
  ring

/-- **Theorem 1 from Theorem 2, long certificate**: the constant `139.7290889/(400 π)`. -/
theorem count_le_long (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => 1 / κ j ^ 2)
    {I : ℝ} (hmono : MonotoneOn (P κ) (Ioi 0)) (hbd : ∀ α, 0 < α → P κ α ≤ 1 / (4 * Real.pi) * I) :
    {j | κ j < 1}.Finite ∧
      ({j | κ j < 1}.ncard : ℝ) ≤ 139.7290889 / (400 * Real.pi) * I := by
  have key : ∀ x : ℝ, 139.7290889 / (x + 10000)
      + ∑ k : Fin 6, (![6.3292795, 13.3732819, 26.7644257, 43.3895994, 42.2107787, 7.6596867] k)
        * ((![4.38, 76, 515, 2300, 6500, 10000] k - x) / (x + ![4.38, 76, 515, 2300, 6500, 10000] k) ^ 2)
      = g x := by
    intro x
    simp [Fin.sum_univ_succ, g, atom]
    ring
  have h := count_le hκ hs hmono hbd (B := 139.7290889) (M := 10000)
    (by norm_num) (by norm_num) ![4.38, 76, 515, 2300, 6500, 10000]
    ![6.3292795, 13.3732819, 26.7644257, 43.3895994, 42.2107787, 7.6596867]
    (by intro k; fin_cases k <;> norm_num) (by intro k; fin_cases k <;> norm_num)
    (by intro x hx hx1; rw [key x]; exact le_g hx hx1)
    (by intro x hx; rw [key x]; exact (g_pos (by linarith)).le)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  have h4 : √(10000 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h4]
  have := Real.pi_pos
  field_simp
  ring

/-! ## The numbers -/

theorem short_constant_lt : 444925 / (1259712 * Real.pi) < 0.11243 := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_d6]

theorem long_constant_lt : 139.7290889 / (400 * Real.pi) < 0.1112 := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_d6]

end

end BeatLieb
