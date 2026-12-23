module

public import BeatLieb.V2.Crt
public import BeatLieb.V2.Lim
public import BeatLieb.V2.Link
public import BeatLieb.V2.Ray
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The weak form of `p(θ) R ≥ 0`

A certificate gives `∫ ψ(s) R(e^(s₀+s)) ds ≥ 0`, where `ψ = ∑ (-1)^k p_k χ^(k)` and
`χ(s) = (S² - s²)^7` on `[-S, S]`.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real Filter Topology Set intervalIntegral

noncomputable section

/-! ### The test function -/

/-- the polynomial `(S² - X²)^7` -/
def chP (S : ℝ) : Polynomial ℝ := (Polynomial.C (S ^ 2) - Polynomial.X ^ 2) ^ 7

/-- the derivatives of the test function -/
def chi (S : ℝ) (k : ℕ) (s : ℝ) : ℝ := ((Polynomial.derivative^[k]) (chP S)).eval s

theorem chi_zero (S s : ℝ) : chi S 0 s = (S ^ 2 - s ^ 2) ^ 7 := by
  simp [chi, chP]

theorem chi_deriv (S : ℝ) (k : ℕ) (s : ℝ) : HasDerivAt (chi S k) (chi S (k + 1) s) s := by
  have h1 := ((Polynomial.derivative^[k]) (chP S)).hasDerivAt s
  rwa [← Function.iterate_succ_apply' (f := Polynomial.derivative)] at h1

theorem chi_cont (S : ℝ) (k : ℕ) : Continuous (chi S k) :=
  continuous_iff_continuousAt.mpr fun s => (chi_deriv S k s).continuousAt

theorem chi_edge {S s : ℝ} (hs : s ^ 2 = S ^ 2) {k : ℕ} (hk : k ≤ 6) : chi S k s = 0 := by
  have h1 := Polynomial.pow_sub_dvd_iterate_derivative_pow
    (Polynomial.C (S ^ 2) - Polynomial.X ^ 2 : Polynomial ℝ) 7 k
  obtain ⟨q, hq⟩ := h1
  rw [chi, chP, hq, Polynomial.eval_mul, Polynomial.eval_pow]
  have h2 : (Polynomial.C (S ^ 2) - Polynomial.X ^ 2 : Polynomial ℝ).eval s = 0 := by simp [hs]
  rw [h2, zero_pow (by omega), zero_mul]

/-- integration by parts, `k` times -/
theorem parts (S : ℝ) {n : ℕ} (hn : n ≤ 7) {g : ℕ → ℝ → ℝ}
    (hg : ∀ k, k + 1 < n → ∀ s, HasDerivAt (g k) (g (k + 1) s) s) (hc : ∀ k < n, Continuous (g k))
    {k : ℕ} (hk : k < n) (j : ℕ) (hj : j + k ≤ 7) :
    ∫ s in (-S)..S, chi S j s * g k s = (-1) ^ k * ∫ s in (-S)..S, chi S (j + k) s * g 0 s := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have h1 := integral_mul_deriv_eq_deriv_mul (a := -S) (b := S) (u := chi S j) (v := g k)
      (u' := chi S (j + 1)) (v' := g (k + 1)) (fun s _ => chi_deriv S j s) (fun s _ => hg k hk s)
      ((chi_cont S _).intervalIntegrable _ _) ((hc _ hk).intervalIntegrable _ _)
    rw [h1, chi_edge rfl (by omega), chi_edge (by ring) (by omega), ih (by omega) (j + 1) (by omega),
      show j + 1 + k = j + (k + 1) by ring]
    ring

/-- the test function of the weak inequality -/
def psi (P : List ℤ) (S s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * ((-1) ^ k * chi S k s)

theorem psi_cont (P : List ℤ) (S : ℝ) : Continuous (psi P S) :=
  continuous_finsetSum _ fun k _ => (((chi_cont S k).const_mul _).const_mul _)

theorem int_sum {a b : ℝ} (n : ℕ) {f : ℕ → ℝ → ℝ} (hf : ∀ k < n, Continuous (f k)) (c : ℕ → ℝ) :
    ∫ s in a..b, ∑ k ∈ Finset.range n, c k * f k s
      = ∑ k ∈ Finset.range n, c k * ∫ s in a..b, f k s := by
  rw [intervalIntegral.integral_finsetSum (f := fun k s => c k * f k s) fun k hk =>
    ((hf k (Finset.mem_range.mp hk)).const_mul _).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

theorem parts_sum (S : ℝ) {P : List ℤ} (hn : P.length ≤ 7) {g : ℕ → ℝ → ℝ}
    (hg : ∀ k, k + 1 < P.length → ∀ s, HasDerivAt (g k) (g (k + 1) s) s)
    (hc : ∀ k < P.length, Continuous (g k)) (h0 : Continuous (g 0)) :
    ∫ s in (-S)..S, chi S 0 s * ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * g k s
      = ∫ s in (-S)..S, psi P S s * g 0 s := by
  have e1 : ∀ s, chi S 0 s * ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * g k s
      = ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * (chi S 0 s * g k s) := fun s => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ s, psi P S s * g 0 s
      = ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * ((-1) ^ k * (chi S k s * g 0 s)) := fun s => by
    rw [psi, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e1, e2]
  refine (int_sum P.length (f := fun k s => chi S 0 s * g k s)
    (fun k hk => (chi_cont S 0).mul (hc k hk)) fun k => (P.getD k 0 : ℝ)).trans
    (Eq.trans ?_ (int_sum P.length (f := fun k s => (-1) ^ k * (chi S k s * g 0 s))
      (fun k _ => ((chi_cont S k).mul h0).const_mul _) fun k => (P.getD k 0 : ℝ)).symm)
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_const_mul, parts S hn hg hc (Finset.mem_range.mp hk) 0 (by
      have := Finset.mem_range.mp hk; omega), zero_add]

/-! ### Combinations of words as functions of `(s, σ)` -/

/-- combinations of differences of words -/
def Hf (T : ℕ → List (ℕ × ℕ) → ℝ) (hc : List (ℚ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) : ℝ :=
  (hc.map fun x => (x.1 : ℝ) * (T x.2.1 x.2.2.1 - T x.2.1 x.2.2.2)).sum

section
variable {φ : E3 → ℂ} (h : RT φ) {δ : ℝ}

theorem Vw.le {m : ℕ} {ps : List (ℕ × ℕ)} (hp : Vw m ps) : ∀ p ∈ ps, p.1 ≤ m ∧ p.2 ≤ m :=
  fun p h1 => ⟨(hp.2 p h1).1.le, (hp.2 p h1).2.le⟩

theorem ev_ds (hδ : 0 ≤ δ) {L : Cb} (hL : ∀ x ∈ L, Vw x.2.1 x.2.2) (s σ : ℝ) :
    HasDerivAt (fun s => ev (TT h δ s σ) L) (ev (thT (TT h δ s σ)) L) s := by
  induction L with
  | nil => exact hasDerivAt_const _ _
  | cons x L ih =>
    have h1 := hL x (by simp)
    exact ((TT_ds h hδ h1.1 h1.le s σ).const_mul _).add (ih fun y hy => hL y (by simp [hy]))

theorem ev_cont (hδ : 0 < δ) {L : Cb} (hL : ∀ x ∈ L, Vw x.2.1 x.2.2) :
    Continuous fun z : ℝ × ℝ => ev (TT h δ z.1 z.2) L := by
  induction L with
  | nil => exact continuous_const
  | cons x L ih =>
    have h1 := hL x (by simp)
    exact ((TT_cont h hδ h1.1 h1.le).const_mul _).add (ih fun y hy => hL y (by simp [hy]))

theorem omT_cont (hδ : 0 < δ) {m : ℕ} {ps : List (ℕ × ℕ)} (hp : Vw m ps) :
    Continuous fun z : ℝ × ℝ => omT (TT h δ z.1 z.2) m ps := by
  refine ((TT_cont h hδ hp.1 hp.le).const_mul _).sub (continuous_finsetSum _ fun g _ => ?_)
  refine TT_cont h hδ (by rw [List.length_map]; have := hp.1; omega) fun p h1 => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
  exact ⟨af_le (hp.le q hq).1, af_le (hp.le q hq).2⟩

variable {hc : List (ℚ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))}
  (hv : ∀ x ∈ hc, Vw x.2.1 x.2.2.1 ∧ Vw x.2.1 x.2.2.2 ∧ x.2.2.1.length = x.2.2.2.length)
include hv

theorem Hf_dσ (hδ : 0 ≤ δ) (s σ : ℝ) :
    HasDerivAt (fun σ => Hf (TT h δ s σ) hc) (Hf (omT (TT h δ s σ)) hc) σ := by
  induction hc with
  | nil => exact hasDerivAt_const _ _
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    exact (((TT_dσ h hδ h1.1 h1.le s σ).sub (TT_dσ h hδ h2.1 h2.le s σ)).const_mul _).add
      (ih fun y hy => hv y (by simp [hy]))

theorem Hf_om_cont (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ => Hf (omT (TT h δ z.1 z.2)) hc := by
  induction hc with
  | nil => exact continuous_const
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    exact (((omT_cont h hδ h1).sub (omT_cont h hδ h2)).const_mul _).add
      (ih fun y hy => hv y (by simp [hy]))

theorem Hf_cont (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ => Hf (TT h δ z.1 z.2) hc := by
  induction hc with
  | nil => exact continuous_const
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    exact (((TT_cont h hδ h1.1 h1.le).sub (TT_cont h hδ h2.1 h2.le)).const_mul _).add
      (ih fun y hy => hv y (by simp [hy]))

theorem Hf_low (hδ : 0 < δ) (S : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → σ ≤ S →
    |Hf (TT h δ s σ) hc| ≤ C * exp σ := by
  induction hc with
  | nil => exact ⟨0, le_rfl, fun s σ _ _ => by simp [Hf]⟩
  | cons x L ih =>
    obtain ⟨h1, h2, _⟩ := hv x (by simp)
    obtain ⟨C, hC, h3⟩ := ih fun y hy => hv y (by simp [hy])
    obtain ⟨C₁, hC₁, h4⟩ := TT_low h hδ S h1.1 h1.le
    obtain ⟨C₂, hC₂, h5⟩ := TT_low h hδ S h2.1 h2.le
    refine ⟨|(x.1 : ℝ)| * (C₁ + C₂) + C, by positivity, fun s σ hs hσ => ?_⟩
    have e1 : Hf (TT h δ s σ) (x :: L)
        = x.1 * (TT h δ s σ x.2.1 x.2.2.1 - TT h δ s σ x.2.1 x.2.2.2) + Hf (TT h δ s σ) L := rfl
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h6 := (abs_sub (TT h δ s σ x.2.1 x.2.2.1) (TT h δ s σ x.2.1 x.2.2.2)).trans
      (add_le_add (h4 s σ hs hσ) (h5 s σ hs hσ))
    have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg (x.1 : ℝ))
    have h8 := h3 s σ hs hσ
    linarith

theorem Hf_high (hδ : 0 < δ) (S : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s σ : ℝ, |s| ≤ S → 0 ≤ σ →
    |Hf (TT h δ s σ) hc| ≤ C * exp (-(σ / 2)) := by
  induction hc with
  | nil => exact ⟨0, le_rfl, fun s σ _ _ => by simp [Hf]⟩
  | cons x L ih =>
    obtain ⟨h1, h2, h0⟩ := hv x (by simp)
    obtain ⟨C, hC, h3⟩ := ih fun y hy => hv y (by simp [hy])
    obtain ⟨C₁, hC₁, h4⟩ := TT_high h hδ S h1.1 h0 h1.le h2.le
    refine ⟨|(x.1 : ℝ)| * C₁ + C, by positivity, fun s σ hs hσ => ?_⟩
    have e1 : Hf (TT h δ s σ) (x :: L)
        = x.1 * (TT h δ s σ x.2.1 x.2.2.1 - TT h δ s σ x.2.1 x.2.2.2) + Hf (TT h δ s σ) L := rfl
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h7 := mul_le_mul_of_nonneg_left (h4 s σ hs hσ) (abs_nonneg (x.1 : ℝ))
    have h8 := h3 s σ hs hσ
    linarith

end

end

end BeatLieb.V2
