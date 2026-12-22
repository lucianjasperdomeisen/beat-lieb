module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

/-!
# The two certificates (Sections 3 and 8 of `proof.tex`)

Everything in this file is elementary algebra with exact rational numbers.
The variable `k` is the paper's `κ`.
-/

@[expose] public section

namespace BeatLieb

noncomputable section

/-! ## Short certificate -/

/-- `Ψ(κ) = c (κ-28)² / (κ (κ+4)² (κ+36)²)` with `c = 34225/729`. -/
def Psi (k : ℝ) : ℝ := 34225 / 729 * (k - 28) ^ 2 / (k * (k + 4) ^ 2 * (k + 36) ^ 2)

theorem Psi_nonneg {k : ℝ} (hk : 0 < k) : 0 ≤ Psi k := by
  unfold Psi; positivity

/-- `Ψ ≥ 1` on `(0,1]`. -/
theorem one_le_Psi {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : 1 ≤ Psi k := by
  unfold Psi
  rw [le_div_iff₀ (by positivity), one_mul]
  have h1 : k * (k + 4) ^ 2 * (k + 36) ^ 2 ≤ 1 * (1 + 4) ^ 2 * (1 + 36) ^ 2 := by gcongr
  have h2 : (27 : ℝ) ^ 2 ≤ (k - 28) ^ 2 := by nlinarith
  calc k * (k + 4) ^ 2 * (k + 36) ^ 2 ≤ 1 * (1 + 4) ^ 2 * (1 + 36) ^ 2 := h1
    _ = 34225 / 729 * (27 : ℝ) ^ 2 := by norm_num
    _ ≤ 34225 / 729 * (k - 28) ^ 2 := by gcongr

/-- The partial fraction identity for `Ψ` used in Section 3. -/
theorem Psi_eq {k : ℝ} (hk : 0 < k) :
    Psi k = 34225 / 729 / 8 * (13 / 9 * (1 / (k * (k + 36)))
      - 4 / 9 * ((k - 36) / (k * (k + 36) ^ 2)) - (k - 4) / (k * (k + 4) ^ 2)) := by
  unfold Psi; field_simp; ring

/-! ## Long certificate -/

/-- One summand `b (a - κ)/(κ + a)²` of the function `g`. -/
def atom (a b k : ℝ) : ℝ := b * ((a - k) / (k + a) ^ 2)

/-- The function `g` of Section 8, with the numbers of the table (exact decimals). -/
def g (k : ℝ) : ℝ :=
  139.7290889 / (k + 10000) + atom 4.38 6.3292795 k + atom 76 13.3732819 k
    + atom 515 26.7644257 k + atom 2300 43.3895994 k + atom 6500 42.2107787 k
    + atom 10000 7.6596867 k

/-- each summand of `g` is decreasing on `[0,1]` -/
theorem atom_anti {a b k : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) (hk1 : k ≤ 1) :
    atom a b 1 ≤ atom a b k := by
  unfold atom
  refine mul_le_mul_of_nonneg_left ?_ hb
  have h0 : 0 < a := by linarith
  have h1 : 0 ≤ a - k := by linarith
  gcongr

theorem le_g {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : k ≤ g k := by
  have h0 : (139.7290889 : ℝ) / (1 + 10000) ≤ 139.7290889 / (k + 10000) := by gcongr
  have h1 := atom_anti (a := 4.38) (b := 6.3292795) (by norm_num) (by norm_num) hk hk1
  have h2 := atom_anti (a := 76) (b := 13.3732819) (by norm_num) (by norm_num) hk hk1
  have h3 := atom_anti (a := 515) (b := 26.7644257) (by norm_num) (by norm_num) hk hk1
  have h4 := atom_anti (a := 2300) (b := 43.3895994) (by norm_num) (by norm_num) hk hk1
  have h5 := atom_anti (a := 6500) (b := 42.2107787) (by norm_num) (by norm_num) hk hk1
  have h6 := atom_anti (a := 10000) (b := 7.6596867) (by norm_num) (by norm_num) hk hk1
  have h7 : (1 : ℝ) ≤ g 1 := by unfold g atom; norm_num
  unfold g at h7 ⊢
  linarith

end

end BeatLieb
