module

public import BeatLieb.V2.OneD
public import BeatLieb.Mag.Cell

/-!
# The checker for the exponential target in three dimensions

The summands are those of round 2. `covx`, `lowx`, `uppx` are the tests on an interval and at the two ends.
-/

@[expose] public section

namespace BeatLieb.Mag.D3

open BeatLieb.V2 (At okC okC_ok cf cf_eq Hj Hj_deriv Hj_tendsto lo_sum_le rem_le sum_cast sum_le')
open Real Filter Topology Set

/-- lower bound for the value at a centre -/
def c0 (X : List (At × ℚ)) (m : ℚ) : ℚ := ((X.map Prod.fst).map fun x => x.lo m).sum

/-- bound for the last derivative -/
def Bd (X : List (At × ℚ)) (m d : ℚ) : ℚ := (X.map fun x => x.1.r x.2 (m / (1 - d))).sum

/-- a chain of centres -/
def covx (σ : ℚ) (X : List (At × ℚ)) (n : ℕ) (l : ℚ) (cs : List (Bool × ℚ × ℚ × ℚ)) (h : ℚ) : Bool :=
  cox σ n (c0 X) (Bd X) (cf (X.map Prod.fst)) l cs h

/-- the lower end -/
def lowx (σ e : ℚ) (X : List (At × ℚ)) (r : ℚ) : Bool :=
  X.all (fun x => (x.1.L.getD 1 []).headD 0 == 0) &&
    lox σ e 2 (((X.map Prod.fst).map fun x => x.lowA r).sum / 2) r

/-- the upper end -/
def uppx (σ e : ℚ) (X : List (At × ℚ)) (r : ℚ) : Bool :=
  upx σ e (((X.map Prod.fst).map fun x => x.uppA r).sum / 2) r

noncomputable section

variable {σ : ℚ} {n : ℕ} {X : List (At × ℚ)}

theorem okY (hX : ∀ x ∈ X, okC (n + 4) x = true) : ∀ x ∈ X.map Prod.fst, x.ok (n + 4) = true := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact okC_ok (hX y hy)

theorem tdat (hX : ∀ x ∈ X, okC (n + 4) x = true) :
    Tdat n (Hj (X.map Prod.fst)) (c0 X) (Bd X) (cf (X.map Prod.fst)) where
  der hm _ hj s := Hj_deriv (okY hX) hm hj s
  low hm := lo_sum_le hX hm
  cf m _ hj := cf_eq _ m hj
  rem hm hd _ hs := rem_le hX hm hd hs

theorem covx_sound (hσ : 0 < σ) (hX : ∀ x ∈ X, okC (n + 4) x = true) {cs : List (Bool × ℚ × ℚ × ℚ)} {l h : ℚ}
    (hc : covx σ X n l cs h = true) {μ : ℝ} (h1 : (l : ℝ) < μ) (h2 : μ ≤ h) :
    fs σ μ ≤ Hj (X.map Prod.fst) 0 μ := cox_sound hσ (tdat hX) hc h1 h2

/-- **the inequality of one variable** from the tests -/
theorem onex (hσ : 0 < σ) (hX : ∀ x ∈ X, okC (n + 4) x = true) {e₀ e₁ r₀ r₁ : ℚ} (h0 : lowx σ e₀ X r₀ = true)
    (h1 : ∀ μ : ℝ, r₀ < μ → μ ≤ r₁ → fs σ μ ≤ Hj (X.map Prod.fst) 0 μ) (hr : r₀ < r₁)
    (h2 : uppx σ e₁ X r₁ = true) {μ : ℝ} (hμ : 0 < μ) : fs σ μ ≤ Hj (X.map Prod.fst) 0 μ := by
  have hr' : (r₀ : ℝ) < r₁ := by exact_mod_cast hr
  have D := tdat hX
  rcases le_or_gt μ r₀ with h3 | h3
  · simp only [lowx, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h0
    refine lox_sound hσ D (Hj_tendsto _) (k := 2) (by norm_num) h0.2 (fun y hy hyr => ?_) hμ h3
    have h4 : y ^ 2 / 2 * ((X.map Prod.fst).map fun x => ((x.lowA r₀ : ℚ) : ℝ)).sum
        ≤ Hj (X.map Prod.fst) 1 y := by
      rw [← List.sum_map_mul_left]
      refine sum_le' fun x hx => At.lowA_le (okY hX x hx) ?_ hy hyr
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact h0.1 z hz
    refine le_trans (le_of_eq ?_) h4
    rw [Rat.cast_div, sum_cast]
    push_cast
    ring
  · rcases le_or_gt μ r₁ with h4 | h4
    · exact h1 μ h3 h4
    · refine upx_sound hσ D h2 (fun y hy => ?_) (h1 _ hr' le_rfl) h4.le
      have h5 : 0 < r₁ := by
        simp only [uppx, upx, Bool.and_eq_true, decide_eq_true_eq] at h2
        exact h2.1.2
      have h6 : y / 2 * ((X.map Prod.fst).map fun x => ((x.uppA r₁ : ℚ) : ℝ)).sum
          ≤ Hj (X.map Prod.fst) 1 y := by
        rw [← List.sum_map_mul_left]
        exact sum_le' fun x hx => At.uppA_le (okY hX x hx) h5 hy
      refine le_trans (le_of_eq ?_) h6
      rw [Rat.cast_div, sum_cast]
      push_cast
      ring

end

end BeatLieb.Mag.D3
