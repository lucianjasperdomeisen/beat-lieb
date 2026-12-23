module

public import BeatLieb.V2.OneD
public import BeatLieb.V2.Gen

/-!
# The theorem from the two certificates
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Real
open scoped ENNReal

/-- `10⁶ p₁` -/
def P1 : List ℤ := [1000000, -1014520, -10860, 455960, -191610, 22960, -157]
/-- `10⁴ p₂` -/
def P2 : List ℤ := [-10000, -743, 51667, 23119, 11307, -41, -542]

/-- `∑ 2 p_k q_(k+i)` -/
def LI : List ℤ → ℕ → List ℤ
  | [], _ => []
  | p :: P, i => ad ((ql i).map fun a => p * a) (LI P (i + 1))

noncomputable section

theorem pv_smul (p : ℤ) (l : List ℤ) (t : ℝ) : pv (l.map fun a => p * a) t = p * pv l t := by
  induction l with
  | nil => simp [pv]
  | cons a l ih => simp only [List.map_cons, pv, ih]; push_cast; ring

theorem pv_LI (P : List ℤ) (i : ℕ) (t : ℝ) :
    pv (LI P i) t = ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * pv (ql (i + k)) t := by
  induction P generalizing i with
  | nil => simp [LI, pv]
  | cons p P ih =>
    rw [LI, pv_ad, pv_smul, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (by simp)
    rw [show i + 1 + k = i + (k + 1) by ring]
    simp

/-- `p(θ)ρ` in the form used by the checker -/
theorem Gp_eq (p : ℤ) (P : List ℤ) (x : ℝ) : Gp (p :: P) x = gF p (LI (p :: P) 0) x := by
  have h1 : ∀ k, gk (k + 1) x = x * pv (ql (k + 1)) (x / (1 + x)) / 2 := fun _ => rfl
  rw [Gp, gF, pv_LI, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [h1, gk_zero, zero_add, ql, pv, mul_zero, add_zero, Finset.mul_sum, Finset.sum_div]
  rw [add_comm]
  refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun k _ => by ring)

theorem LI1 : trm (LI P1 0) = tA.getD 0 [] := by decide +kernel
theorem LI2 : trm (LI P2 0) = tB.getD 0 [] := by decide +kernel

theorem Gp1 (x : ℝ) : Gp P1 x = gF 1000000 (tA.getD 0 []) x := by
  rw [P1, Gp_eq, ← P1, ← LI1, gF_trm]
theorem Gp2 (x : ℝ) : Gp P2 x = gF (-10000) (tB.getD 0 []) x := by
  rw [P2, Gp_eq, ← P2, ← LI2, gF_trm]

/-- multipliers (divided by the scale of the polynomial) -/
def cK : Fin 8 → ℝ := ![11.12211 / 1000000, 9.922574 / 1000000, 3.929599 / 1000000,
  0.007810101 / 10000, 0.0004369510 / 10000, 0.00001820364 / 10000, 0.00001578897 / 10000,
  0.0000006436601 / 10000]
/-- couplings -/
def aK : Fin 8 → ℝ := ![1.278, 1.288, 1.290, 6.60, 32, 100, 102, 275]
/-- polynomials -/
def PK : Fin 8 → List ℤ := ![P1, P1, P1, P2, P2, P2, P2, P2]

theorem hD (μ : ℝ) (hμ : 0 < μ) : (if 1 < μ then (1 : ℝ) else 0)
    ≤ 1.0551 / √289 * sm 289 μ - ∑ k, cK k * Gp (PK k) (aK k * μ) := by
  refine (one_ineq μ hμ).trans (le_of_eq ?_)
  have h17 : √(289 : ℝ) = 17 := by
    rw [show (289 : ℝ) = 17 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have hw : gF 0 (tW.getD 0 []) (289 * μ) = 289 * sm 289 μ := by
    have h1 : (1 : ℝ) + 289 * μ ≠ 0 := by positivity
    simp only [gF, tW, List.getD_cons_zero, pv, sm]
    push_cast
    field_simp
    ring
  rw [h17]
  simp only [Hj, atX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, At.f, ite_true,
    Fin.sum_univ_eight, cK, aK, PK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  rw [hw]
  simp only [Gp1, Gp2]
  norm_num
  ring

/-- the bound for `V = φ²` -/
theorem Bd_of (C1 : Crt P1) (C2 : Crt P2) : Bd (1.0551 / (4 * π)) := by
  intro φ h n u E₀ hE₀ hu
  have hk : ∀ k, PK k = P1 ∨ PK k = P2 := by decide
  refine cnt_le h (c := cK) (a := aK) (P := PK) ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) hD u hE₀ hu
  · intro k; fin_cases k <;> simp [cK] <;> norm_num
  · intro k; fin_cases k <;> simp [aK] <;> norm_num
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k
    exact if h : PK k = P1 then h ▸ C1 else ((hk k).resolve_left h) ▸ C2

/-- the theorem, from the two certificates -/
theorem thm_of (C1 : Crt P1) (C2 : Crt P2) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (10551 / (40000 * π) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) := by
  have h := N_of_bd (κ := 1.0551 / (4 * π)) (by positivity) (Bd_of C1 C2) V hplus hminus
  have e : (1.0551 : ℝ) / (4 * π) = 10551 / (40000 * π) := by
    have := pi_pos
    field_simp
    norm_num
  rwa [e] at h

end

end BeatLieb.V2
