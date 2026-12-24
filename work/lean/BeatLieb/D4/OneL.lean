module

public import BeatLieb.V2.Thm
public import BeatLieb.D4.OneD
public import BeatLieb.D4.CrtX

/-!
# The inequality of one variable for the certified polynomials

`gF p L` is the form of `p(θ)g` in the checker, `Gp P` the one in the count.
-/

@[expose] public section

namespace BeatLieb.D4.One

open BeatLieb.V2 (pv ad dv nx pv_ad trm pv_trm pv_smul)
open BeatLieb.D4 (gg gk gk_zero Gp P2)
open BeatLieb.D4.Dat (PA PB crtA crtB)
open Real

/-- `∑ p_k q_(k+i)` -/
def LI : List ℤ → ℕ → List ℤ
  | [], _ => []
  | p :: P, i => ad ((D4.ql i).map fun a => p * a) (LI P (i + 1))

noncomputable section

theorem pv_LI (P : List ℤ) (i : ℕ) (t : ℝ) :
    pv (LI P i) t = ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * pv (D4.ql (i + k)) t := by
  induction P generalizing i with
  | nil => simp [LI, pv]
  | cons p P ih =>
    rw [LI, pv_ad, pv_smul, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (by simp)
    rw [show i + 1 + k = i + (k + 1) by ring]
    simp

/-- `p(θ)g` in the form used by the checker -/
theorem Gp_eq (p : ℤ) (P : List ℤ) (x : ℝ) : Gp (p :: P) x = gF p (LI (p :: P) 0) x := by
  have h1 : ∀ k, gk (k + 1) x = x * pv (D4.ql (k + 1)) (x / (1 + x)) := fun _ => rfl
  rw [Gp, gF, pv_LI, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [h1, gk_zero, zero_add, D4.ql, pv, mul_zero, add_zero, Finset.mul_sum]
  rw [add_comm]
  refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun k _ => by ring)

theorem LIA : trm (LI PA 0) = tC.getD 0 [] := by decide +kernel
theorem LIB : trm (LI PB 0) = tD.getD 0 [] := by decide +kernel

theorem GpA (x : ℝ) : Gp PA x = gF 10000 (tC.getD 0 []) x := by
  rw [PA, Gp_eq, ← PA, ← LIA, gF_trm]
theorem GpB (x : ℝ) : Gp PB x = gF (-10000) (tD.getD 0 []) x := by
  rw [PB, Gp_eq, ← PB, ← LIB, gF_trm]

/-- multipliers (divided by the scale `10⁴` of the polynomials) -/
def cK : Fin 5 → ℝ := ![13.09012 / 10000, 0.01390912 / 10000, 0.0002290845 / 10000,
  0.000004986618 / 10000, 0.00000007656108 / 10000]
/-- couplings -/
def aK : Fin 5 → ℝ := ![1.112, 6.55, 27, 105, 450]
/-- polynomials -/
def PK : Fin 5 → List ℤ := ![PA, PB, PB, PB, PB]

theorem hD (μ : ℝ) (hμ : 0 < μ) : (if 1 < μ then (1 : ℝ) else 0)
    ≤ ∑ k, cK k * Gp (PK k) (aK k * μ) := by
  refine (one_ineq μ hμ).trans (le_of_eq ?_)
  simp only [Hj, atX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, At.f, ite_true,
    Fin.sum_univ_five, cK, aK, PK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  simp only [GpA, GpB]
  norm_num
  ring

/-- `β₀ = 3.95299876751106` -/
def beta0 : ℝ := 197649938375553 / 50000000000000

/-- the constant: `∑ c_k p_k(2) a_k² = β₀` -/
theorem sum_beta0 : ∑ k, cK k * (aK k ^ 2 * P2 (PK k)) = beta0 := by
  have h1 : P2 PA = 2390 := by
    simp only [P2, PA, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      List.getD_cons_zero, List.getD_cons_succ]
    norm_num
  have h2 : P2 PB = 1012 := by
    simp only [P2, PB, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      List.getD_cons_zero, List.getD_cons_succ]
    norm_num
  simp only [Fin.sum_univ_five, cK, aK, PK, beta0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h1, h2]
  norm_num

end

end BeatLieb.D4.One
