module

public import BeatLieb.D4.OneL
public import BeatLieb.D4.CrtY
public import BeatLieb.Mag.Link4
public import BeatLieb.Mag.OneD4

/-!
# The Cwikel–Lieb–Rozenblum bound in four dimensions with a magnetic field

**Theorem 1 of `proof6.tex`.** Let `A₁, …, A₄ ∈ L²_loc(ℝ⁴)` have Hermitian `ν × ν` matrices as values, let `V` be a
real function with `V₊ ∈ L²(ℝ⁴)` and `V₋ ∈ L¹_loc(ℝ⁴)`. Then `N_A(V) ≤ ν β₄ L_cl(4) ∫ V₊²` with
`β₄ = 16500113199971/(4·10¹²) = 4.12502…` and `L_cl(4) = 1/(32π²)`. Nothing is assumed.
-/

@[expose] public section

namespace BeatLieb.Mag

open MeasureTheory Real
open scoped ENNReal
open BeatLieb.V2 (trm)
open BeatLieb.D4.One (LI Gp_eq gF gF_trm At Hj)
open BeatLieb.D4.Dat (PC PD crtC crtD)

namespace D4

theorem LIA : trm (LI PC 0) = tA.getD 0 [] := by decide +kernel
theorem LIB : trm (LI PD 0) = tB.getD 0 [] := by decide +kernel

noncomputable section

theorem GpA (x : ℝ) : BeatLieb.D4.Gp PC x = gF 10000 (tA.getD 0 []) x := by
  rw [PC, Gp_eq, ← PC, ← LIA, gF_trm]
theorem GpB (x : ℝ) : BeatLieb.D4.Gp PD x = gF (-10000) (tB.getD 0 []) x := by
  rw [PD, Gp_eq, ← PD, ← LIB, gF_trm]

/-- multipliers (divided by the scale `10⁴` of the polynomials) -/
def cK : Fin 5 → ℝ := ![2.6743 / 10000, 0.0078685 / 10000, 0.000058201 / 10000,
  0.00000050539 / 10000, 0.0000000027247 / 10000]
/-- couplings -/
def aK : Fin 5 → ℝ := ![1.375, 6.95, 32, 140, 700]
/-- polynomials -/
def PK : Fin 5 → List ℤ := ![PC, PD, PD, PD, PD]

/-- the inequality of one variable in the form of the paper, with `μ = 1/κ` -/
theorem hD (μ : ℝ) (hμ : 0 < μ) : fs 2 μ ≤ BeatLieb.D4.Nd.Phi cK aK PK μ := by
  have h0 := one_ineq μ hμ
  rw [show ((2 : ℚ) : ℝ) = 2 by norm_num] at h0
  refine h0.trans (le_of_eq ?_)
  simp only [BeatLieb.D4.Nd.Phi, Hj, atX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    BeatLieb.D4.One.At.f, ite_true, Fin.sum_univ_five, cK, aK, PK, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  push_cast
  simp only [GpA, GpB]
  norm_num
  ring

/-- `β₄ = 4.12502829999275` -/
def beta4 : ℝ := 16500113199971 / 4000000000000

theorem beta4_bounds : 4.12502 < beta4 ∧ beta4 < 4.12503 := by constructor <;> norm_num [beta4]

/-- the constant: `∑ c_k p_k(2) a_k² = β₄` -/
theorem sum_beta4 : ∑ k, cK k * (aK k ^ 2 * BeatLieb.D4.P2 (PK k)) = beta4 := by
  have h1 : BeatLieb.D4.P2 PC = 7660 := by
    simp only [BeatLieb.D4.P2, PC, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
    norm_num
  have h2 : BeatLieb.D4.P2 PD = 5590 := by
    simp only [BeatLieb.D4.P2, PD, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
    norm_num
  simp only [Fin.sum_univ_five, cK, aK, PK, beta4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h1, h2]
  norm_num

/-- the bound for `V = v²`, `0 ≤ v ∈ C_c^∞(ℝ⁴)` -/
theorem bdM (ν : ℕ) : BdM 4 ν (ν * (beta4 * (1 / (32 * π ^ 2)))) := by
  have hk : ∀ k, PK k = PC ∨ PK k = PD := by decide
  have h2 : ∀ k, 0 ≤ BeatLieb.D4.P2 (PK k) := by
    intro k
    rcases hk k with h | h <;> rw [h] <;>
    · simp only [BeatLieb.D4.P2, PC, PD, List.length_cons, List.length_nil, Finset.sum_range_succ,
        Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
      norm_num
  rw [← sum_beta4]
  refine bdM4 (c := cK) (a := aK) (P := PK) ?_ ?_ ?_ ?_ h2 ?_ hD
  · intro k; fin_cases k <;> simp [cK] <;> norm_num
  · intro k; fin_cases k <;> simp [aK] <;> norm_num
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k
    exact if h : PK k = PC then h ▸ crtC else ((hk k).resolve_left h) ▸ crtD

end

end D4

/-- **Theorem 1 of `proof6.tex`: the bound in four dimensions for every magnetic field.** -/
theorem theorem1_mag4 {ν : ℕ}
    (A : Fin 4 → EuclideanSpace ℝ (Fin 4) → Matrix (Fin ν) (Fin ν) ℂ) (hA : IsPotential A)
    (V : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) 2 volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (NA A V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (16500113199971 / 4000000000000 / (32 * π ^ 2)) * ∫ x, max (V x) 0 ^ 2) := by
  have e1 : (((4 : ℕ) : ℝ≥0∞) / 2) = 2 := by
    rw [show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right (by norm_num)
      (by norm_num)]
  have h := NA_le_of_bdM (d := 4) (by norm_num) (by rw [D4.beta4]; positivity) (D4.bdM ν) hA V
    (by rw [e1]; exact hplus) hminus
  have e2 : (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [e2, rpow_natCast] at h
  rwa [D4.beta4, mul_one_div] at h

end BeatLieb.Mag
