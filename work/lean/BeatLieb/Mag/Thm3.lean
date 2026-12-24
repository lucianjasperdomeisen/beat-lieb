module

public import BeatLieb.V2.Thm
public import BeatLieb.Mag.Link3
public import BeatLieb.Mag.OneD3
public import BeatLieb.Mag.Crt3

/-!
# The Cwikel–Lieb–Rozenblum bound in three dimensions with a magnetic field

**Theorem 1 of `proof5.tex`.** Let `A₁, A₂, A₃ ∈ L²_loc(ℝ³)` have Hermitian `ν × ν` matrices as values, let `V` be
a real function with `V₊ ∈ L^(3/2)(ℝ³)` and `V₋ ∈ L¹_loc(ℝ³)`. Then `N_A(V) ≤ ν · 429/(1600 π) · ∫ V₊^(3/2)`.
Nothing is assumed.
-/

@[expose] public section

namespace BeatLieb.Mag

open MeasureTheory Real
open scoped ENNReal
open BeatLieb.V2 (Gp Gp_eq LI trm pv gF gF_trm At Hj tW Crt)

namespace D3

theorem LIA : trm (LI Dat3.QA 0) = tA.getD 0 [] := by decide +kernel
theorem LIB : trm (LI Dat3.QB 0) = tB.getD 0 [] := by decide +kernel

noncomputable section

theorem GpA (x : ℝ) : Gp Dat3.QA x = gF 1000000 (tA.getD 0 []) x := by
  rw [Dat3.QA, Gp_eq, ← Dat3.QA, ← LIA, gF_trm]
theorem GpB (x : ℝ) : Gp Dat3.QB x = gF 10000 (tB.getD 0 []) x := by
  rw [Dat3.QB, Gp_eq, ← Dat3.QB, ← LIB, gF_trm]

/-- multipliers (divided by the scale of the polynomial) -/
def cK : Fin 5 → ℝ := ![13.28850 / 1000000, 0.01240262 / 10000, 0.0007019196 / 10000,
  0.00004421235 / 10000, 0.0000006638126 / 10000]
/-- couplings -/
def aK : Fin 5 → ℝ := ![1.327, 4.64, 21.2, 66, 169]
/-- polynomials -/
def PK : Fin 5 → List ℤ := ![Dat3.QA, Dat3.QB, Dat3.QB, Dat3.QB, Dat3.QB]

/-- the inequality of one variable in the form of the paper, with `μ = 1/κ` -/
theorem hD (μ : ℝ) (hμ : 0 < μ) :
    fs (3 / 2) μ ≤ 1.0725 / √289 * sm 289 μ - ∑ k, cK k * Gp (PK k) (aK k * μ) := by
  have h0 := one_ineq μ hμ
  rw [show ((3 / 2 : ℚ) : ℝ) = 3 / 2 by norm_num] at h0
  refine h0.trans (le_of_eq ?_)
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
    Fin.sum_univ_five, cK, aK, PK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  rw [hw]
  simp only [GpA, GpB]
  norm_num
  ring

/-- the bound for `V = v²`, `0 ≤ v ∈ C_c^∞(ℝ³)` -/
theorem bdM (ν : ℕ) : BdM 3 ν (ν * (1.0725 / (4 * π))) := by
  have hk : ∀ k, PK k = Dat3.QA ∨ PK k = Dat3.QB := by decide
  refine bdM3 (c := cK) (a := aK) (P := PK) ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) hD
  · intro k; fin_cases k <;> simp [cK] <;> norm_num
  · intro k; fin_cases k <;> simp [aK] <;> norm_num
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k; rcases hk k with h | h <;> rw [h] <;> decide
  · intro k
    exact if h : PK k = Dat3.QA then h ▸ Dat3.crtA else ((hk k).resolve_left h) ▸ Dat3.crtB

end

end D3

/-- **Theorem 1 of `proof5.tex`: the bound in three dimensions for every magnetic field.** -/
theorem theorem1_mag3 {ν : ℕ}
    (A : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin ν) (Fin ν) ℂ) (hA : IsPotential A)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (3 / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (NA A V : ℝ≥0∞)
      ≤ ENNReal.ofReal (ν * (429 / (1600 * π)) * ∫ x, max (V x) 0 ^ (3 / 2 : ℝ)) := by
  have h := NA_le_of_bdM (d := 3) le_rfl (by positivity) (D3.bdM ν) hA V hplus hminus
  have e : (1.0725 : ℝ) / (4 * π) = 429 / (1600 * π) := by
    have := pi_pos
    field_simp
    norm_num
  rw [e] at h
  exact_mod_cast h

end BeatLieb.Mag
