module

public import BeatLieb.Nd.Spec
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Schatten norms of real symmetric matrices

`tp p A = tr |A|^p` and `sn p A = (tr |A|^p)^(1/p)`. The triangle inequality follows from
`∑ᵢ |⟨eᵢ, A eᵢ⟩|^p ≤ tr |A|^p` for every orthonormal basis `e` (Jensen).
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology

noncomputable section

variable {ν : ℕ}

/-- `tr |A|^p` -/
def tp (p : ℝ) (A : Mt ν) : ℝ := trF (fun t => |t| ^ p) A

/-- the Schatten norm `(tr |A|^p)^(1/p)` -/
def sn (p : ℝ) (A : Mt ν) : ℝ := tp p A ^ (1 / p)

theorem tp_eq (p : ℝ) (A : Mt ν) : tp p A = ∑ c, |ev A c| ^ p := rfl

theorem tp_nonneg (p : ℝ) (A : Mt ν) : 0 ≤ tp p A := by
  rw [tp_eq]; exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem sn_nonneg (p : ℝ) (A : Mt ν) : 0 ≤ sn p A := Real.rpow_nonneg (tp_nonneg p A) _

theorem sn_rpow {p : ℝ} (hp : 0 < p) (A : Mt ν) : sn p A ^ p = tp p A := by
  rw [sn, ← Real.rpow_mul (tp_nonneg p A), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- the bilinear form of a matrix -/
def qf (A : Mt ν) (x y : Fin ν → ℝ) : ℝ := ∑ a, ∑ b, x a * A a b * y b

theorem qf_add (A B : Mt ν) (x y : Fin ν → ℝ) : qf (A + B) x y = qf A x y + qf B x y := by
  simp only [qf, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem qf_dgm (μ : Fin ν → ℝ) (v : Fin ν → Fin ν → ℝ) (x y : Fin ν → ℝ) :
    qf (dgm μ v) x y = ∑ c, μ c * ((∑ a, v c a * x a) * ∑ b, v c b * y b) := by
  simp only [qf, dgm_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem qf_ev {A : Mt ν} (h : A.IsHermitian) (c d : Fin ν) :
    qf A (vc A c) (vc A d) = if c = d then ev A c else 0 := by
  have hv := on_vc A
  have h0 : qf A (vc A c) (vc A d) = qf (dgm (ev A) (vc A)) (vc A c) (vc A d) := by rw [← spec h]
  rw [h0, qf_dgm]
  simp only [hv.row]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; rw [ite_eq_right hb]; simp
  · intro h; exact absurd (Finset.mem_univ c) h

theorem ON.parseval {v : Fin ν → Fin ν → ℝ} (hv : ON v) (x : Fin ν → ℝ) :
    ∑ c, (∑ a, v c a * x a) ^ 2 = ∑ a, x a ^ 2 := by
  have h1 : ∀ c, (∑ a, v c a * x a) ^ 2 = ∑ a, ∑ b, (v c a * v c b) * (x a * x b) := fun c => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hv.col]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]; ring
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem ON.symm {v : Fin ν → Fin ν → ℝ} (hv : ON v) : ON fun a c => v c a := ⟨hv.row, hv.col⟩

/-- Jensen: the diagonal entries in any orthonormal basis -/
theorem jensen {A : Mt ν} (h : A.IsHermitian) {e : Fin ν → Fin ν → ℝ} (he : ON e) {p : ℝ}
    (hp : 1 ≤ p) : ∑ i, |qf A (e i) (e i)| ^ p ≤ tp p A := by
  have hv := on_vc A
  have h1 : ∀ i, |qf A (e i) (e i)| ^ p ≤ ∑ c, (∑ a, vc A c a * e i a) ^ 2 * |ev A c| ^ p := by
    intro i
    have h2 : |qf A (e i) (e i)| ≤ ∑ c, (∑ a, vc A c a * e i a) ^ 2 * |ev A c| := by
      have h0 : qf A (e i) (e i) = qf (dgm (ev A) (vc A)) (e i) (e i) := by rw [← spec h]
      rw [h0, qf_dgm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
      rw [← sq, abs_mul, abs_of_nonneg (sq_nonneg (∑ a, vc A c a * e i a)), mul_comm]
    refine (Real.rpow_le_rpow (abs_nonneg _) h2 (by linarith)).trans ?_
    refine Real.rpow_arith_mean_le_arith_mean_rpow _ _ _ (fun c _ => sq_nonneg _) ?_
      (fun c _ => abs_nonneg _) hp
    rw [hv.parseval]
    have := he.row i i
    rw [ite_eq_left rfl] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => sq _
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul]
  have h3 : ∑ i, (∑ a, vc A c a * e i a) ^ 2 = 1 := by
    have h4 := he.parseval (vc A c)
    have h5 := hv.row c c
    rw [ite_eq_left rfl] at h5
    rw [← h5]
    refine Eq.trans ?_ (h4.trans (Finset.sum_congr rfl fun a _ => sq _))
    exact Finset.sum_congr rfl fun i _ => by
      congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h3, one_mul]

/-- the triangle inequality -/
theorem sn_add_le {A B : Mt ν} (hA : A.IsHermitian) (hB : B.IsHermitian) {p : ℝ} (hp : 1 ≤ p) :
    sn p (A + B) ≤ sn p A + sn p B := by
  have he := on_vc (A + B)
  have h1 : tp p (A + B) = ∑ c, |qf A (vc (A + B) c) (vc (A + B) c)
      + qf B (vc (A + B) c) (vc (A + B) c)| ^ p := by
    rw [tp_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← qf_add, qf_ev (hA.add hB), ite_eq_left rfl]
  rw [sn, h1]
  refine (Real.Lp_add_le _ _ _ hp).trans (add_le_add ?_ ?_)
  · exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (jensen hA he hp) (by positivity)
  · exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (jensen hB he hp) (by positivity)

/-- the sum of the absolute values of the entries -/
def l1 (A : Mt ν) : ℝ := ∑ a, ∑ b, |A a b|

theorem l1_nonneg (A : Mt ν) : 0 ≤ l1 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sn_le {A : Mt ν} (hA : A.IsHermitian) {p : ℝ} (hp : 0 < p) :
    sn p A ≤ (ν : ℝ) ^ (1 / p) * l1 A := by
  have h1 : tp p A ≤ ν * l1 A ^ p := by
    rw [tp_eq]
    refine (Finset.sum_le_sum fun c _ => Real.rpow_le_rpow (abs_nonneg _) (abs_ev_le hA c)
      hp.le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  refine (Real.rpow_le_rpow (tp_nonneg p A) h1 (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (l1_nonneg A) _),
    ← Real.rpow_mul (l1_nonneg A), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem abs_ev_le_sn (A : Mt ν) {p : ℝ} (hp : 0 < p) (c : Fin ν) : |ev A c| ≤ sn p A := by
  have h1 : |ev A c| ^ p ≤ tp p A :=
    Finset.single_le_sum (f := fun c => |ev A c| ^ p)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ c)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at h2

theorem abs_co_le_sn {A : Mt ν} (hA : A.IsHermitian) {p : ℝ} (hp : 0 < p) (a b : Fin ν) :
    |A a b| ≤ sn p A := by
  have hv := on_vc A
  conv_lhs => rw [spec hA, dgm_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ c, |ev A c * (vc A c a * vc A c b)|
      ≤ sn p A * ((vc A c a * vc A c a + vc A c b * vc A c b) / 2) := fun c => by
    rw [abs_mul]
    refine mul_le_mul (abs_ev_le_sn A hp c) ?_ (abs_nonneg _) (sn_nonneg _ _)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (vc A c a + vc A c b), sq_nonneg (vc A c a - vc A c b)]
  refine (Finset.sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hv.col, hv.col, ite_eq_left rfl,
    ite_eq_left rfl]
  norm_num

/-! ### Square roots -/

/-- `√V` for a matrix `V`, the negative part of `V` counts as zero -/
def rt (V : Mt ν) : Mt ν := fc Real.sqrt V

theorem rt_herm (V : Mt ν) : (rt V).IsHermitian := fc_herm _ _

/-- all eigenvalues are nonnegative -/
theorem ev_nonneg {V : Mt ν} (hV : V.PosSemidef) (c : Fin ν) : 0 ≤ ev V c := by
  rw [ev, dite_eq_left hV.isHermitian]; exact Matrix.PosSemidef.eigenvalues_nonneg hV c

theorem rt_sq {V : Mt ν} (hV : V.PosSemidef) : rt V * rt V = V := by
  rw [rt, fc_mul]
  conv_rhs => rw [← fc_id hV.1]
  exact fc_congr fun c => Real.mul_self_sqrt (ev_nonneg hV c)

/-- `tr |√V|^p = tr V₊^(p/2)` -/
theorem tp_rt (V : Mt ν) (p : ℝ) :
    tp p (rt V) = trF (fun t => max t 0 ^ (p / 2)) V := by
  rw [tp, rt, trF_fc]
  refine Finset.sum_congr rfl fun c _ => ?_
  beta_reduce
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases le_total (ev V c) 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]
    by_cases hp : p = 0
    · simp [hp]
    · rw [Real.zero_rpow hp, Real.zero_rpow (by simpa using hp)]
  · rw [max_eq_left h, Real.sqrt_eq_rpow, ← Real.rpow_mul h]
    congr 1; ring

theorem continuous_abs_rpow {p : ℝ} (hp : 0 ≤ p) : Continuous fun t : ℝ => |t| ^ p :=
  continuous_abs.rpow_const fun _ => Or.inr hp

end

end BeatLieb.V2.Nd
