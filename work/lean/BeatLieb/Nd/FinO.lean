module

public import BeatLieb.Nd.FinS
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# From matrix-valued to operator-valued potentials

`G` is a separable real Hilbert space with a Hilbert basis `b`. For a finite set `s` of basis vectors
the matrix `Vm b A s = (⟨bᵢ, A bⱼ⟩)` is the compression of the operator `A ≥ 0`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

/-! ### Matrices with nonnegative form -/

section mat
variable {N : ℕ} {A : Mt N}

theorem ev_nonneg_of_qf (hA : A.IsHermitian) (h : ∀ t, 0 ≤ qf A t t) (c : Fin N) : 0 ≤ ev A c := by
  have := h (vc A c)
  rwa [qf_ev hA, ite_eq_left rfl] at this

theorem rt_sq_of_qf (hA : A.IsHermitian) (h : ∀ t, 0 ≤ qf A t t) : rt A * rt A = A := by
  rw [rt, fc_mul]
  conv_rhs => rw [← fc_id hA]
  exact fc_congr fun c => mul_self_sqrt (ev_nonneg_of_qf hA h c)

theorem tp_rt_of_qf (hA : A.IsHermitian) (h : ∀ t, 0 ≤ qf A t t) (p : ℝ) :
    tp p (rt A) = tp (p / 2) A := by
  rw [tp_rt]
  refine Finset.sum_congr rfl fun c _ => ?_
  beta_reduce
  rw [max_eq_left (ev_nonneg_of_qf hA h c), abs_of_nonneg (ev_nonneg_of_qf hA h c)]

/-- `⟨t, A t⟩ ≤ (tr |A|^p)^(1/p) |t|²` -/
theorem qf_le_sn (hA : A.IsHermitian) {p : ℝ} (hp : 0 < p) (t : Fin N → ℝ) :
    qf A t t ≤ sn p A * ∑ a, t a ^ 2 := by
  have h1 : qf A t t = qf (dgm (ev A) (vc A)) t t := by rw [← spec hA]
  rw [h1, qf_dgm, ← (on_vc A).parseval t, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← sq]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_ev_le_sn A hp c)) (sq_nonneg _)

theorem sn_le_one_add (A : Mt N) {p : ℝ} (hp : 1 ≤ p) : sn p A ≤ 1 + tp p A := by
  rw [← sn_rpow (by linarith) A]
  rcases le_total (sn p A) 1 with h | h
  · linarith [rpow_nonneg (sn_nonneg p A) p]
  · have := rpow_le_rpow_of_exponent_le h hp
    rw [rpow_one] at this
    linarith

/-- `∑ₐ (S t)ₐ (S t')ₐ = ⟨t, S² t'⟩` -/
theorem qf_mul_self {M : Mt N} (hM : M.IsHermitian) (t t' : Fin N → ℝ) :
    ∑ a, (∑ b, M a b * t b) * (∑ b, M a b * t' b) = qf (M * M) t t' := by
  have hs : ∀ a b, M a b = M b a := fun a b => by
    have := hM.apply a b; rwa [star_trivial, eq_comm] at this
  simp only [qf, Matrix.mul_apply, Finset.sum_mul_sum]
  symm
  calc _ = ∑ a, ∑ b, ∑ e, t a * (M a e * M e b) * t' b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑ e, ∑ b, t a * (M a e * M e b) * t' b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, t a * (M a e * M e b) * t' b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by rw [hs a e]; ring

end mat

/-! ### Compressions -/

section comp
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- orthonormal vectors in a separable space form a countable family -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace G] {ι : Type*} {b : ι → G}
    (hb : Orthonormal ℝ b) : Countable ι := by
  have h1 : Pairwise fun i j => Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2)) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have h2 : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  exact Pairwise.countable_of_isOpen_disjoint h1 (fun i => Metric.isOpen_ball)
    fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩

variable {ι : Type*} (b : ι → G)

/-- the numbering of a finite set -/
def nu (s : Finset ι) (a : Fin s.card) : ι := (s.equivFin.symm a : s)

theorem sum_nu {M : Type*} [AddCommMonoid M] (s : Finset ι) (F : ι → M) :
    ∑ a, F (nu s a) = ∑ i ∈ s, F i := by
  rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp s.equivFin.symm]; rfl

theorem nu_inj (s : Finset ι) (a a' : Fin s.card) : nu s a = nu s a' ↔ a = a' := by
  rw [nu, nu, Subtype.coe_inj, s.equivFin.symm.apply_eq_iff_eq]

/-- the compression of an operator to finitely many vectors -/
def Vm (A : G →L[ℝ] G) (s : Finset ι) : Mt s.card :=
  Matrix.of fun a a' => ⟪b (nu s a), A (b (nu s a'))⟫_ℝ

/-- `∑ₐ tₐ bₐ` -/
def cb (s : Finset ι) (t : Fin s.card → ℝ) : G := ∑ a, t a • b (nu s a)

theorem qf_Vm (A : G →L[ℝ] G) (s : Finset ι) (t t' : Fin s.card → ℝ) :
    qf (Vm b A s) t t' = ⟪cb b s t, A (cb b s t')⟫_ℝ := by
  rw [cb, cb, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, Vm, Matrix.of_apply]
  ring

theorem inner_cb {b : ι → G} (hb : Orthonormal ℝ b) (s : Finset ι) (t t' : Fin s.card → ℝ) :
    ⟪cb b s t, cb b s t'⟫_ℝ = ∑ a, t a * t' a := by
  have h1 : Orthonormal ℝ fun a => b (nu s a) := hb.comp (nu s) fun a a' h => (nu_inj s a a').mp h
  have h2 := h1.inner_sum t t' Finset.univ
  simp only [conj_trivial] at h2
  exact h2

variable {A : G →L[ℝ] G} (hA : A.IsPositive)
include hA

theorem Vm_herm (s : Finset ι) : (Vm b A s).IsHermitian := by
  ext a a'
  rw [Matrix.conjTranspose_apply, star_trivial, Vm, Matrix.of_apply, Matrix.of_apply,
    ← hA.inner_left_eq_inner_right, real_inner_comm]

theorem Vm_nonneg (s : Finset ι) (t : Fin s.card → ℝ) : 0 ≤ qf (Vm b A s) t t := by
  rw [qf_Vm]; exact hA.inner_nonneg_right _

/-- the eigenvectors of a compression are a test family in the definition of the trace -/
theorem tp_Vm_le (hb : Orthonormal ℝ b) (s : Finset ι) (p : ℝ) :
    ENNReal.ofReal (tp p (Vm b A s)) ≤ trp p A := by
  let v := vc (Vm b A s)
  have hv := on_vc (Vm b A s)
  let e : Fin s.card → G := fun c => cb b s (v c)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro c c'
    simp only [e, inner_cb hb]
    exact hv.row c c'
  have h1 : ENNReal.ofReal (tp p (Vm b A s)) = ∑ c, ENNReal.ofReal (⟪e c, A (e c)⟫_ℝ ^ p) := by
    rw [tp_eq, ENNReal.ofReal_sum_of_nonneg fun c _ => rpow_nonneg (abs_nonneg _) _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← qf_Vm, qf_ev (Vm_herm b hA s), ite_eq_left rfl,
      abs_of_nonneg (ev_nonneg_of_qf (Vm_herm b hA s) (Vm_nonneg b hA s) c)]
  rw [h1, trp]
  exact le_iSup₂_of_le s.card e (le_iSup_of_le he le_rfl)

/-- the Cauchy–Schwarz inequality for the form of `A ≥ 0` -/
theorem abs_form_le (f g : G) : |⟪f, A g⟫_ℝ| ≤ (⟪f, A f⟫_ℝ + ⟪g, A g⟫_ℝ) / 2 := by
  have h1 := hA.inner_nonneg_right (f + g)
  have h2 := hA.inner_nonneg_right (f - g)
  have h3 : ⟪g, A f⟫_ℝ = ⟪f, A g⟫_ℝ := by rw [← hA.inner_left_eq_inner_right, real_inner_comm]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    h3] at h1 h2
  rw [abs_le]
  constructor <;> linarith

end comp

end

end BeatLieb.V2.Nd
