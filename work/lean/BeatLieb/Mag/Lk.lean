module

public import BeatLieb.Mag.Red
public import BeatLieb.Mag.Cut
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Tools for the link to the operators without a field

A Hilbert basis of `L²` is countable. The sum of `f_s(μ_i)` over all eigenvalues is the sum over the positive
ones. `count_div`: the comparison with a field in the form `n/ν ≤ ∑ f_s(μ_i)`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory
open scoped ContDiff InnerProduct ENNReal

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- a Hilbert basis of a separable space is countable -/
theorem countable_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {ι : Type*} (b : HilbertBasis ι ℂ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have h1 : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hij
  have h2 := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
  rw [h1, b.orthonormal.1 i, b.orthonormal.1 j, map_zero] at h2
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

/-- only the positive eigenvalues contribute -/
theorem fs_pos_part {ι : Type*} {μ : ι → ℝ} {s : ℝ} (h : Summable fun i => fs s (μ i)) :
    (Summable fun i : {i | 0 < μ i} => fs s (μ i)) ∧
      ∑' i : {i | 0 < μ i}, fs s (μ i) = ∑' i, fs s (μ i) := by
  have h1 : Function.support (fun i => fs s (μ i)) ⊆ {i | 0 < μ i} := fun i hi => by
    by_contra h2
    refine hi ?_
    change fs s (μ i) = 0
    exact ite_eq_right h2
  exact ⟨h.comp_injective Subtype.val_injective, tsum_subtype_eq_of_support_subset h1⟩

theorem summable_four {ι : Type*} {μ : ι → ℝ} (h : Summable fun i => μ i ^ 2) : Summable fun i => μ i ^ 4 := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (h.mul_left (∑' i, μ i ^ 2))
  have h1 := h.le_tsum i fun j _ => sq_nonneg (μ j)
  calc μ i ^ 4 = μ i ^ 2 * μ i ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

variable {d ν : ℕ}

/-- **the comparison with a field**, for all energies `E ≤ E₀` and for the positive eigenvalues -/
theorem count_div (hν : 0 < ν) {A : Fin d → Rd d → Cn ν →L[ℂ] Cn ν} (hA : Fl A) {v : Rd d → ℝ} (hv : Ts v)
    (hv0 : ∀ x, 0 ≤ v x) {n : ℕ} {u : (Fin n → ℂ) →ₗ[ℂ] Rd d → Cn ν} (hu : ∀ c, Ts (u c)) {E₀ : ℝ}
    (hlt : ∀ c, c ≠ 0 → En A (u c) + E₀ * ∫ x, ‖u c x‖ ^ 2 < ∫ x, v x ^ 2 * ‖u c x‖ ^ 2)
    {E : ℝ} (hE : 0 < E) (hE₀ : E ≤ E₀) {ι : Type*} (b : HilbertBasis ι ℂ (Ls d)) {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i)
    (hb : ∀ i, Sv v E (fun _ => 0) (Z0 d) (b i) = ((μ i : ℝ) : ℂ) • b i)
    (h4 : Summable fun i => μ i ^ 4) {s : ℝ} (hs : 0 < s) :
    (Summable fun i : {i | 0 < μ i} => fs s (μ i)) ∧ (n : ℝ) / ν ≤ ∑' i : {i | 0 < μ i}, fs s (μ i) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have := countable_basis b
  have hbc : Bc v := ⟨hv.cont, hv.cont.bounded_above_of_compact_support hv.cs⟩
  obtain ⟨h1, h2⟩ := count_fs hbc hv0 hE hA u hu (fun c hc => lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_right hE₀ (integral_nonneg fun x => sq_nonneg _)) _) (hlt c hc)) b hμ hb h4 hs
  obtain ⟨h3, h5⟩ := fs_pos_part h1
  refine ⟨h3, ?_⟩
  rw [h5, div_le_iff₀' (by exact_mod_cast hν)]
  rwa [finrank_euclideanSpace_fin] at h2

/-- the case `ν = 0` -/
theorem bdM_zero (d : ℕ) {C : ℝ} (hC : 0 ≤ C) : BdM d 0 C := by
  intro A _ v _ hv0 E _ n u _ hlt
  have h0 : n = 0 := by
    by_contra hn
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have h1 := hlt 1 one_ne_zero
    have h2 : ∀ x, u 1 x = 0 := fun x => Subsingleton.elim _ _
    have h3 := En_nonneg A (u 1)
    simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      integral_zero, add_zero] at h1
    linarith
  rw [h0, Nat.cast_zero]
  exact mul_nonneg hC (integral_nonneg fun x => pow_nonneg (hv0 x) _)

end

end BeatLieb.Mag
