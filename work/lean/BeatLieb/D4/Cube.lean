module

public import BeatLieb.D4.OpD
public import BeatLieb.Spectral

/-!
# Eigenvalues of an operator whose third power is Hilbert–Schmidt

* `G = ∑_c Z_c* Z_c` with six bounded operators.
* A self-adjoint operator `Q ≥ 0` has an orthonormal eigenbasis if `Q³` is a Hilbert–Schmidt operator.
* If `Q b_i = μ_i b_i`, then `φG(a)φ b_i = μ_i/(1+aμ_i) b_i`.
-/

@[expose] public section

namespace BeatLieb.D4

open scoped ComplexConjugate
open Filter Topology

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

omit [CompleteSpace H] in
theorem re_self (y : H) : (⟪y, y⟫).re = ‖y‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- a self-adjoint operator `Q ≥ 0` with `Q³` Hilbert–Schmidt has an orthonormal eigenbasis -/
theorem exists_eigenbasis3 {Q : H →L[ℂ] H} (hs : star Q = Q) (hp : ∀ x, 0 ≤ (⟪x, Q x⟫).re)
    (h3 : IsHS (Q * (Q * Q))) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧
      ∀ i, Q (b i) = (μ i : ℂ) • b i := by
  obtain ⟨ι, b, l, hb⟩ := exists_eigenbasis h3 (by simp only [star_mul, hs, mul_assoc])
  have hn : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
  have hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫ := fun x y => by rw [← inner_star_left, hs]
  have hb' : ∀ i, Q (Q (Q (b i))) = (l i : ℂ) • b i := hb
  have hl : ∀ i, 0 ≤ l i := fun i => by
    have h1 := hp (Q (b i))
    rw [hQ, hb', inner_smul_right, Complex.re_ofReal_mul, re_self, hn] at h1
    simpa using h1
  have key : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ Q (b i) = (c : ℂ) • b i := by
    intro i
    obtain ⟨c, hc, hc3⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ^ 3 = l i :=
      ⟨l i ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg (hl i) _, Real.rpow_inv_natCast_pow (hl i) (by norm_num)⟩
    refine ⟨c, hc, ?_⟩
    set x := b i
    set y := Q x - (c : ℂ) • x with hy
    have h1 : Q (Q y) + ((c : ℂ) • Q y + ((c ^ 2 : ℝ) : ℂ) • y) = 0 := by
      have h2 : Q (Q (Q x)) = ((c ^ 3 : ℝ) : ℂ) • x := by rw [hc3]; exact hb' i
      simp only [hy, map_sub, map_smul, h2]
      push_cast
      module
    have h2 : ‖Q y‖ ^ 2 + (c * (⟪y, Q y⟫).re + c ^ 2 * ‖y‖ ^ 2) = 0 := by
      have h4 := congrArg (fun z => (⟪y, z⟫).re) h1
      simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
        inner_zero_right, Complex.zero_re] at h4
      rw [← hQ, re_self, re_self] at h4
      exact h4
    have h4 := hp y
    have h5 : 0 ≤ c * (⟪y, Q y⟫).re := mul_nonneg hc h4
    have h6 : 0 ≤ c ^ 2 * ‖y‖ ^ 2 := by positivity
    have h7 : 0 ≤ ‖Q y‖ ^ 2 := by positivity
    have hy0 : y = 0 := by
      rcases hc.eq_or_lt with h0 | h0
      · have h8 : Q y = 0 := by
          have : ‖Q y‖ ^ 2 = 0 := by linarith
          exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
        have h9 : y = Q x := by rw [hy, ← h0]; simp
        have h10 : ‖y‖ ^ 2 = 0 := by
          rw [← re_self]
          nth_rewrite 1 [h9]
          rw [hQ, h8, inner_zero_right, Complex.zero_re]
        exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h10)
      · have h8 : c ^ 2 * ‖y‖ ^ 2 = 0 := by linarith
        have h9 : ‖y‖ ^ 2 = 0 := (mul_eq_zero.mp h8).resolve_left (by positivity)
        exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h9)
    exact sub_eq_zero.mp hy0
  choose μ h1 h2 using key
  exact ⟨ι, b, μ, h1, h2⟩

namespace OpD
variable (O : OpD H)

/-- six operators with `G = ∑ Z_c* Z_c` -/
def Zc (a E : ℝ) : Option (Option (Fin 4)) → H →L[ℂ] H
  | none => ((√a : ℝ) : ℂ) • (O.φ * O.G a E)
  | some none => ((√E : ℝ) : ℂ) • O.G a E
  | some (some j) => O.D0 j E * O.Gam a E

/-- `φ G φ` -/
def Ba (a E : ℝ) : H →L[ℂ] H := O.φ * O.G a E * O.φ

theorem star_Q {E : ℝ} (hE : 0 < E) : star (O.Q E) = O.Q E := by
  simp only [Q, star_mul, O.star_φ, O.star_G0 hE, mul_assoc]

theorem Ba_zero (E : ℝ) : O.Ba 0 E = O.Q E := by rw [Ba, G_zero, Q]

section
variable {a E : ℝ} (ha : 0 ≤ a) (hE : 0 < E)
include ha hE

theorem star_Ba : star (O.Ba a E) = O.Ba a E := by
  simp only [Ba, star_mul, O.star_φ, O.star_G ha hE, mul_assoc]

theorem sum_Zc : ∑ c, star (O.Zc a E c) * O.Zc a E c = O.G a E := by
  have hs : ∀ (x : ℝ) (A : H →L[ℂ] H), 0 ≤ x →
      star (((√x : ℝ) : ℂ) • A) * (((√x : ℝ) : ℂ) • A) = (x : ℂ) • (star A * A) := fun x A hx => by
    rw [star_smul, smul_mul_smul_comm]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  have h1 : O.G a E = star (O.Gam a E) * O.G0 E * O.Gam a E
      + (a : ℂ) • (star (O.φ * O.G a E) * (O.φ * O.G a E)) := by
    rw [O.star_Gam ha hE, mul_assoc, O.G0_Gam ha hE, star_mul, O.star_φ, O.star_G ha hE]
    simp only [Gam', V, sub_mul, one_mul, smul_mul_assoc, mul_assoc]
    abel
  have h2 : O.G0 E = (E : ℂ) • (star (O.G0 E) * O.G0 E) + ∑ j, star (O.D0 j E) * O.D0 j E := by
    have := O.sum_D0 hE
    simp only [O.star_G0 hE, O.star_D0 _ hE, neg_mul, Finset.sum_neg_distrib, this]
    abel
  have h3 : star (O.Gam a E) * O.G0 E * O.Gam a E = (E : ℂ) • (star (O.G a E) * O.G a E)
      + ∑ j, star (O.D0 j E * O.Gam a E) * (O.D0 j E * O.Gam a E) := by
    conv_lhs => rw [h2]
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, ← O.G0_Gam ha hE]
    simp only [star_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [Zc]
  rw [hs a _ ha, hs E _ hE.le]
  conv_rhs => rw [h1, h3]
  abel

theorem sum_norm_Zc (y : H) : ∑ c, ‖O.Zc a E c y‖ ^ 2 = (⟪y, O.G a E y⟫).re := by
  conv_rhs => rw [← O.sum_Zc ha hE]
  rw [sum_ap, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_ap, inner_star_right, re_self]

/-- the eigenvalues of `φGφ` -/
theorem Ba_eig {x : H} {μ : ℝ} (hμ : 0 ≤ μ) (hx : O.Q E x = (μ : ℂ) • x) :
    O.Ba a E x = ((μ / (1 + a * μ) : ℝ) : ℂ) • x := by
  have h1 : O.Ba a E + (a : ℂ) • (O.Ba a E * O.Q E) = O.Q E := by
    have h := O.G_eq' ha hE
    have h2 : O.Ba a E = O.Q E - (a : ℂ) • (O.Ba a E * O.Q E) := by
      conv_lhs => rw [Ba, h]
      simp only [Ba, Q, V, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    exact eq_sub_iff_add_eq.mp h2
  have hpos : 0 < 1 + a * μ := by have := mul_nonneg ha hμ; linarith
  have h4 := congrArg (fun B : H →L[ℂ] H => B x) h1
  simp only [add_ap, smul_ap, mul_ap, hx, map_smul] at h4
  have h5 : ((1 + a * μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h6 : ((1 + a * μ : ℝ) : ℂ) • O.Ba a E x = (μ : ℂ) • x := by
    rw [← h4]; push_cast; module
  have h7 : O.Ba a E x = ((1 + a * μ : ℝ) : ℂ)⁻¹ • ((μ : ℂ) • x) := by
    rw [← h6, inv_smul_smul₀ h5]
  rw [h7, smul_smul]; congr 1; push_cast; ring

/-- `∑_c ‖Z_c φ B x‖² = ν³` for a normalised eigenvector -/
theorem sum_norm_ZB {x : H} {ν : ℝ} (hn : ‖x‖ = 1) (hx : O.Ba a E x = (ν : ℂ) • x) :
    ∑ c, ‖(O.Zc a E c * (O.φ * O.Ba a E)) x‖ ^ 2 = ν ^ 3 := by
  simp only [mul_ap]
  rw [O.sum_norm_Zc ha hE, hx]
  have h1 : O.φ (O.G a E (O.φ ((ν : ℂ) • x))) = (ν : ℂ) • (ν : ℂ) • x := by
    have h2 : O.Ba a E ((ν : ℂ) • x) = (ν : ℂ) • (ν : ℂ) • x := by rw [map_smul, hx]
    exact h2
  rw [← inner_star_right, O.star_φ, h1, inner_smul_left, inner_smul_right, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    re_self, hn]
  ring

omit ha in
/-- `Q³ = ∑_c T_c* T_c` with `T_c = Z_c φ Q` -/
theorem Q_cube : O.Q E * (O.Q E * O.Q E)
    = ∑ c, star (O.Zc 0 E c * (O.φ * O.Ba 0 E)) * (O.Zc 0 E c * (O.φ * O.Ba 0 E)) := by
  have h1 : ∀ c, star (O.Zc 0 E c * (O.φ * O.Ba 0 E)) * (O.Zc 0 E c * (O.φ * O.Ba 0 E))
      = O.Q E * O.φ * (star (O.Zc 0 E c) * O.Zc 0 E c) * (O.φ * O.Q E) := fun c => by
    rw [Ba_zero]
    simp only [star_mul, O.star_φ, O.star_Q hE, mul_assoc]
  simp only [h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum, O.sum_Zc le_rfl hE, G_zero]
  simp only [Q, mul_assoc]

end

end OpD

end

end BeatLieb.D4
