module

public import BeatLieb.Mag.Lk
public import BeatLieb.Mag.Sum3

/-!
# The link to the operators of round 2 (d = 3)

Without a field `Rm E` is `G0op E = (-Δ+E)⁻¹`, and `Sv v E` is the Birman–Schwinger operator `h.op.Q E`.
`bdM3`: the bound for all magnetic fields from an inequality of one variable with target `f_{3/2}`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory SchwartzMap Set
open scoped ContDiff InnerProduct ENNReal LineDeriv
open BeatLieb.V2 (Ev Gp Crt)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem inner_G0 {E : ℝ} (hE : 0 < E) (k f : L2) : ⟪G0op E k, G0op E f⟫ = ⟪k, G0op E (G0op E f)⟫ := by
  have h1 := inner_star_left (G0op E) k (G0op E f)
  rwa [star_G0op hE] at h1

theorem inner_D0 {E : ℝ} (hE : 0 < E) (j : Fin 3) (k f : L2) :
    ⟪D0op j E k, D0op j E f⟫ = -⟪k, D0op j E (D0op j E f)⟫ := by
  have h1 := inner_star_left (D0op j E) k (D0op j E f)
  rw [star_D0op hE j] at h1
  rw [← h1, _root_.neg_apply, inner_neg_left, neg_neg]

/-- without a field the resolvent is `(-Δ+E)⁻¹` -/
theorem Rm_G0 {E : ℝ} (hE : 0 < E) : Rm E (fun _ => 0) (Z0 3) = G0op E := by
  refine Rm_eq hE fun f => ⟨Gsch E f, G0op_em hE f, fun θ => ?_⟩
  obtain ⟨k, hk⟩ := exists_pre hE θ
  have h1 : es θ = G0op E (em k) := by rw [G0op_em hE, hk]; rfl
  have h2 : es (Gsch E f) = G0op E (em f) := (G0op_em hE f).symm
  have h3 : ∀ j : Fin 3, es (∂_{eu j} θ) = D0op j E (em k) := fun j => by rw [D0op_em' hE, hk]; rfl
  have h4 : ∀ j : Fin 3, es (∂_{eu j} (Gsch E f)) = D0op j E (em f) := fun j => (D0op_em' hE j f).symm
  have h5 : es f = em f := rfl
  simp_rw [h3, h4, inner_D0 hE]
  rw [h1, h2, h5, inner_G0 hE, Finset.sum_neg_distrib, ← inner_sum]
  have h6 : ∑ j, D0op j E (D0op j E (em f)) = (E : ℂ) • G0op E (G0op E (em f)) - G0op E (em f) := by
    have h7 := congrArg (fun T : L2 →L[ℂ] L2 => T (em f)) (sum_D0op hE)
    simp only [_root_.sum_apply, _root_.sub_apply, _root_.smul_apply] at h7
    exact h7
  have h8 := inner_star_left (G0op E) (em k) (em f)
  rw [star_G0op hE] at h8
  rw [h6, inner_sub_right, inner_smul_right, h8]
  ring

variable {v : Rd 3 → ℝ}

theorem rt_of (hv : Ts v) : RT fun x => ((v x : ℝ) : ℂ) :=
  ⟨⟨Complex.ofRealCLM.contDiff.comp hv.sm, hv.cs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)⟩,
    fun _ => Complex.conj_ofReal _⟩

theorem mv_mulOp (hv : Ts v) : mv (F := ℂ) v = mulOp fun x => ((v x : ℝ) : ℂ) := by
  have hbc : Bc v := ⟨hv.cont, hv.cont.bounded_above_of_compact_support hv.cs⟩
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mv_ae hbc f, coeFn_mulOp (rt_of hv).sc.bc f] with x h1 h2
  rw [h1, h2, smul_eq_mul]

/-- `v Rm v` is the Birman–Schwinger operator -/
theorem Sv_Q (hv : Ts v) {E : ℝ} (hE : 0 < E) : Sv v E (fun _ => 0) (Z0 3) = (rt_of hv).op.Q E := by
  rw [Sv, Rm_G0 hE, mv_mulOp hv]
  exact (mul_assoc _ _ _).symm

/-- the positive eigenvalues -/
theorem ev_of {S : ℝ → ℝ} {ι : Type} [Countable ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (h2 : Summable fun i => μ i ^ 2) (hS : ∀ α, 0 ≤ α → HasSum (fun i => sm α (μ i)) (S α)) :
    Ev S fun i : {i | 0 < μ i} => μ i := by
  refine ⟨inferInstance, fun i => i.2, h2.comp_injective Subtype.val_injective, fun α hα => ?_⟩
  refine (hasSum_subtype_iff_of_support_subset (f := fun i => sm α (μ i)) fun i hi => ?_).mpr (hS α hα)
  by_contra h5
  exact hi (by simp [sm, le_antisymm (not_lt.1 h5) (hμ i)])

variable {ν : ℕ}

/-- **the bound for all magnetic fields** from an inequality of one variable -/
theorem bdM3 {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (C : ∀ k, Crt (P k)) {A₀ M : ℝ} (hA₀ : 0 ≤ A₀) (hM : 0 < M)
    (hD : ∀ μ : ℝ, 0 < μ → fs (3 / 2) μ ≤ A₀ / √M * sm M μ - ∑ k, c k * Gp (P k) (a k * μ)) :
    BdM 3 ν (ν * (A₀ / (4 * π))) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · exact bdM_zero 3 (by simp)
  intro A hA v hv hv0 E₀ hE₀ n u hu hlt
  have h := rt_of hv
  have key : (n : ℝ) / ν ≤ A₀ / (4 * π) * intV32 fun x => ((v x : ℝ) : ℂ) := by
    refine sum_le3 h hc ha hP hP0 C hA₀ hM hD hE₀ fun E hE hEE => ?_
    obtain ⟨ι, b, μ, hμ, hb, h2, hS⟩ := h.op.exists_eigen hE
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    have := countable_basis b
    obtain ⟨h3, h4⟩ := count_div hν hA hv hv0 hu hlt hE hEE b hμ (fun i => by rw [Sv_Q hv hE]; exact hb i)
      (summable_four h2.summable) (s := 3 / 2) (by norm_num)
    exact ⟨_, _, ev_of hμ h2.summable hS, h3, h4⟩
  have h5 : intV32 (fun x => ((v x : ℝ) : ℂ)) = ∫ x, v x ^ 3 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv0 x)]
  rw [h5, div_le_iff₀' (by exact_mod_cast hν)] at key
  linarith

end

end BeatLieb.Mag
