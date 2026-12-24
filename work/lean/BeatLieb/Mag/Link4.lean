module

public import BeatLieb.Mag.Lk
public import BeatLieb.D4.Nd.CntR
public import BeatLieb.D4.Birm

/-!
# The link to the operators in four dimensions

Without a field `Rm E` is `G0op E = (-Δ+E)⁻¹` on `L²(ℝ⁴)`. The eigenbasis of `φ(-Δ+E)⁻¹φ` in `D4/Nd/Eig` for
`1 × 1` matrices is an eigenbasis of `Sv v E`. `bdM4`: the bound for all magnetic fields from an inequality of
one variable with target `f_2`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory SchwartzMap Set
open scoped ContDiff InnerProduct ENNReal LineDeriv
open BeatLieb.V2.Nd (HK hv hk_ext norm_sq_co dia_apply mat_apply)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem inner_G04 {E : ℝ} (hE : 0 < E) (k f : Ls 4) :
    ⟪D4.G0op E k, D4.G0op E f⟫ = ⟪k, D4.G0op E (D4.G0op E f)⟫ := by
  have h1 := inner_star_left (D4.G0op E) k (D4.G0op E f)
  rwa [D4.star_G0op hE] at h1

theorem inner_D04 {E : ℝ} (hE : 0 < E) (j : Fin 4) (k f : Ls 4) :
    ⟪D4.D0op j E k, D4.D0op j E f⟫ = -⟪k, D4.D0op j E (D4.D0op j E f)⟫ := by
  have h1 := inner_star_left (D4.D0op j E) k (D4.D0op j E f)
  rw [D4.star_D0op hE j] at h1
  rw [← h1, _root_.neg_apply, inner_neg_left, neg_neg]

/-- without a field the resolvent is `(-Δ+E)⁻¹` -/
theorem Rm_G04 {E : ℝ} (hE : 0 < E) : Rm E (fun _ => 0) (Z0 4) = D4.G0op E := by
  refine Rm_eq hE fun f => ⟨D4.Gsch E f, D4.G0op_em hE f, fun θ => ?_⟩
  obtain ⟨k, hk⟩ := D4.exists_pre hE θ
  have h1 : es θ = D4.G0op E (D4.em k) := by rw [D4.G0op_em hE, hk]; rfl
  have h2 : es (D4.Gsch E f) = D4.G0op E (D4.em f) := (D4.G0op_em hE f).symm
  have h3 : ∀ j : Fin 4, es (∂_{eu j} θ) = D4.D0op j E (D4.em k) := fun j => by rw [D4.D0op_em' hE, hk]; rfl
  have h4 : ∀ j : Fin 4, es (∂_{eu j} (D4.Gsch E f)) = D4.D0op j E (D4.em f) := fun j => (D4.D0op_em' hE j f).symm
  have h5 : es f = D4.em f := rfl
  simp_rw [h3, h4, inner_D04 hE]
  rw [h1, h2, h5, inner_G04 hE, Finset.sum_neg_distrib, ← inner_sum]
  have h6 : ∑ j, D4.D0op j E (D4.D0op j E (D4.em f)) = (E : ℂ) • D4.G0op E (D4.G0op E (D4.em f)) - D4.G0op E (D4.em f) := by
    have h7 := congrArg (fun T : Ls 4 →L[ℂ] Ls 4 => T (D4.em f)) (D4.sum_D0op hE)
    simp only [_root_.sum_apply, _root_.sub_apply, _root_.smul_apply] at h7
    exact h7
  have h8 := inner_star_left (D4.G0op E) (D4.em k) (D4.em f)
  rw [D4.star_G0op hE] at h8
  rw [h6, inner_sub_right, inner_smul_right, h8]
  ring

variable {v : Rd 4 → ℝ}

/-- `v` as a `1 × 1` matrix -/
abbrev ph (v : Rd 4 → ℝ) : Fin 1 → Fin 1 → Rd 4 → ℂ := fun _ _ x => ((v x : ℝ) : ℂ)

theorem rt_of4 (hv : Ts v) : D4.RT fun x => ((v x : ℝ) : ℂ) :=
  ⟨⟨Complex.ofRealCLM.contDiff.comp hv.sm, hv.cs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)⟩,
    fun _ => Complex.conj_ofReal _⟩

theorem rt_ph (hv : Ts v) : D4.Nd.RT (ph v) := ⟨fun _ _ => rt_of4 hv, fun _ _ => rfl⟩

theorem mv_mulOp4 (hv : Ts v) : mv (F := ℂ) v = D4.mulOp fun x => ((v x : ℝ) : ℂ) := by
  have hbc : Bc v := ⟨hv.cont, hv.cont.bounded_above_of_compact_support hv.cs⟩
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mv_ae hbc f, D4.coeFn_mulOp (rt_of4 hv).sc.bc f] with x h1 h2
  rw [h1, h2, smul_eq_mul]

/-- the only component of a vector in `L²(ℝ⁴; ℂ¹)` -/
def J1 : D4.Nd.H 1 ≃ₗᵢ[ℂ] Ls 4 where
  toFun u := u 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := hv fun _ => f
  left_inv u := hk_ext fun a => by rw [Subsingleton.elim a 0]; rfl
  right_inv f := rfl
  norm_map' u := by
    have h1 := norm_sq_co u
    rw [Fin.sum_univ_one] at h1
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1).symm

theorem J1_apply (u : D4.Nd.H 1) : J1 u = u 0 := rfl

/-- `v Rm v` is the Birman–Schwinger operator -/
theorem J1_Q (hv : Ts v) {E : ℝ} (hE : 0 < E) (u : D4.Nd.H 1) :
    J1 ((rt_ph hv).op.Q E u) = Sv v E (fun _ => 0) (Z0 4) (J1 u) := by
  have h1 : ∀ w : D4.Nd.H 1, D4.Nd.mF (ph v) w 0 = D4.mulOp (fun x => ((v x : ℝ) : ℂ)) (w 0) := fun w => by
    rw [D4.Nd.mF, mat_apply, Fin.sum_univ_one]
  have h2 : (rt_ph hv).op.Q E u
      = D4.Nd.mF (ph v) (V2.Nd.dia (D4.G0op E) (D4.Nd.mF (ph v) u)) := rfl
  rw [J1_apply, h2, h1, dia_apply, h1, Sv_apply, Rm_G04 hE, mv_mulOp4 hv]
  rfl

theorem exists_basis (hv : Ts v) {E : ℝ} (hE : 0 < E) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Ls 4)) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧
      (∀ i, Sv v E (fun _ => 0) (Z0 4) (b i) = ((μ i : ℝ) : ℂ) • b i) ∧
      ∀ a, 0 ≤ a → HasSum (fun i => (μ i / (1 + a * μ i)) ^ 3) (D4.Nd.tW (rt_ph hv) a E) := by
  obtain ⟨ι, b, μ, hμ, hb, hS⟩ := D4.Nd.exists_eig (rt_ph hv) hE
  classical
  have h1 : ∀ i, (HilbertBasis.ofRepr (J1.symm.trans b.repr) : HilbertBasis ι ℂ (Ls 4)) i = J1 (b i) := by
    intro i
    rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single]
    rfl
  refine ⟨ι, .ofRepr (J1.symm.trans b.repr), μ, hμ, fun i => ?_, hS⟩
  rw [h1, ← J1_Q hv hE, hb i, map_smul]

/-- the positive eigenvalues -/
theorem ev_of4 {φ : Fin 1 → Fin 1 → Rd 4 → ℂ} (h : D4.Nd.RT φ) {E : ℝ} {ι : Type} [Countable ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hS : ∀ a, 0 ≤ a → HasSum (fun i => (μ i / (1 + a * μ i)) ^ 3) (D4.Nd.tW h a E)) :
    D4.Nd.Ev h E fun i : {i | 0 < μ i} => μ i := by
  have h2 : Summable fun i => μ i ^ 3 := by simpa using (hS 0 le_rfl).summable
  refine ⟨inferInstance, fun i => i.2, h2.comp_injective Subtype.val_injective, fun a ha => ?_⟩
  refine (hasSum_subtype_iff_of_support_subset (f := fun i => (μ i / (1 + a * μ i)) ^ 3)
    fun i hi => ?_).mpr (hS a ha)
  by_contra h5
  exact hi (by simp [le_antisymm (not_lt.1 h5) (hμ i)])

theorem summable_four' {ι : Type*} {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (h : Summable fun i => μ i ^ 3) :
    Summable fun i => μ i ^ 4 := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (h.mul_left (1 + ∑' i, μ i ^ 3))
  have h1 := h.le_tsum i fun j _ => pow_nonneg (hμ j) 3
  have h0 := hμ i
  have h2 : μ i ≤ 1 + μ i ^ 3 := by nlinarith [mul_nonneg h0 (sq_nonneg (μ i - 1)), sq_nonneg (μ i - 1)]
  calc μ i ^ 4 = μ i * μ i ^ 3 := by ring
    _ ≤ (1 + ∑' i, μ i ^ 3) * μ i ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

variable {ν : ℕ}

/-- **the bound for all magnetic fields** from an inequality of one variable -/
theorem bdM4 {K : Type} [Fintype K] {c a : K → ℝ} {P : K → List ℤ} (hc : ∀ k, 0 ≤ c k)
    (ha : ∀ k, 0 < a k) (hP : ∀ k, (P k).length ≤ 7) (hP0 : ∀ k, 0 < (P k).length)
    (h2 : ∀ k, 0 ≤ D4.P2 (P k)) (C : ∀ k, D4.Crt (P k))
    (hD : ∀ μ : ℝ, 0 < μ → fs 2 μ ≤ D4.Nd.Phi c a P μ) :
    BdM 4 ν (ν * ((∑ k, c k * (a k ^ 2 * D4.P2 (P k))) * (1 / (32 * π ^ 2)))) := by
  have hB : 0 ≤ ∑ k, c k * (a k ^ 2 * D4.P2 (P k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (mul_nonneg (by positivity) (h2 k))
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · exact bdM_zero 4 (by simp)
  intro A hA v hv hv0 E₀ hE₀ n u hu hlt
  have h := rt_ph hv
  have key : (n : ℝ) / ν ≤ (∑ k, c k * (a k ^ 2 * D4.P2 (P k))) * (1 / (32 * π ^ 2) * D4.Nd.nV (ph v)) := by
    refine D4.Nd.sum_le h hc ha hP hP0 h2 C hE₀ fun E hE hEE => ?_
    obtain ⟨ι, b, μ, hμ, hb, hS⟩ := exists_basis hv hE
    have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    have := countable_basis b
    obtain ⟨h3, h4⟩ := count_div hν hA hv hv0 hu hlt hE hEE b hμ hb
      (summable_four' hμ (by simpa using (hS 0 le_rfl).summable)) (s := 2) (by norm_num)
    exact ⟨_, _, ev_of4 h hμ hS, fun S hS' => h4.trans (hasSum_le (fun i => hD _ i.2) h3.hasSum hS')⟩
  have h5 : D4.Nd.nV (ph v) = ∫ x, v x ^ 4 := by
    rw [D4.Nd.nV, Fin.sum_univ_one, Fin.sum_univ_one]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [D4.Nd.VV, Fin.sum_univ_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hv0 x)]
    ring
  rw [h5, div_le_iff₀' (by exact_mod_cast hν)] at key
  linarith

end

end BeatLieb.Mag
