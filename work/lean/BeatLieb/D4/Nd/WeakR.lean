module

public import BeatLieb.D4.Nd.Weak

/-!
# The weak form of `p(θ) R ≥ 0`, proof
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology Set intervalIntegral
open BeatLieb.V2 (chP chi_zero chi_deriv chi_cont chi_edge parts psi psi_cont int_sum parts_sum Hf
  swap_c cont_int chi_nonneg trunc_lim trunc_le box)

noncomputable section

variable {ν : ℕ}

section
variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- half of `∑ⱼ ‖[∂ⱼ, G]‖₂²` for `G = (-Δ + aV + E)⁻¹`, as a combination of words -/
def Fh (a E : ℝ) : ℝ := sA [(0, 1)] (La h a E 2) - sA [(0, 0)] (La h a E 2)

/-- `r` is a combination of words -/
theorem Fh_ev {a E : ℝ} (E' : ℝ) (hE' : 0 < E') :
    D4.ev (Tw h a E' E) [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])] = E' * Fh h a E := by
  simp only [D4.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tw, Fh,
    List.length_cons, List.length_nil]
  have h1 : E' ^ 2 * E'⁻¹ = E' := by field_simp
  push_cast
  linear_combination (sA [(0, 1)] (La h a E 2) - sA [(0, 0)] (La h a E 2)) * h1

/-- `F ≥ 0`: it is a square -/
theorem Fh_nn {a E : ℝ} (ha : 0 ≤ a) (hE : 0 < E) : 0 ≤ Fh h a E := by
  have T := Tw_TF h ha hE E hE le_rfl
  have h1 := T.sq .k1 (.u 0 0) rfl [(1, ⟨1, [0], []⟩), (-1, ⟨1, [1], []⟩)] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      exact ⟨rfl, by simp, by simp, by simp [Kd.n, Fm.s]⟩) (Or.inr fun θ => by simp)
  have h2 := T.rot 2 [(0, 0)] ⟨by simp, by simp⟩ 1
  have h3 := T.swap 2 0 1 []
  simp only [gr, Kd.n, Fm.mid, Kd.ker, Fm.l, gwp, lpP, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ] at h1 h2 h3
  norm_num at h1 h2 h3
  have h4 := Fh_ev h (a := a) (E := E) E hE
  simp only [D4.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h4
  push_cast at h4
  have h5 : 0 ≤ E * Fh h a E := by rw [← h4]; linarith
  exact nonneg_of_mul_nonneg_right h5 hE

/-- `R(a) = ½ ∫₀^∞ ∑ⱼ ‖[∂ⱼ, G]‖₂² dE` -/
def Rf (a : ℝ) : ℝ := ∫ E in Ioi 0, Fh h a E

/-- the word combination `r` -/
theorem ev_r {δ : ℝ} (s σ : ℝ) : D4.ev (TT h δ s σ) [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])]
    = Fh h (exp s) (exp s * (exp σ + δ)) * (exp s * exp σ) := by
  refine (Fh_ev h (exp (s + σ)) (exp_pos _)).trans ?_
  rw [exp_add]; ring

/-- the integral over `σ` is a truncated integral of `f` -/
theorem int_r {δ : ℝ} (s M : ℝ) :
    ∫ σ in (-M)..M, D4.ev (TT h δ s σ) [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])]
      = ∫ x in (exp s * (exp (-M) + δ))..(exp s * (exp M + δ)), Fh h (exp s) x := by
  simp only [ev_r h]
  have h1 : ∀ σ, HasDerivAt (fun σ => exp s * (exp σ + δ)) (exp s * exp σ) σ := fun σ =>
    ((Real.hasDerivAt_exp σ).add_const δ).const_mul _
  exact integral_comp_mul_deriv_of_deriv_nonneg (f := fun σ => exp s * (exp σ + δ))
    (f' := fun σ => exp s * exp σ) (g := Fh h (exp s))
    (fun σ _ => (h1 σ).continuousAt.continuousWithinAt) (fun σ _ => h1 σ) fun σ _ => by positivity

variable {P : List ℤ} (C : Crt P)

omit h in
theorem _root_.BeatLieb.D4.Crt.main' {T : ℕ → List (ℕ × ℕ) → ℝ} (hT : TF T) : Hf (omT T) C.hc
    ≤ ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * D4.ev T (C.rs k) := C.main T hT

/-- the shifted combinations -/
def gs0 (δ s₀ : ℝ) (k : ℕ) (s σ : ℝ) : ℝ := D4.ev (TT h δ (s₀ + s) σ) (C.rs k)

theorem gs0_cont {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) {k : ℕ} (hk : k < P.length) :
    Continuous fun z : ℝ × ℝ => gs0 h C δ s₀ k z.1 z.2 := by
  have hsh : Continuous fun z : ℝ × ℝ => (s₀ + z.1, z.2) := by fun_prop
  exact (ev_cont h hδ (C.rsv k hk)).comp hsh

theorem gs0_ds {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) {k : ℕ} (hk : k + 1 < P.length) (s σ : ℝ) :
    HasDerivAt (fun s => gs0 h C δ s₀ k s σ) (gs0 h C δ s₀ (k + 1) s σ) s := by
  have h2 := (ev_ds h hδ.le (C.rsv k (by omega)) (s₀ + s) σ).comp_const_add s₀ s
  rwa [C.step _ (TT_TF h hδ.le _ _) k hk] at h2

/-- the boundary combination -/
def Hs0 (δ s₀ s σ : ℝ) : ℝ := Hf (TT h δ (s₀ + s) σ) C.hc
/-- its derivative in `σ` -/
def Hs1 (δ s₀ s σ : ℝ) : ℝ := Hf (omT (TT h δ (s₀ + s) σ)) C.hc

theorem Hs1_cont {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) :
    Continuous fun z : ℝ × ℝ => Hs1 h C δ s₀ z.1 z.2 := by
  have hsh : Continuous fun z : ℝ × ℝ => (s₀ + z.1, z.2) := by fun_prop
  have h1 : Continuous fun z : ℝ × ℝ => Hf (omT (TT h δ z.1 z.2)) C.hc := Hf_om_cont h C.hcv hδ
  have h2 := h1.comp hsh
  exact h2

theorem Hs0_dσ {δ : ℝ} (hδ : 0 < δ) (s₀ s σ : ℝ) :
    HasDerivAt (fun σ => Hs0 h C δ s₀ s σ) (Hs1 h C δ s₀ s σ) σ :=
  Hf_dσ h C.hcv hδ.le (s₀ + s) σ

theorem Hs1_le {δ : ℝ} (hδ : 0 < δ) (s₀ s σ : ℝ) : Hs1 h C δ s₀ s σ
    ≤ ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * gs0 h C δ s₀ k s σ :=
  Crt.main' C (TT_TF h hδ.le _ _)

/-- the inequality on a box, with boundary terms -/
theorem weak_box (hP : P.length ≤ 7) (hP0 : 0 < P.length) {δ : ℝ} (hδ : 0 < δ) {S : ℝ} (hS : 0 ≤ S)
    (s₀ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∫ s in (-S)..S, V2.chi S 0 s * (Hs0 h C δ s₀ s M - Hs0 h C δ s₀ s (-M))
      ≤ ∫ s in (-S)..S, psi P S s * ∫ σ in (-M)..M, gs0 h C δ s₀ 0 s σ :=
  box hP hP0 (fun _ hk => gs0_cont h C hδ s₀ hk) (Hs1_cont h C hδ s₀)
    (fun _ hk s σ => gs0_ds h C hδ s₀ hk s σ) (Hs0_dσ h C hδ s₀) (Hs1_le h C hδ s₀) hS hM

/-- the boundary terms are small -/
theorem bdry {δ : ℝ} (hδ : 0 < δ) {S : ℝ} (hS : 0 ≤ S) (s₀ N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, N ≤ M ∧ 0 ≤ M ∧
      -ε ≤ ∫ s in (-S)..S, V2.chi S 0 s * (Hs0 h C δ s₀ s M - Hs0 h C δ s₀ s (-M)) := by
  obtain ⟨C₁, hC₁, h1⟩ := Hf_low h C.hcv hδ (|s₀| + S)
  obtain ⟨C₂, hC₂, h2⟩ := Hf_high h C.hcv hδ (|s₀| + S)
  have h3 : Tendsto (fun M : ℝ => (S ^ 2) ^ 7 * (C₂ + C₁) * |S - -S| * exp (-(M / 2))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun M : ℝ => exp (-(M / 2))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
    simpa using h4.const_mul ((S ^ 2) ^ 7 * (C₂ + C₁) * |S - -S|)
  obtain ⟨M, hM1, hM2, hM3⟩ := ((h3.eventually (gt_mem_nhds hε)).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop 0))).exists
  refine ⟨M, hM2, hM3, ?_⟩
  have h5 : ‖∫ s in (-S)..S, V2.chi S 0 s * (Hs0 h C δ s₀ s M - Hs0 h C δ s₀ s (-M))‖
      ≤ (S ^ 2) ^ 7 * ((C₂ + C₁) * exp (-(M / 2))) * |S - -S| := by
    refine norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le (by linarith)] at hs
    have hs' : |s| ≤ S := abs_le.mpr ⟨hs.1.le, hs.2⟩
    have h6 : |s₀ + s| ≤ |s₀| + S := (abs_add_le _ _).trans (by linarith)
    have h7 : |Hs0 h C δ s₀ s M| ≤ C₂ * exp (-(M / 2)) := h2 _ _ h6 hM3
    have h8 : |Hs0 h C δ s₀ s (-M)| ≤ C₁ * exp (-M) := h1 _ _ h6 (by linarith [abs_nonneg s₀])
    have h9 : exp (-M) ≤ exp (-(M / 2)) := exp_le_exp.mpr (by linarith)
    have h10 : V2.chi S 0 s ≤ (S ^ 2) ^ 7 := by
      rw [chi_zero]
      have := sq_nonneg s
      have := sq_le_sq' hs.1.le hs.2
      exact pow_le_pow_left₀ (by linarith) (by linarith) 7
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (chi_nonneg ⟨hs.1.le, hs.2⟩)]
    refine mul_le_mul h10 ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left h9 hC₁
    linarith
  have h11 := neg_le_of_abs_le h5
  have h12 : (S ^ 2) ^ 7 * ((C₂ + C₁) * exp (-(M / 2))) * |S - -S|
      = (S ^ 2) ^ 7 * (C₂ + C₁) * |S - -S| * exp (-(M / 2)) := by ring
  rw [h12] at h11
  linarith

theorem gs0_int {δ : ℝ} (s₀ s M : ℝ) : ∫ σ in (-M)..M, gs0 h C δ s₀ 0 s σ
    = ∫ x in (exp (s₀ + s) * (exp (-M) + δ))..(exp (s₀ + s) * (exp M + δ)),
        Fh h (exp (s₀ + s)) x := by
  rw [← int_r h]
  simp only [gs0, C.rs0]

include C in
/-- **the weak form of `p(θ) R ≥ 0`** -/
theorem weak (hP : P.length ≤ 7) (hP0 : 0 < P.length) {K : ℝ}
    (hf : ∀ a, 0 < a → IntegrableOn (Fh h a) (Ioi 0)) (hK : ∀ a, 0 < a → Rf h a ≤ a ^ 2 * K)
    {S : ℝ} (hS : 0 ≤ S) (s₀ : ℝ) :
    0 ≤ ∫ s in (-S)..S, psi P S s * Rf h (exp (s₀ + s)) := by
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose M hM1 hM0 hM2 using fun n : ℕ => bdry h C (hδ n) hS s₀ n (hδ n)
  have h1 : ∀ n : ℕ, -(1 / ((n : ℝ) + 1))
      ≤ ∫ s in (-S)..S, psi P S s * ∫ σ in (-M n)..(M n), gs0 h C (1 / ((n : ℝ) + 1)) s₀ 0 s σ :=
    fun n => (hM2 n).trans (weak_box h C hP hP0 (hδ n) hS s₀ (hM0 n))
  have lim0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    rwa [neg_zero] at h2
  have hMi : Tendsto M atTop atTop := tendsto_atTop_mono hM1 tendsto_natCast_atTop_atTop
  have hab : ∀ (n : ℕ) s, exp (s₀ + s) * (exp (-M n) + 1 / ((n : ℝ) + 1))
      ≤ exp (s₀ + s) * (exp (M n) + 1 / ((n : ℝ) + 1)) := fun n s => by
    have : exp (-M n) ≤ exp (M n) := exp_le_exp.mpr (by linarith [hM0 n])
    gcongr
  have cR : Continuous fun s => exp (s₀ + s) ^ 2 * K := by fun_prop
  refine le_of_tendsto_of_tendsto' lim0 ?_ h1
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => |psi P S s| * (exp (s₀ + s) ^ 2 * K)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
    exact (psi_cont P S).mul (cont_int (gs0_cont h C (hδ n) s₀ hP0) _ _)
  · refine Eventually.of_forall fun n => ae_of_all _ fun s _ => ?_
    rw [norm_mul, Real.norm_eq_abs, gs0_int h C]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hK _ (exp_pos _))) (abs_nonneg _)
    rw [Real.norm_eq_abs]
    exact trunc_le (hf _ (exp_pos _)) (fun x hx => Fh_nn h (exp_pos _).le hx)
      (by have := hδ n; positivity) (hab n s)
  · exact (((psi_cont P S).abs).mul cR).intervalIntegrable _ _
  · refine ae_of_all _ fun s _ => Tendsto.const_mul _ ?_
    simp only [gs0_int h C, Rf]
    refine trunc_lim (hf _ (exp_pos _)) (fun n => by have := hδ n; positivity)
      (fun n => hab n s) ?_ ?_
    · have h2 : Tendsto (fun n : ℕ => exp (-M n)) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp hMi
      simpa using (h2.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (exp (s₀ + s))
    · refine Tendsto.const_mul_atTop (exp_pos _) ?_
      exact tendsto_atTop_mono (fun n => by
        have := hδ n; change exp (M n) ≤ _; linarith) (tendsto_exp_atTop.comp hMi)

end

end

end BeatLieb.D4.Nd
