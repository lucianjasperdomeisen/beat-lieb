module

public import BeatLieb.Mag.Hs
public import BeatLieb.Mag.Fs

/-!
# The number of negative eigenvalues with a magnetic field

If `‖D u‖² + E ‖u‖² < ‖v u‖²` on an `n`-dimensional space of test functions with values in `F`, and
`μ_i` are the eigenvalues of `v (-Δ + E)⁻¹ v` on `L²(ℝ^d; ℂ)` (without a field), then
`n ≤ (dim F) ∑ exp (s (1 - 1/μ_i))` for every `s > 0`.
-/

@[expose] public section

namespace BeatLieb.Mag

open Filter Topology Real MeasureTheory
open scoped InnerProduct ENNReal

noncomputable section

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- the kinetic energy `∫ ∑_j |D_j u|²` -/
def En (A : Fin d → Rd d → F →L[ℂ] F) (u : Rd d → F) : ℝ := ∫ x, ∑ j, ‖Dm A j u x‖ ^ 2

theorem En_nonneg (A : Fin d → Rd d → F →L[ℂ] F) (u : Rd d → F) : 0 ≤ En A u :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_Jv {E : ℝ} (hE : 0 ≤ E) {b : Rd d → ℝ} (hb : Continuous b)
    {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A) {u : Rd d → F} (hu : Ts u) :
    ‖Jv E hb hA hu‖ ^ 2 = E * (∫ x, ‖u x‖ ^ 2) + ((∫ x, b x ^ 2 * ‖u x‖ ^ 2) + En A u) := by
  have m := memLp_jt E hb hA hu
  have h1 := int_sq (hu.memLp 2)
  have h2 : Integrable (fun x => b x ^ 2 * ‖u x‖ ^ 2) volume := by
    refine (int_sq (m.eval_piLp (some none))).congr (Eventually.of_forall fun x => ?_)
    change ‖((b x : ℝ) : ℂ) • u x‖ ^ 2 = _
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : Integrable (fun x => ∑ j, ‖Dm A j u x‖ ^ 2) volume :=
    integrable_finsetSum _ fun j _ => int_sq (m.eval_piLp (some (some j)))
  have h4 : Integrable (fun x => b x ^ 2 * ‖u x‖ ^ 2 + ∑ j, ‖Dm A j u x‖ ^ 2) volume := h2.add h3
  rw [Jv, norm_sq_toLp, En, ← integral_add h2 h3, ← integral_const_mul,
    ← integral_add (h1.const_mul E) h4]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ‖jt E b A u x‖ ^ 2 = E * ‖u x‖ ^ 2 + (b x ^ 2 * ‖u x‖ ^ 2 + ∑ j, ‖Dm A j u x‖ ^ 2)
  rw [norm_J, jt_none, jt_some_none, norm_smul, norm_smul, mul_pow, mul_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_sqrt hE]
  rfl

theorem norm_sq_mv {v : Rd d → ℝ} (hv : Bc v) {u : Rd d → F} (hu : Ts u) :
    ‖mv v ((hu.memLp 2).toLp u)‖ ^ 2 = ∫ x, v x ^ 2 * ‖u x‖ ^ 2 := by
  rw [mv_toLp hv, norm_sq_toLp]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ‖((v x : ℝ) : ℂ) • u x‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- powers of two by the Cauchy–Schwarz inequality -/
theorem pow_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}
    (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) {l : ℝ} (hl : 0 ≤ l) {w : H}
    (h : l * ‖w‖ ^ 2 ≤ (inner ℂ w (T w)).re) (j : ℕ) : l ^ 2 ^ j * ‖w‖ ≤ ‖(T ^ 2 ^ j) w‖ := by
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  have hTk : ∀ k x y, inner ℂ ((T ^ k) x) y = inner ℂ x ((T ^ k) y) := by
    intro k
    induction k with
    | zero => intro x y; rfl
    | succ k ih =>
      intro x y
      have h1 : (T ^ (k + 1)) x = (T ^ k) (T x) := by rw [pow_succ]; rfl
      have h2 : (T ^ (k + 1)) y = T ((T ^ k) y) := by rw [pow_succ']; rfl
      rw [h1, h2, ih, hT]
  have key : ∀ y : H, ∀ r : ℝ, r * ‖w‖ ^ 2 ≤ (inner ℂ w y).re → r * ‖w‖ ≤ ‖y‖ := by
    intro y r hr
    have h1 : (inner ℂ w y).re ≤ ‖w‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : ‖w‖ * (r * ‖w‖) ≤ ‖w‖ * ‖y‖ := by nlinarith
    exact le_of_mul_le_mul_left h2 h0
  induction j with
  | zero => rw [pow_zero, pow_one, pow_one]; exact key _ _ h
  | succ j ih =>
    have h1 : (inner ℂ w ((T ^ 2 ^ (j + 1)) w)).re = ‖(T ^ 2 ^ j) w‖ ^ 2 := by
      have h2 : (T ^ 2 ^ (j + 1)) w = (T ^ 2 ^ j) ((T ^ 2 ^ j) w) := by
        rw [pow_succ 2 j, mul_two, pow_add]; rfl
      rw [h2, ← hTk, inner_self_eq_norm_sq_to_K]; norm_cast
    refine key _ _ ?_
    rw [h1, pow_succ 2 j, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ih 2

section
variable [FiniteDimensional ℂ F] [CompleteSpace F] {v : Rd d → ℝ} (hv : Bc v) (hv0 : ∀ x, 0 ≤ v x) {E : ℝ} (hE : 0 < E)
  {A : Fin d → Rd d → F →L[ℂ] F} (hA : Fl A)

omit [FiniteDimensional ℂ F] in
include hv hE hA in
/-- the lower bound for `v Rm v` -/
theorem lower {u : Rd d → F} (hu : Ts u)
    (hlt : En A u + E * ∫ x, ‖u x‖ ^ 2 ≤ ∫ x, v x ^ 2 * ‖u x‖ ^ 2) {a : ℝ} (ha : 0 ≤ a) :
    (1 + a)⁻¹ * ‖mv v ((hu.memLp 2).toLp u)‖ ^ 2 ≤
      (⟪mv v ((hu.memLp 2).toLp u), Sv v E (fun x => √a * v x) A (mv v ((hu.memLp 2).toLp u))⟫).re := by
  set u' := (hu.memLp 2).toLp u with hu'
  set w := mv v u' with hw
  have h1 := abs_inner_le (hv.const_mul √a).cont hA hE hu (mv v w)
  have h2 : ⟪u', mv v w⟫ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mv_sym hv, ← hw, inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : ⟪mv v w, Rm E (fun x => √a * v x) A (mv v w)⟫ = ⟪w, Sv v E (fun x => √a * v x) A w⟫ := by
    rw [Sv_apply, mv_sym hv]
  rw [← hu', h2, h3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_sq_Jv hE.le] at h1
  set q := (⟪w, Sv v E (fun x => √a * v x) A w⟫).re with hq
  have h4 : ‖w‖ ^ 2 = ∫ x, v x ^ 2 * ‖u x‖ ^ 2 := norm_sq_mv hv hu
  have h5 : ∫ x, (√a * v x) ^ 2 * ‖u x‖ ^ 2 = a * ‖w‖ ^ 2 := by
    rw [h4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (√a * v x) ^ 2 * ‖u x‖ ^ 2 = a * (v x ^ 2 * ‖u x‖ ^ 2)
    rw [mul_pow, sq_sqrt ha, mul_assoc]
  have hq0 : 0 ≤ q := by
    rw [hq, ← h3, inner_Rm, Complex.ofReal_re]; positivity
  rw [h5] at h1
  have h6 : (‖w‖ ^ 2) ^ 2 ≤ (1 + a) * ‖w‖ ^ 2 * q :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith) hq0)
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases (sq_nonneg ‖w‖).eq_or_lt with h7 | h7
  · rw [← h7]; positivity
  · have h8 : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 * ((1 + a) * q) := by nlinarith
    exact le_of_mul_le_mul_left h8 h7

/-- the functions `v u` as a linear map -/
def Wl (v : Rd d → ℝ) {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] Rd d → F) (hu : ∀ c, Ts (u c)) :
    (Fin n → ℂ) →ₗ[ℂ] Lp F 2 (volume : Measure (Rd d)) where
  toFun c := mv v (((hu c).memLp 2).toLp (u c))
  map_add' c c' := by
    rw [← map_add, ← MemLp.toLp_add]
    congr 1
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_add])
  map_smul' r c := by
    rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
    congr 1
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_smul])

include hv hv0 hE hA in
/-- the count for a fixed power -/
theorem count_pow {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] Rd d → F) (hu : ∀ c, Ts (u c))
    (hlt : ∀ c, c ≠ 0 → En A (u c) + E * ∫ x, ‖u c x‖ ^ 2 < ∫ x, v x ^ 2 * ‖u c x‖ ^ 2)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Ls d)) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (he : ∀ i, Sv v E (fun _ => 0) (Z0 d) (e i) = ((μ i : ℝ) : ℂ) • e i) {a : ℝ} (ha : 0 ≤ a) (j : ℕ)
    (hs : Summable fun i => ((1 + a) * μ i / (1 + a * μ i)) ^ (2 * 2 ^ j)) :
    (n : ℝ) ≤ Module.finrank ℂ F * ∑' i, ((1 + a) * μ i / (1 + a * μ i)) ^ (2 * 2 ^ j) := by
  have ha1 : 0 < 1 + a := by positivity
  set W := Wl v u hu with hW
  have hWn : ∀ c, ‖W c‖ ^ 2 = ∫ x, v x ^ 2 * ‖u c x‖ ^ 2 := fun c => norm_sq_mv hv (hu c)
  -- an orthonormal basis of the space of the functions `v u`
  have hinj : Function.Injective W := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    have h1 := hlt c hne
    rw [← hWn, hc, norm_zero, zero_pow two_ne_zero] at h1
    have h2 := En_nonneg A (u c)
    have h3 : 0 ≤ E * ∫ x, ‖u c x‖ ^ 2 := mul_nonneg hE.le (integral_nonneg fun _ => sq_nonneg _)
    linarith
  have hdim : Module.finrank ℂ (LinearMap.range W) = n := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  set o := (stdOrthonormalBasis ℂ (LinearMap.range W)).reindex (finCongr hdim) with ho
  set w : Fin n → Lp F 2 (volume : Measure (Rd d)) := fun k => (o k : Lp F 2 (volume : Measure (Rd d))) with hw
  have hwo : Orthonormal ℂ w := o.orthonormal.comp_linearIsometry (LinearMap.range W).subtypeₗᵢ
  -- the operators
  set b : Rd d → ℝ := fun x => √a * v x with hb
  have hbc : Bc b := hv.const_mul √a
  set T := Sv v E b A with hT
  set S := Sv v E b (Z0 d) with hS
  set m := 2 ^ j with hm
  have h1 : ∀ k, ((1 + a)⁻¹ ^ m) ^ 2 ≤ ‖(T ^ m) (w k)‖ ^ 2 := by
    intro k
    obtain ⟨c, hc⟩ := (o k).2
    have hwk : ‖w k‖ = 1 := hwo.1 k
    have h2 : (1 + a)⁻¹ * ‖w k‖ ^ 2 ≤ (⟪w k, T (w k)⟫).re := by
      have h3 : w k = W c := hc.symm
      rw [h3]
      refine lower hv hE hA (hu c) ?_ ha
      by_cases h4 : c = 0
      · subst h4
        have h5 : u 0 = 0 := map_zero u
        have h6 := hWn 0
        rw [map_zero, norm_zero, zero_pow two_ne_zero] at h6
        rw [← h6, h5]
        have h7 : En A (0 : Rd d → F) = 0 := by
          rw [En]
          simp [Dm, pt]
        rw [h7]; simp
      · exact (hlt c h4).le
    have h3 := pow_lower (Sv_sym hv E b A) (inv_nonneg.2 ha1.le) h2 j
    rw [hwk, mul_one] at h3
    exact pow_le_pow_left₀ (by positivity) h3 2
  -- the eigenvalues
  have hSe : ∀ i, (S ^ m) (e i) = (((μ i / (1 + a * μ i)) ^ m : ℝ) : ℂ) • e i := by
    intro i
    have h2 : S (e i) = ((μ i / (1 + a * μ i) : ℝ) : ℂ) • e i := by
      have h3 := Sv_eig hE hv √a fl_zero (hμ i) (he i)
      rw [sq_sqrt ha] at h3
      exact h3
    have h4 : ∀ k : ℕ, (S ^ k) (e i) = (((μ i / (1 + a * μ i)) ^ k : ℝ) : ℂ) • e i := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Complex.ofReal_one, one_smul]; rfl
      | succ k ih =>
        have h5 : (S ^ (k + 1)) (e i) = (S ^ k) (S (e i)) := by rw [pow_succ]; rfl
        rw [h5, h2, map_smul, ih, smul_smul, ← Complex.ofReal_mul, ← pow_succ']
    exact h4 m
  have hSn : ∀ i, ‖(S ^ m) (e i)‖ₑ ^ 2 = ENNReal.ofReal ((μ i / (1 + a * μ i)) ^ (2 * m)) := by
    intro i
    rw [hSe, eNorm_sq_eq, norm_smul, e.orthonormal.1 i, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, ← pow_mul, mul_comm m 2]
  have hr : ∀ i, (μ i / (1 + a * μ i)) ^ (2 * m)
      = (1 + a)⁻¹ ^ (2 * m) * ((1 + a) * μ i / (1 + a * μ i)) ^ (2 * m) := by
    intro i
    rw [← mul_pow]
    congr 1
    field_simp
  have hs' : Summable fun i => (μ i / (1 + a * μ i)) ^ (2 * m) := by
    simp_rw [hr]; exact hs.mul_left _
  have hnn : ∀ i, 0 ≤ (μ i / (1 + a * μ i)) ^ (2 * m) := fun i => by
    have := hμ i
    positivity
  have h2 : ∑' i, ‖(S ^ m) (e i)‖ₑ ^ 2 = ENNReal.ofReal (∑' i, (μ i / (1 + a * μ i)) ^ (2 * m)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hs']
    exact tsum_congr hSn
  have h3 := hs_dom (B := T ^ m) (P := S ^ m) e (fun f h hfh => hfh.pow hv hv0 hE hbc.cont hA m)
    (by rw [h2]; exact ENNReal.ofReal_ne_top) hwo
  rw [h2] at h3
  -- the conclusion
  have h4 : ENNReal.ofReal (n * (1 + a)⁻¹ ^ (2 * m)) ≤ ∑ k, ‖(T ^ m) (w k)‖ₑ ^ 2 := by
    calc ENNReal.ofReal (n * (1 + a)⁻¹ ^ (2 * m))
        = ∑ _k : Fin n, ENNReal.ofReal ((1 + a)⁻¹ ^ (2 * m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
          rw [eNorm_sq_eq, mul_comm 2 m, pow_mul]
          exact ENNReal.ofReal_le_ofReal (h1 k)
  have h5 := h4.trans h3
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hnn))] at h5
  simp_rw [hr] at h5
  rw [tsum_mul_left] at h5
  have h6 : 0 < (1 + a)⁻¹ ^ (2 * m) := by positivity
  have h7 : (1 + a)⁻¹ ^ (2 * m) * n ≤ (1 + a)⁻¹ ^ (2 * m)
      * (Module.finrank ℂ F * ∑' i, ((1 + a) * μ i / (1 + a * μ i)) ^ (2 * m)) := by
    linarith
  exact le_of_mul_le_mul_left h7 h6

include hv hv0 hE hA in
/-- **the comparison with a magnetic field**: the count is bounded by a sum over the eigenvalues without
a field -/
theorem count_fs {n : ℕ} (u : (Fin n → ℂ) →ₗ[ℂ] Rd d → F) (hu : ∀ c, Ts (u c))
    (hlt : ∀ c, c ≠ 0 → En A (u c) + E * ∫ x, ‖u c x‖ ^ 2 < ∫ x, v x ^ 2 * ‖u c x‖ ^ 2)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Ls d)) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (he : ∀ i, Sv v E (fun _ => 0) (Z0 d) (e i) = ((μ i : ℝ) : ℂ) • e i)
    (h4 : Summable fun i => μ i ^ 4) {s : ℝ} (hs : 0 < s) :
    Summable (fun i => fs s (μ i)) ∧ (n : ℝ) ≤ Module.finrank ℂ F * ∑' i, fs s (μ i) := by
  obtain ⟨h1, h2⟩ := sum_fs hs hμ h4
  refine ⟨h1, ge_of_tendsto' (h2.const_mul _) fun j => ?_⟩
  have h3 : Summable fun i => gj s (j + 1) (μ i) :=
    Summable.of_nonneg_of_le (fun i => gj_nonneg hs _ (hμ i)) (fun i => gj_le hs j (hμ i))
      (h4.mul_left _)
  exact count_pow hv hv0 hE hA u hu hlt e hμ he (aj_pos hs _).le (j + 1) h3

end

end

end BeatLieb.Mag
