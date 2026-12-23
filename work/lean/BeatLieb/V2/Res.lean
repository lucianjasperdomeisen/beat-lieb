module

public import BeatLieb.V2.KTr
public import BeatLieb.V2.Fou

/-!
# The resolvent in momentum space

`G = (-Δ + αV + e)⁻¹` is the pair `(g₀, Γ)` with `g₀(p) = 1/((2π|p|)²+e)` and
`Γ(p,q) = -α g₀(p) g₀(q) (V̂(p-q) - α K(p,q))`, `K(p,q) = ⟪V e_p, G (V e_q)⟫`.
`K` decays rapidly in `p - q`, uniformly in the parameters.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `V = φ²` is a real test function -/
theorem rtV {φ : E3 → ℂ} (h : RT φ) : RT (VV φ) := ⟨h.scV, h.realV⟩

variable {φ : E3 → ℂ} (h : RT φ)

/-- `K(p,q) = ⟪V e_p, G (V e_q)⟫` -/
def Kk (α e : ℝ) (p q : E3) : ℂ := ⟪ex (rtV h) p, h.op.G α e (ex (rtV h) q)⟫

/-- `V̂(p-q) - α K(p,q)` -/
def Mk (α e : ℝ) (p q : E3) : ℂ := ft (rtV h) (p - q) - α * Kk h α e p q

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

theorem G_apply (u : L2) :
    h.op.G α e u = G0op e (u - (α : ℂ) • mulOp (VV φ) (h.op.G α e u)) := by
  have h1 := h.op.G_eq hα he
  have h2 : h.op.V = mulOp (VV φ) := h.mulOp_VV
  rw [h2] at h1
  conv_lhs => rw [h1]
  rw [sub_ap, smul_ap, map_sub, map_smul]
  rfl

/-- the resolvent equation in momentum space -/
theorem Fo_G (u : L2) : Fo (h.op.G α e u) =ᵐ[volume]
    fun p => gs e p * (Fo u p - α * ⟪ex (rtV h) p, h.op.G α e u⟫) := by
  have h1 : Fo (h.op.G α e u)
      = mulOp (gs e) (Fo u - (α : ℂ) • Fo (mulOp (VV φ) (h.op.G α e u))) := by
    conv_lhs => rw [G_apply h hα he]
    change Fo (Fi (mulOp (gs e) (Fo _))) = _
    rw [Fo_Fi_apply, map_sub, map_smul]
  rw [h1]
  filter_upwards [coeFn_mulOp (BC_gs he) (Fo u - (α : ℂ) • Fo (mulOp (VV φ) (h.op.G α e u))),
    Lp.coeFn_sub (Fo u) ((α : ℂ) • Fo (mulOp (VV φ) (h.op.G α e u))),
    Lp.coeFn_smul (α : ℂ) (Fo (mulOp (VV φ) (h.op.G α e u))),
    Fo_mulOp_rep (rtV h) (h.op.G α e u)] with p h2 h3 h4 h5
  rw [h2, h3, Pi.sub_apply, h4, Pi.smul_apply, h5, smul_eq_mul]

theorem Fo_G_ex (q : E3) : Fo (h.op.G α e (ex (rtV h) q)) =ᵐ[volume]
    fun p => gs e p * Mk h α e p q := by
  filter_upwards [Fo_G h hα he (ex (rtV h) q), Fo_ex (rtV h) q] with p h1 h2
  rw [h1, h2]; rfl

/-- `K = V̂ ∗ g₀ (V̂ - αK)` -/
theorem Kk_eq (p q : E3) :
    Kk h α e p q = ∫ r, ft (rtV h) (p - r) * (gs e r * Mk h α e r q) := by
  rw [Kk, ← inner_Fo, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [Fo_ex (rtV h) p, Fo_G_ex h hα he q] with r h1 h2
  rw [h1, h2, conj_ft_sub]

theorem conj_Kk (p q : E3) : conj (Kk h α e q p) = Kk h α e p q := by
  rw [Kk, Kk, inner_conj_symm]
  conv_lhs => rw [← h.op.star_G hα he]
  exact inner_star_left _ _ _

theorem conj_Mk (p q : E3) : conj (Mk h α e q p) = Mk h α e p q := by
  rw [Mk, Mk, map_sub, map_mul, conj_ft_sub, conj_Kk h hα he, Complex.conj_ofReal]

theorem norm_Kk_le (p q : E3) :
    ‖Kk h α e p q‖ ≤ ‖em (sch (rtV h))‖ * (1 / e * ‖em (sch (rtV h))‖) := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := norm_ex_le (rtV h) p
  have h2 := norm_ex_le (rtV h) q
  have h3 := h.op.norm_G_le hα he
  have h4 := (h.op.G α e).le_opNorm (ex (rtV h) q)
  have h5 : ‖h.op.G α e (ex (rtV h) q)‖ ≤ 1 / e * ‖em (sch (rtV h))‖ :=
    h4.trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
  exact mul_le_mul h1 h5 (norm_nonneg _) (norm_nonneg _)

end

theorem continuous_Kk (α e : ℝ) : Continuous fun z : E3 × E3 => Kk h α e z.1 z.2 :=
  ((continuous_ex (rtV h)).comp continuous_fst).inner
    ((h.op.G α e).continuous.comp ((continuous_ex (rtV h)).comp continuous_snd))

theorem continuous_Mk (α e : ℝ) : Continuous fun z : E3 × E3 => Mk h α e z.1 z.2 :=
  ((continuous_ft (rtV h)).comp (continuous_fst.sub continuous_snd)).sub
    (continuous_const.mul (continuous_Kk h α e))

/-! ### Parameters -/

variable {J : Type} {w : Wt J}

/-- admissible parameters: `0 ≤ α ≤ A` and `e ≍ ℓ²` -/
structure Par (w : Wt J) (α e : J → ℝ) : Prop where
  nn : ∀ i, 0 ≤ α i
  le : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, α i ≤ A
  lo : ∃ c : ℝ, 0 < c ∧ ∀ i, c * w.l i ^ 2 ≤ e i
  hi : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, e i ≤ C * w.l i ^ 2

namespace Par
variable {α e : J → ℝ} (P : Par w α e)
include P

theorem pos (i : J) : 0 < e i := by
  obtain ⟨c, hc, h⟩ := P.lo
  have := w.l_pos i
  exact (by positivity : 0 < c * w.l i ^ 2).trans_le (h i)

theorem pos_le : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ e i := by
  obtain ⟨c, hc, h⟩ := P.lo
  refine ⟨c, hc, fun i => le_trans ?_ (h i)⟩
  exact le_mul_of_one_le_right hc.le (one_le_pow₀ (w.one_le i))

/-- `g₀` has order `-2` -/
theorem od_gs : w.OD (-2) fun i p => gs (e i) p := by
  obtain ⟨c, hc, h⟩ := P.lo
  refine ⟨2 / c + 1, by positivity, fun i p => ?_⟩
  have h0 := P.pos i
  have hl := w.l_pos i
  have hd : 0 < (2 * π * ‖p‖) ^ 2 + e i := by positivity
  change ‖gs (e i) p‖ ≤ _
  rw [gs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), zpow_neg,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hd (w.zpow_pos 2 i p), one_mul]
  have h1 : w.lam i p ^ (2 : ℤ) = (w.l i + ‖p‖) ^ 2 := by unfold Wt.lam; norm_cast
  rw [h1]
  have h2 : w.l i ^ 2 ≤ e i / c := by rw [le_div_iff₀ hc, mul_comm]; exact h i
  have h3 : 2 * ‖p‖ ^ 2 ≤ (2 * π * ‖p‖) ^ 2 := by
    have : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
    have h4 : (1 : ℝ) ≤ π ^ 2 := one_le_pow₀ this
    have h5 := sq_nonneg ‖p‖
    calc 2 * ‖p‖ ^ 2 ≤ 4 * π ^ 2 * ‖p‖ ^ 2 := by nlinarith
      _ = _ := by ring
  have h4 : (w.l i + ‖p‖) ^ 2 ≤ 2 * w.l i ^ 2 + 2 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg (w.l i - ‖p‖)]
  have h5 : 0 ≤ 2 / c * (2 * π * ‖p‖) ^ 2 := by positivity
  calc (w.l i + ‖p‖) ^ 2 ≤ 2 * (e i / c) + (2 * π * ‖p‖) ^ 2 := by linarith
    _ = 2 / c * e i + (2 * π * ‖p‖) ^ 2 := by ring
    _ ≤ (2 / c + 1) * ((2 * π * ‖p‖) ^ 2 + e i) := by nlinarith

theorem gs_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ i p, (1 + ‖p‖) * ‖gs (e i) p‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := P.od_gs
  refine ⟨C, hC, fun i p => ?_⟩
  have h1 : 1 + ‖p‖ ≤ w.lam i p := by have := w.one_le i; unfold Wt.lam; linarith
  have h2 := w.lam_pos i p
  have h3 := w.one_le_lam i p
  calc (1 + ‖p‖) * ‖gs (e i) p‖ ≤ w.lam i p * (C * w.lam i p ^ (-2 : ℤ)) := by
        have := h i p; gcongr
    _ = C * (w.lam i p)⁻¹ := by
        rw [zpow_neg]
        have : w.lam i p ^ (2 : ℤ) = w.lam i p * w.lam i p := by rw [zpow_two]
        rw [this]; field_simp
    _ ≤ C := mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ h3)

/-- **`K` decays rapidly in `p - q`.** Each step gains a factor `1+|p|` from `g₀`, and by symmetry a
factor `1+|q|`. -/
theorem Kk_decay (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p q, (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) p q‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨c, hc, h1⟩ := P.pos_le
    refine ⟨‖em (sch (rtV h))‖ * (1 / c * ‖em (sch (rtV h))‖), by positivity, fun i p q => ?_⟩
    rw [pow_zero, one_mul]
    refine (norm_Kk_le h (P.nn i) (P.pos i) p q).trans ?_
    have := h1 i
    gcongr
  | succ n ih =>
    obtain ⟨C, hC, h1⟩ := ih
    obtain ⟨A, hA, hA'⟩ := P.le
    obtain ⟨D, hD, h2⟩ := ft_decay (rtV h) (n + 5)
    obtain ⟨D', hD', h3⟩ := ft_decay (rtV h) n
    obtain ⟨B, hB, h4⟩ := P.gs_le
    have h5 : ∀ i r q, (1 + ‖r - q‖) ^ n * ‖Mk h (α i) (e i) r q‖ ≤ D' + A * C := fun i r q => by
      have e1 : ‖Mk h (α i) (e i) r q‖ ≤ ‖ft (rtV h) (r - q)‖ + A * ‖Kk h (α i) (e i) r q‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nn i)]
        have := hA' i
        gcongr
      calc _ ≤ (1 + ‖r - q‖) ^ n * (‖ft (rtV h) (r - q)‖ + A * ‖Kk h (α i) (e i) r q‖) := by gcongr
        _ = (1 + ‖r - q‖) ^ n * ‖ft (rtV h) (r - q)‖
            + A * ((1 + ‖r - q‖) ^ n * ‖Kk h (α i) (e i) r q‖) := by ring
        _ ≤ _ := add_le_add (h3 _) (mul_le_mul_of_nonneg_left (h1 i r q) hA)
    have key : ∀ i p q, (1 + ‖p‖) * (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) p q‖
        ≤ D * B * (D' + A * C) * I4 := fun i p q => by
      have hpos : 0 < (1 + ‖p‖) * (1 + ‖p - q‖) ^ n := by positivity
      have e1 : ∀ r, ‖ft (rtV h) (p - r) * (gs (e i) r * Mk h (α i) (e i) r q)‖
          ≤ ((1 + ‖p‖) * (1 + ‖p - q‖) ^ n)⁻¹ * (D * B * (D' + A * C)) * br (r - p) := fun r => by
        rw [mul_assoc, le_inv_mul_iff₀ hpos, br_sub_comm, br, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity), norm_mul, norm_mul]
        have t1 : 1 + ‖p‖ ≤ (1 + ‖p - r‖) * (1 + ‖r‖) := by
          have : ‖p‖ ≤ ‖p - r‖ + ‖r‖ := by simpa using norm_add_le (p - r) r
          nlinarith [norm_nonneg (p - r), norm_nonneg r,
            mul_nonneg (norm_nonneg (p - r)) (norm_nonneg r)]
        have t2 : 1 + ‖p - q‖ ≤ (1 + ‖p - r‖) * (1 + ‖r - q‖) := by
          have : ‖p - q‖ ≤ ‖p - r‖ + ‖r - q‖ := by
            simpa using norm_add_le (p - r) (r - q)
          nlinarith [norm_nonneg (p - r), norm_nonneg (r - q),
            mul_nonneg (norm_nonneg (p - r)) (norm_nonneg (r - q))]
        have t3 : (1 + ‖p - q‖) ^ n ≤ (1 + ‖p - r‖) ^ n * (1 + ‖r - q‖) ^ n := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) t2 n
        calc (1 + ‖p‖) * (1 + ‖p - q‖) ^ n
              * (‖ft (rtV h) (p - r)‖ * (‖gs (e i) r‖ * ‖Mk h (α i) (e i) r q‖))
              * (1 + ‖p - r‖) ^ 4
            ≤ ((1 + ‖p - r‖) * (1 + ‖r‖)) * ((1 + ‖p - r‖) ^ n * (1 + ‖r - q‖) ^ n)
              * (‖ft (rtV h) (p - r)‖ * (‖gs (e i) r‖ * ‖Mk h (α i) (e i) r q‖))
              * (1 + ‖p - r‖) ^ 4 := by gcongr
          _ = ((1 + ‖p - r‖) ^ (n + 5) * ‖ft (rtV h) (p - r)‖) * ((1 + ‖r‖) * ‖gs (e i) r‖)
              * ((1 + ‖r - q‖) ^ n * ‖Mk h (α i) (e i) r q‖) := by ring
          _ ≤ D * B * (D' + A * C) := by
              have := h2 (p - r); have := h4 i r; have := h5 i r q
              gcongr
      have e2 := norm_integral_le_of_norm_le ((integrable_br_sub p).const_mul _)
        (Eventually.of_forall e1)
      rw [← Kk_eq h (P.nn i) (P.pos i), integral_const_mul, integral_br_sub, mul_assoc,
        le_inv_mul_iff₀ hpos] at e2
      exact e2
    refine ⟨2 * (D * B * (D' + A * C) * I4), by have := I4_nonneg; positivity, fun i p q => ?_⟩
    have e1 := key i p q
    have e2 := key i q p
    have e3 : ‖Kk h (α i) (e i) q p‖ = ‖Kk h (α i) (e i) p q‖ := by
      rw [← conj_Kk h (P.nn i) (P.pos i) p q, RCLike.norm_conj]
    rw [e3, norm_sub_rev q p] at e2
    have e4 : 1 + ‖p - q‖ ≤ (1 + ‖p‖) + (1 + ‖q‖) := by linarith [norm_sub_le p q]
    calc (1 + ‖p - q‖) ^ (n + 1) * ‖Kk h (α i) (e i) p q‖
        = (1 + ‖p - q‖) * ((1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) p q‖) := by ring
      _ ≤ ((1 + ‖p‖) + (1 + ‖q‖)) * ((1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) p q‖) := by gcongr
      _ = (1 + ‖p‖) * (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) p q‖
          + (1 + ‖q‖) * (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) p q‖ := by ring
      _ ≤ _ := by linarith

theorem ok_Mk : w.OK 0 fun i => Mk h (α i) (e i) := by
  intro N
  obtain ⟨A, hA, hA'⟩ := P.le
  obtain ⟨C, hC, h1⟩ := P.Kk_decay h N
  obtain ⟨D, hD, h2⟩ := ft_decay (rtV h) N
  refine ⟨D + A * C, by positivity, fun i p q => ?_⟩
  rw [zpow_zero, mul_one]
  have e1 : ‖Mk h (α i) (e i) p q‖ ≤ ‖ft (rtV h) (p - q)‖ + A * ‖Kk h (α i) (e i) p q‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nn i)]
    have := hA' i
    gcongr
  calc _ ≤ (1 + ‖p - q‖) ^ N * (‖ft (rtV h) (p - q)‖ + A * ‖Kk h (α i) (e i) p q‖) := by gcongr
    _ = (1 + ‖p - q‖) ^ N * ‖ft (rtV h) (p - q)‖
        + A * ((1 + ‖p - q‖) ^ N * ‖Kk h (α i) (e i) p q‖) := by ring
    _ ≤ _ := add_le_add (h2 _) (mul_le_mul_of_nonneg_left (h1 i p q) hA)

theorem od_α : w.OD 0 fun i _ => ((α i : ℝ) : ℂ) := by
  obtain ⟨A, hA, h⟩ := P.le
  refine KOp.OD_bdd (C := A) fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nn i)]; exact h i

theorem od_e : w.OD 2 fun i _ => ((e i : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := P.hi
  refine ⟨C, hC, fun i p => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.pos i)]
  refine (h i).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h1 : w.lam i p ^ (2 : ℤ) = w.lam i p ^ 2 := by norm_cast
  rw [h1]
  exact pow_le_pow_left₀ (w.l_pos i).le (w.l_le_lam i p) 2

end Par

/-! ### The elements of the ring -/

/-- multiplication by a real test function `f`: the kernel `f̂(p-q)` -/
def Mr (w : Wt J) {f : E3 → ℂ} (hf : RT f) : KOp w :=
  ⟨fun _ => ⟨fun _ => 0, fun p q => ft hf (p - q)⟩, fun _ => stronglyMeasurable_const,
    fun _ => ((continuous_ft hf).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable,
    0, Wt.OD.zero 0, fun N => by
      obtain ⟨C, hC, h⟩ := ft_decay hf N
      exact ⟨C, hC, fun i p q => by rw [zpow_zero, mul_one]; exact h _⟩⟩

section Mr
variable {f g : E3 → ℂ} (hf : RT f)

@[simp] theorem Mr_D (i : J) (p : E3) : ((Mr w hf).a i).D p = 0 := rfl
@[simp] theorem Mr_k (i : J) (p q : E3) : ((Mr w hf).a i).k p q = ft hf (p - q) := rfl

theorem kn_Mr : KOp.Kn 0 (Mr w hf) := ⟨fun _ _ => rfl, fun N => by
  obtain ⟨C, hC, h⟩ := ft_decay hf N
  exact ⟨C, hC, fun i p q => by rw [zpow_zero, mul_one]; exact h _⟩⟩

theorem star_Mr : star (Mr w hf) = Mr w hf :=
  KOp.ext' (fun i p => by simp) fun i p q => by simp [conj_ft_sub]

/-- `f · f = f²` in the ring -/
theorem Mr_mul (hg : RT g) (hfg : ∀ x, g x = f x * f x) : Mr w hf * Mr w hf = Mr w hg :=
  KOp.ext' (fun i p => by simp) fun i p q => by
    simp only [KOp.mul_k, Mr_D, Mr_k, zero_mul, mul_zero, zero_add]
    rw [← inner_ex hf hg hfg p q, ← inner_Fo, inner_L2]
    refine integral_congr_ae ?_
    filter_upwards [Fo_ex hf p, Fo_ex hf q] with r h1 h2
    rw [h1, h2, conj_ft_sub]
end Mr

theorem norm_coord_le (p : E3) (j : Fin 3) : ‖p j‖ ≤ ‖p‖ :=
  EuclideanSpace.norm_eq p ▸ PiLp.norm_apply_le p j

theorem od_dj (j : Fin 3) : w.OD 1 fun _ p => 2 * π * I * (p j : ℂ) := by
  refine ⟨2 * π, by positivity, fun i p => ?_⟩
  have h1 : ‖(2 * π * I * (p j : ℂ) : ℂ)‖ = 2 * π * ‖p j‖ := by
    simp [abs_of_pos pi_pos]
  rw [h1, zpow_one]
  exact mul_le_mul_of_nonneg_left ((norm_coord_le p j).trans (w.norm_le_lam i p)) (by positivity)

/-- `∂ⱼ` -/
def dj (w : Wt J) (j : Fin 3) : KOp w :=
  KOp.dg (fun _ p => 2 * π * I * (p j : ℂ))
    (fun _ => (Continuous.mul continuous_const (Complex.continuous_ofReal.comp
      (by fun_prop))).stronglyMeasurable) ⟨1, od_dj j⟩

theorem W_dj (j : Fin 3) : KOp.W 1 (dj w j) := KOp.W.dg (od_dj j)

theorem isD_dj (j : Fin 3) : KOp.IsD (dj w j) := fun _ _ _ => rfl

theorem star_dj (j : Fin 3) : star (dj w j) = -dj w j :=
  KOp.ext' (fun i p => by
    simp only [dj, KOp.star_D, KOp.neg_D, KOp.dg_D, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring) fun i p q => by simp [dj]

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

/-- the coupling as a central element -/
def ca : KOp w := KOp.cc (fun i => ((α i : ℝ) : ℂ)) ⟨0, P.od_α⟩
/-- the energy as a central element -/
def ce : KOp w := KOp.cc (fun i => ((e i : ℝ) : ℂ)) ⟨2, P.od_e⟩

theorem ca_comm (A : KOp w) : P.ca * A = A * P.ca := KOp.cc_comm A
theorem ce_comm (A : KOp w) : P.ce * A = A * P.ce := KOp.cc_comm A

theorem W_ca : KOp.W 0 P.ca := KOp.W.cc P.od_α
theorem W_ce : KOp.W 2 P.ce := KOp.W.cc P.od_e

/-- the resolvent as a pair, at one parameter -/
def rg (α e : ℝ) : RK := ⟨gs e, fun p q => -α * (gs e p * Mk h α e p q * gs e q)⟩

include P in
theorem ok_rg : w.OK (-4) fun i => (rg h (α i) (e i)).k := by
  have h1 := ((P.ok_Mk h).Dmul P.od_gs).mulD P.od_gs
  have h2 := KOp.OK_smul (-1) (h1.mono (t := -4) (by norm_num))
  have h3 : w.OK (0 + -4) fun i p q => ((α i : ℝ) : ℂ)
      * (-1 * (gs (e i) p * Mk h (α i) (e i) p q * gs (e i) q)) := h2.Dmul P.od_α
  have h4 : (fun i => (rg h (α i) (e i)).k) = fun i p q => ((α i : ℝ) : ℂ)
      * (-1 * (gs (e i) p * Mk h (α i) (e i) p q * gs (e i) q)) := by
    funext i p q; simp only [rg]; ring
  rw [h4]; exact h3

/-- **the resolvent** -/
def Gr : KOp w :=
  ⟨fun i => rg h (α i) (e i), fun i => (BC_gs (P.pos i)).cont.stronglyMeasurable, fun i => by
      have h1 := (BC_gs (P.pos i)).cont
      exact (continuous_const.mul (((h1.comp continuous_fst).mul (continuous_Mk h _ _)).mul
        (h1.comp continuous_snd))).stronglyMeasurable,
    -2, P.od_gs, (P.ok_rg h).mono (by norm_num)⟩

theorem Gr_a (i : J) : (P.Gr h).a i = rg h (α i) (e i) := rfl
@[simp] theorem Gr_D (i : J) (p : E3) : ((P.Gr h).a i).D p = gs (e i) p := rfl
@[simp] theorem Gr_k (i : J) (p q : E3) : ((P.Gr h).a i).k p q
    = -(α i) * (gs (e i) p * Mk h (α i) (e i) p q * gs (e i) q) := rfl

theorem W_Gr : KOp.W (-2) (P.Gr h) := ⟨P.od_gs, P.ok_rg h⟩

theorem star_Gr : star (P.Gr h) = P.Gr h :=
  KOp.ext' (fun i p => by simp [gs_conj]) fun i p q => by
    simp only [KOp.star_k, Gr_k, map_mul, map_neg, Complex.conj_ofReal, gs_conj,
      conj_Mk h (P.nn i) (P.pos i)]
    ring

/-- `-Δ + αV + e` -/
def Hr : KOp w := -∑ j, dj w j * dj w j + P.ca * Mr w (rtV h) + P.ce

theorem sum_dj_D (i : J) (p : E3) :
    ((∑ j, dj w j * dj w j).a i).D p = -(((2 * π * ‖p‖) ^ 2 : ℝ) : ℂ) := by
  rw [Fin.sum_univ_three, mul_pow, norm_sq_E3]
  simp only [KOp.add_D, KOp.mul_D, dj, KOp.dg_D]
  push_cast
  linear_combination (4 * π ^ 2 * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2)) * Complex.I_sq

theorem isD_sum_dj : KOp.IsD (∑ j, dj w j * dj w j) := by
  rw [Fin.sum_univ_three]
  exact (((isD_dj 0).mul (isD_dj 0)).add ((isD_dj 1).mul (isD_dj 1))).add
    ((isD_dj 2).mul (isD_dj 2))

theorem Hr_D (i : J) (p : E3) :
    ((P.Hr h).a i).D p = (((2 * π * ‖p‖) ^ 2 + e i : ℝ) : ℂ) := by
  rw [Hr, KOp.add_D, KOp.add_D, KOp.neg_D, sum_dj_D]
  simp [ce, KOp.cc]

theorem Hr_k (i : J) (p q : E3) :
    ((P.Hr h).a i).k p q = α i * ft (rtV h) (p - q) := by
  rw [Hr, KOp.add_k, KOp.add_k, KOp.neg_k, isD_sum_dj i p q, ca, KOp.cc_mul_k]
  simp [ce, KOp.cc]

theorem Hr_mul_Gr : P.Hr h * P.Gr h = 1 := by
  have hg : ∀ i p, (((2 * π * ‖p‖) ^ 2 + e i : ℝ) : ℂ) * gs (e i) p = 1 := fun i p => by
    rw [mul_comm]; exact gs_mul (P.pos i) p
  refine KOp.ext' (fun i p => ?_) fun i p q => ?_
  · rw [KOp.mul_D, Hr_D, Gr_D, hg]; rfl
  · rw [KOp.mul_k, Hr_D, Gr_k, Hr_k, Gr_D, KOp.one_k]
    have h1 : ∫ r, ((P.Hr h).a i).k p r * ((P.Gr h).a i).k r q
        = -(α i) * α i * gs (e i) q * Kk h (α i) (e i) p q := by
      rw [Kk_eq h (P.nn i) (P.pos i), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [Hr_k, Gr_k]; ring
    rw [h1, Mk]
    linear_combination (-(α i : ℂ) * (ft (rtV h) (p - q) - α i * Kk h (α i) (e i) p q)
      * gs (e i) q) * hg i p

theorem star_ca : star P.ca = P.ca :=
  KOp.ext' (fun i p => by simp [ca, KOp.cc]) fun i p q => by simp [ca, KOp.cc]

theorem star_ce : star P.ce = P.ce :=
  KOp.ext' (fun i p => by simp [ce, KOp.cc]) fun i p q => by simp [ce, KOp.cc]

theorem star_Hr : star (P.Hr h) = P.Hr h := by
  rw [Hr, star_add, star_add, star_neg, star_mul, P.star_ca, P.star_ce, star_Mr, ← P.ca_comm]
  congr 3
  rw [star_sum]
  simp only [star_mul, star_dj, neg_mul_neg]

theorem Gr_mul_Hr : P.Gr h * P.Hr h = 1 := by
  have := congrArg star (P.Hr_mul_Gr h)
  rwa [star_mul, P.star_Gr, P.star_Hr, star_one] at this

end Par

/-! ### The commutator `[∂ⱼ, V]` -/

/-- the kernel `2πi(pⱼ-qⱼ) V̂(p-q)` of `[∂ⱼ, V]` -/
def cV (w : Wt J) (j : Fin 3) : KOp w := dj w j * Mr w (rtV h) - Mr w (rtV h) * dj w j

theorem cV_k (j : Fin 3) (i : J) (p q : E3) :
    ((cV h w j).a i).k p q = 2 * π * I * ((p j : ℂ) - q j) * ft (rtV h) (p - q) := by
  simp only [cV, KOp.sub_k, KOp.mul_k, dj, KOp.dg_D, KOp.dg_k, Mr_D, Mr_k, mul_zero, zero_mul,
    integral_zero]
  ring

theorem kn_cV (j : Fin 3) : KOp.Kn 0 (cV h w j) := by
  refine ⟨fun i p => by simp [cV], fun N => ?_⟩
  obtain ⟨C, hC, h1⟩ := ft_decay (rtV h) (N + 1)
  refine ⟨2 * π * C, by positivity, fun i p q => ?_⟩
  change (1 + ‖p - q‖) ^ N * ‖((cV h w j).a i).k p q‖ ≤ _
  rw [zpow_zero, mul_one, cV_k, norm_mul, norm_mul]
  have e1 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos pi_pos]
  have e2 : ‖((p j : ℂ) - q j)‖ ≤ 1 + ‖p - q‖ := by
    have := norm_coord_le (p - q) j
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  rw [e1]
  calc (1 + ‖p - q‖) ^ N * (2 * π * ‖((p j : ℂ) - q j)‖ * ‖ft (rtV h) (p - q)‖)
      ≤ (1 + ‖p - q‖) ^ N * (2 * π * (1 + ‖p - q‖) * ‖ft (rtV h) (p - q)‖) := by gcongr
    _ = 2 * π * ((1 + ‖p - q‖) ^ (N + 1) * ‖ft (rtV h) (p - q)‖) := by ring
    _ ≤ _ := by have := h1 (p - q); gcongr

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

theorem comm_dj_Hr (j : Fin 3) :
    P.Hr h * dj w j - dj w j * P.Hr h = -(P.ca * cV h w j) := by
  have h1 : (∑ k, dj w k * dj w k) * dj w j = dj w j * ∑ k, dj w k * dj w k :=
    isD_sum_dj.comm (isD_dj j)
  have h2 : P.ce * dj w j = dj w j * P.ce := P.ce_comm _
  have h3 : dj w j * (P.ca * Mr w (rtV h)) = P.ca * (dj w j * Mr w (rtV h)) := by
    rw [← mul_assoc, ← P.ca_comm, mul_assoc]
  simp only [Hr, cV, add_mul, mul_add, neg_mul, mul_neg, h1, h2, h3, mul_sub, mul_assoc]
  abel

/-- `[∂ⱼ, G] = -α G [∂ⱼ,V] G` -/
theorem comm_dj_Gr (j : Fin 3) : dj w j * P.Gr h - P.Gr h * dj w j
    = -(P.ca * (P.Gr h * cV h w j * P.Gr h)) := by
  have h1 : dj w j * P.Gr h - P.Gr h * dj w j
      = P.Gr h * (P.Hr h * dj w j - dj w j * P.Hr h) * P.Gr h := by
    rw [mul_sub, sub_mul, ← mul_assoc, P.Gr_mul_Hr, one_mul, mul_assoc (P.Gr h),
      mul_assoc (dj w j), P.Hr_mul_Gr, mul_one]
  rw [h1, P.comm_dj_Hr, mul_neg, neg_mul, ← mul_assoc, ← P.ca_comm]
  simp only [mul_assoc]

/-- the commutator has order `-2`, one less than its two terms -/
theorem W_comm (j : Fin 3) : KOp.W (-2) (dj w j * P.Gr h - P.Gr h * dj w j) := by
  rw [P.comm_dj_Gr]
  exact ((P.W_ca.mul_Kn (((P.W_Gr h).mul_Kn (kn_cV h j)).mul_W (P.W_Gr h))).toW.mono
    (by norm_num)).neg

end Par

end

end BeatLieb.V2
