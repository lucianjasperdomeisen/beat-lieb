module

public import BeatLieb.V2.Res
public import BeatLieb.Nd.Ring
public import BeatLieb.Nd.Ops

/-!
# The resolvent of a matrix potential in momentum space

`G = (-Δ + αV + e)⁻¹` has the entries `(δ_ab g₀, Γ_ab)` with
`Γ_ab(p,q) = -α g₀(p) g₀(q) (V̂_ab(p-q) - α K_ab(p,q))`, `K_ab(p,q) = ⟪V e_p e_a, G (V e_q e_b)⟫`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory FourierTransform SchwartzMap Real Filter Topology
open scoped ComplexConjugate ENNReal
open Complex (I)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ}

theorem ft_congr {f g : E3 → ℂ} (hf : BeatLieb.RT f) (hg : BeatLieb.RT g) (hfg : f = g) :
    ft hf = ft hg := by subst hfg; rfl

theorem ex_congr {f g : E3 → ℂ} (hf : BeatLieb.RT f) (hg : BeatLieb.RT g) (hfg : f = g) :
    ex hf = ex hg := by subst hfg; rfl

theorem rtV {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ) : RT (VV φ) := h.rtV

variable {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

/-! ### Fourier transforms of the entries -/

/-- `φ̂_ab` -/
def fF (a b : Fin ν) (p : E3) : ℂ := ft (h.rt a b) p

theorem fF_symm (a b : Fin ν) : fF h a b = fF h b a := ft_congr _ _ (h.symm a b)

theorem conj_fF (a b : Fin ν) (p q : E3) : conj (fF h a b (q - p)) = fF h a b (p - q) :=
  conj_ft_sub _ p q

theorem fF_decay (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b p, (1 + ‖p‖) ^ N * ‖fF h a b p‖ ≤ C := by
  have h1 := fun a b => ft_decay (h.rt a b) N
  choose C hC hb using h1
  refine ⟨∑ a, ∑ b, C a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC a b,
    fun a b p => (hb a b p).trans ?_⟩
  refine (Finset.single_le_sum (f := C a) (fun b _ => hC a b) (Finset.mem_univ b)).trans ?_
  exact Finset.single_le_sum (f := fun a => ∑ b, C a b)
    (fun a _ => Finset.sum_nonneg fun b _ => hC a b) (Finset.mem_univ a)

/-- `φ(x) e^{2πi⟨p,x⟩}` applied to the unit vector `b` -/
def exV (b : Fin ν) (p : E3) : H ν := hv fun a => ex (h.rt a b) p

theorem exV_apply (a b : Fin ν) (p : E3) : exV h b p a = ex (h.rt a b) p := rfl

/-- `∑_ab ‖φ_ab‖₂` -/
def sN : ℝ := ∑ a, ∑ b, ‖em (sch (h.rt a b))‖

theorem sN_nonneg : 0 ≤ sN h := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_exV_le (b : Fin ν) (p : E3) : ‖exV h b p‖ ≤ sN h := by
  refine (norm_le_sum _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_ex_le (h.rt a b) p).trans ?_
  exact Finset.single_le_sum (f := fun b => ‖em (sch (h.rt a b))‖) (fun b _ => norm_nonneg _)
    (Finset.mem_univ b)

theorem continuous_exV (b : Fin ν) : Continuous (exV h b) := by
  have h1 : exV h b = fun p => ∑ a, so a (ex (h.rt a b) p) := by
    funext p; exact (sum_so (exV h b p)).symm
  rw [h1]
  exact continuous_finsetSum _ fun a _ =>
    (so (ν := ν) (K := L2) a).continuous.comp (continuous_ex (h.rt a b))

/-- `Fo ((φ y)_a)(p) = ⟪φ e_p e_a, y⟫` -/
theorem Fo_mF_rep (y : H ν) (a : Fin ν) :
    Fo (mF φ y a) =ᵐ[volume] fun p => ⟪exV h a p, y⟫ := by
  have h1 : Fo (mF φ y a) = ∑ b, Fo (mulOp (φ a b) (y b)) := by
    rw [mF, mat_apply, map_sum]
  rw [h1]
  have h2 : ∀ᵐ p ∂(volume : Measure E3), ∀ b, Fo (mulOp (φ a b) (y b)) p = ⟪ex (h.rt a b) p, y b⟫ :=
    ae_all_iff.mpr fun b => Fo_mulOp_rep (h.rt a b) (y b)
  filter_upwards [h2, Lp.coeFn_fun_finsetSum Finset.univ fun b => Fo (mulOp (φ a b) (y b))]
    with p h3 h4
  rw [h4, inner_co]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h3 b, exV_apply, ex_congr _ _ (h.symm a b)]

/-! ### The kernels -/

/-- `K_ab(p,q) = ⟪V e_p e_a, G (V e_q e_b)⟫` -/
def Kk (α e : ℝ) (a b : Fin ν) (p q : E3) : ℂ :=
  ⟪exV (rtV h) a p, h.op.G α e (exV (rtV h) b q)⟫

/-- `V̂_ab(p-q) - α K_ab(p,q)` -/
def Mk (α e : ℝ) (a b : Fin ν) (p q : E3) : ℂ := fF (rtV h) a b (p - q) - α * Kk h α e a b p q

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

theorem G_apply (u : H ν) :
    h.op.G α e u = dia (G0op e) (u - (α : ℂ) • mF (VV φ) (h.op.G α e u)) := by
  have h1 := h.op.G_eq hα he
  have h2 : h.op.V = mF (VV φ) := h.mF_VV
  rw [h2] at h1
  conv_lhs => rw [h1]
  rw [sub_ap, smul_ap, map_sub, map_smul]
  rfl

/-- the resolvent equation in momentum space -/
theorem Fo_G (u : H ν) (a : Fin ν) : Fo (h.op.G α e u a) =ᵐ[volume]
    fun p => gs e p * (Fo (u a) p - α * ⟪exV (rtV h) a p, h.op.G α e u⟫) := by
  have h1 : Fo (h.op.G α e u a)
      = mulOp (gs e) (Fo (u a) - (α : ℂ) • Fo (mF (VV φ) (h.op.G α e u) a)) := by
    conv_lhs => rw [G_apply h hα he, dia_apply, sub_co, smul_co]
    change Fo (Fi (mulOp (gs e) (Fo _))) = _
    rw [Fo_Fi_apply, map_sub, map_smul]
  rw [h1]
  filter_upwards [coeFn_mulOp (BC_gs he) (Fo (u a) - (α : ℂ) • Fo (mF (VV φ) (h.op.G α e u) a)),
    Lp.coeFn_sub (Fo (u a)) ((α : ℂ) • Fo (mF (VV φ) (h.op.G α e u) a)),
    Lp.coeFn_smul (α : ℂ) (Fo (mF (VV φ) (h.op.G α e u) a)),
    Fo_mF_rep (rtV h) (h.op.G α e u) a] with p h2 h3 h4 h5
  rw [h2, h3, Pi.sub_apply, h4, Pi.smul_apply, h5, smul_eq_mul]

theorem Fo_G_ex (a b : Fin ν) (q : E3) : Fo (h.op.G α e (exV (rtV h) b q) a) =ᵐ[volume]
    fun p => gs e p * Mk h α e a b p q := by
  filter_upwards [Fo_G h hα he (exV (rtV h) b q) a, Fo_ex ((rtV h).rt a b) q] with p h1 h2
  rw [h1, exV_apply, h2]; rfl

/-- `K = V̂ ∗ g₀ (V̂ - αK)` -/
theorem Kk_eq (a b : Fin ν) (p q : E3) :
    Kk h α e a b p q = ∑ c, ∫ r, fF (rtV h) a c (p - r) * (gs e r * Mk h α e c b r q) := by
  rw [Kk, inner_co]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← inner_Fo, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [Fo_ex ((rtV h).rt c a) p, Fo_G_ex h hα he c b q] with r h1 h2
  rw [exV_apply, h1, h2, fF_symm (rtV h) a c, ← conj_fF]; rfl

theorem conj_Kk (a b : Fin ν) (p q : E3) : conj (Kk h α e a b q p) = Kk h α e b a p q := by
  rw [Kk, Kk, inner_conj_symm]
  conv_lhs => rw [← h.op.star_G hα he]
  exact inner_star_left _ _ _

theorem conj_Mk (a b : Fin ν) (p q : E3) : conj (Mk h α e a b q p) = Mk h α e b a p q := by
  rw [Mk, Mk, map_sub, map_mul, conj_fF, conj_Kk h hα he, Complex.conj_ofReal, fF_symm (rtV h) a b]

theorem norm_Kk_le (a b : Fin ν) (p q : E3) :
    ‖Kk h α e a b p q‖ ≤ sN (rtV h) * (1 / e * sN (rtV h)) := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := norm_exV_le (rtV h) a p
  have h2 := norm_exV_le (rtV h) b q
  have h3 := h.op.norm_G_le hα he
  have h4 := (h.op.G α e).le_opNorm (exV (rtV h) b q)
  have h5 : ‖h.op.G α e (exV (rtV h) b q)‖ ≤ 1 / e * sN (rtV h) :=
    h4.trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
  exact mul_le_mul h1 h5 (norm_nonneg _) (sN_nonneg _)

end

theorem continuous_fF (a b : Fin ν) : Continuous (fF h a b) := continuous_ft (h.rt a b)

theorem continuous_Kk (α e : ℝ) (a b : Fin ν) : Continuous fun z : E3 × E3 => Kk h α e a b z.1 z.2 :=
  ((continuous_exV (rtV h) a).comp continuous_fst).inner
    ((h.op.G α e).continuous.comp ((continuous_exV (rtV h) b).comp continuous_snd))

theorem continuous_Mk (α e : ℝ) (a b : Fin ν) : Continuous fun z : E3 × E3 => Mk h α e a b z.1 z.2 :=
  ((continuous_fF (rtV h) a b).comp (continuous_fst.sub continuous_snd)).sub
    (continuous_const.mul (continuous_Kk h α e a b))

/-! ### Parameters -/

variable {J : Type} {w : Wt J}

/-- admissible parameters: `0 ≤ α ≤ A` and `e ≍ ℓ²` -/
structure Par (w : Wt J) (α e : J → ℝ) : Prop extends V2.Par w α e

namespace Par
variable {α e : J → ℝ} (P : Par w α e)
include P

/-- **`K` decays rapidly in `p - q`.** Each step gains a factor `1+|p|` from `g₀`, and by symmetry a
factor `1+|q|`. -/
theorem Kk_decay (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b i p q, (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) a b p q‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨c, hc, h1⟩ := P.pos_le
    have h0 := sN_nonneg (rtV h)
    refine ⟨sN (rtV h) * (1 / c * sN (rtV h)), by positivity, fun a b i p q => ?_⟩
    rw [pow_zero, one_mul]
    refine (norm_Kk_le h (P.nn i) (P.pos i) a b p q).trans ?_
    have := h1 i
    gcongr
  | succ n ih =>
    obtain ⟨C, hC, h1⟩ := ih
    obtain ⟨A, hA, hA'⟩ := P.le
    obtain ⟨D, hD, h2⟩ := fF_decay (rtV h) (n + 5)
    obtain ⟨D', hD', h3⟩ := fF_decay (rtV h) n
    obtain ⟨B, hB, h4⟩ := P.gs_le
    have h5 : ∀ a b i r q, (1 + ‖r - q‖) ^ n * ‖Mk h (α i) (e i) a b r q‖ ≤ D' + A * C :=
      fun a b i r q => by
      have e1 : ‖Mk h (α i) (e i) a b r q‖
          ≤ ‖fF (rtV h) a b (r - q)‖ + A * ‖Kk h (α i) (e i) a b r q‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nn i)]
        have := hA' i
        gcongr
      calc _ ≤ (1 + ‖r - q‖) ^ n
            * (‖fF (rtV h) a b (r - q)‖ + A * ‖Kk h (α i) (e i) a b r q‖) := by gcongr
        _ = (1 + ‖r - q‖) ^ n * ‖fF (rtV h) a b (r - q)‖
            + A * ((1 + ‖r - q‖) ^ n * ‖Kk h (α i) (e i) a b r q‖) := by ring
        _ ≤ _ := add_le_add (h3 _ _ _) (mul_le_mul_of_nonneg_left (h1 a b i r q) hA)
    have key : ∀ a b i p q, (1 + ‖p‖) * (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) a b p q‖
        ≤ ν * (D * B * (D' + A * C) * I4) := fun a b i p q => by
      have hpos : 0 < (1 + ‖p‖) * (1 + ‖p - q‖) ^ n := by positivity
      have e1 : ∀ c r, ‖fF (rtV h) a c (p - r) * (gs (e i) r * Mk h (α i) (e i) c b r q)‖
          ≤ ((1 + ‖p‖) * (1 + ‖p - q‖) ^ n)⁻¹ * (D * B * (D' + A * C)) * br (r - p) := fun c r => by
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
              * (‖fF (rtV h) a c (p - r)‖ * (‖gs (e i) r‖ * ‖Mk h (α i) (e i) c b r q‖))
              * (1 + ‖p - r‖) ^ 4
            ≤ ((1 + ‖p - r‖) * (1 + ‖r‖)) * ((1 + ‖p - r‖) ^ n * (1 + ‖r - q‖) ^ n)
              * (‖fF (rtV h) a c (p - r)‖ * (‖gs (e i) r‖ * ‖Mk h (α i) (e i) c b r q‖))
              * (1 + ‖p - r‖) ^ 4 := by gcongr
          _ = ((1 + ‖p - r‖) ^ (n + 5) * ‖fF (rtV h) a c (p - r)‖) * ((1 + ‖r‖) * ‖gs (e i) r‖)
              * ((1 + ‖r - q‖) ^ n * ‖Mk h (α i) (e i) c b r q‖) := by ring
          _ ≤ D * B * (D' + A * C) := by
              have := h2 a c (p - r); have := h4 i r; have := h5 c b i r q
              gcongr
      have e2 : ∀ c, ‖∫ r, fF (rtV h) a c (p - r) * (gs (e i) r * Mk h (α i) (e i) c b r q)‖
          ≤ ((1 + ‖p‖) * (1 + ‖p - q‖) ^ n)⁻¹ * ((D * B * (D' + A * C)) * I4) := fun c => by
        have := norm_integral_le_of_norm_le ((integrable_br_sub p).const_mul _)
          (Eventually.of_forall (e1 c))
        rwa [integral_const_mul, integral_br_sub, mul_assoc] at this
      have e3 : ‖Kk h (α i) (e i) a b p q‖
          ≤ ((1 + ‖p‖) * (1 + ‖p - q‖) ^ n)⁻¹ * (ν * (D * B * (D' + A * C) * I4)) := by
        rw [Kk_eq h (P.nn i) (P.pos i)]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => e2 c).trans (le_of_eq ?_)
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rwa [le_inv_mul_iff₀ hpos] at e3
    refine ⟨2 * (ν * (D * B * (D' + A * C) * I4)), by have := I4_nonneg; positivity,
      fun a b i p q => ?_⟩
    have e1 := key a b i p q
    have e2 := key b a i q p
    have e3 : ‖Kk h (α i) (e i) b a q p‖ = ‖Kk h (α i) (e i) a b p q‖ := by
      rw [← conj_Kk h (P.nn i) (P.pos i) b a p q, RCLike.norm_conj]
    rw [e3, norm_sub_rev q p] at e2
    have e4 : 1 + ‖p - q‖ ≤ (1 + ‖p‖) + (1 + ‖q‖) := by linarith [norm_sub_le p q]
    calc (1 + ‖p - q‖) ^ (n + 1) * ‖Kk h (α i) (e i) a b p q‖
        = (1 + ‖p - q‖) * ((1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) a b p q‖) := by ring
      _ ≤ ((1 + ‖p‖) + (1 + ‖q‖)) * ((1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) a b p q‖) := by gcongr
      _ = (1 + ‖p‖) * (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) a b p q‖
          + (1 + ‖q‖) * (1 + ‖p - q‖) ^ n * ‖Kk h (α i) (e i) a b p q‖ := by ring
      _ ≤ _ := by linarith

theorem ok_Mk (a b : Fin ν) : w.OK 0 fun i => Mk h (α i) (e i) a b := by
  intro N
  obtain ⟨A, hA, hA'⟩ := P.le
  obtain ⟨C, hC, h1⟩ := P.Kk_decay h N
  obtain ⟨D, hD, h2⟩ := fF_decay (rtV h) N
  refine ⟨D + A * C, by positivity, fun i p q => ?_⟩
  rw [zpow_zero, mul_one]
  have e1 : ‖Mk h (α i) (e i) a b p q‖
      ≤ ‖fF (rtV h) a b (p - q)‖ + A * ‖Kk h (α i) (e i) a b p q‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nn i)]
    have := hA' i
    gcongr
  calc _ ≤ (1 + ‖p - q‖) ^ N
        * (‖fF (rtV h) a b (p - q)‖ + A * ‖Kk h (α i) (e i) a b p q‖) := by gcongr
    _ = (1 + ‖p - q‖) ^ N * ‖fF (rtV h) a b (p - q)‖
        + A * ((1 + ‖p - q‖) ^ N * ‖Kk h (α i) (e i) a b p q‖) := by ring
    _ ≤ _ := add_le_add (h2 _ _ _) (mul_le_mul_of_nonneg_left (h1 a b i p q) hA)

end Par

/-! ### The elements of the ring -/

/-- multiplication by the matrix `φ`: the kernels `φ̂_ab(p-q)` -/
def Mr (w : Wt J) : KOp ν w := Matrix.of fun a b => V2.Mr w (h.rt a b)

theorem Mr_co (a b : Fin ν) : Mr h w a b = V2.Mr w (h.rt a b) := rfl

theorem kn_Mr : KOp.Kn 0 (Mr h w) := fun a b => V2.kn_Mr (h.rt a b)

theorem Mr_congr {f g : E3 → ℂ} (hf : BeatLieb.RT f) (hg : BeatLieb.RT g) (hfg : f = g) :
    V2.Mr w hf = V2.Mr w hg := by subst hfg; rfl

theorem star_Mr : star (Mr h w) = Mr h w := Matrix.ext fun a b => by
  rw [KOp.star_co, Mr_co, V2.star_Mr, Mr_co]; exact Mr_congr _ _ (h.symm b a)

/-- `φ · φ = V` in the ring -/
theorem Mr_mul : Mr h w * Mr h w = Mr (rtV h) w := Matrix.ext fun a b => by
  rw [Matrix.mul_apply]
  refine V2.KOp.ext' (fun i p => ?_) fun i p q => ?_
  · rw [sum_D]
    simp only [Mr_co, V2.KOp.mul_D, V2.Mr_D, mul_zero, Finset.sum_const_zero]
  · rw [sum_k]
    simp only [Mr_co, V2.KOp.mul_k, V2.Mr_D, V2.Mr_k, zero_mul, mul_zero, zero_add]
    have h1 : ∀ c, ∫ r, ft (h.rt a c) (p - r) * ft (h.rt c b) (r - q)
        = ∫ x, conj (chi (p - q) x) * (φ a c x * φ c b x) := fun c => by
      have h2 : ∫ r, ft (h.rt a c) (p - r) * ft (h.rt c b) (r - q)
          = ⟪ex (h.rt a c) p, ex (h.rt c b) q⟫ := by
        rw [← inner_Fo, inner_L2]
        refine integral_congr_ae ?_
        filter_upwards [Fo_ex (h.rt a c) p, Fo_ex (h.rt c b) q] with r h1 h2
        rw [h1, h2, conj_ft_sub]
      rw [h2, inner_L2]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_ex (h.rt a c) p, coeFn_ex (h.rt c b) q] with x h1 h2
      rw [h1, h2, map_mul, h.real]
      have : conj (chi (p - q) x) = conj (chi p x) * chi q x := by
        simp only [chi, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          ← Complex.exp_add]
        congr 1
        rw [inner_sub_left]; push_cast; ring
      rw [this]; ring
    simp only [h1]
    rw [ft_eq, ← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [VV, Finset.mul_sum]
    · intro c _
      have h3 : SC fun x => φ a c x * φ c b x := (h.sc a c).mul (h.sc c b)
      have h4 : Integrable (fun x => φ a c x * φ c b x) (volume : Measure E3) :=
        h3.smooth.continuous.integrable_of_hasCompactSupport h3.supp
      refine h4.bdd_mul (c := 1) ((BC_chi (p - q)).star'.cont.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [RCLike.norm_conj, norm_chi]

/-- `∂ⱼ` -/
def dj (ν : ℕ) (w : Wt J) (j : Fin 3) : KOp ν w := KOp.di (V2.dj w j)

theorem W_dj (j : Fin 3) : KOp.W 1 (dj ν w j) := KOp.W.di (V2.W_dj j)

theorem dj_comm (i j : Fin 3) : dj ν w i * dj ν w j = dj ν w j * dj ν w i := by
  rw [dj, dj, KOp.di_mul, KOp.di_mul, (isD_dj i).comm (isD_dj j)]

theorem star_dj (j : Fin 3) : star (dj ν w j) = -dj ν w j := by
  rw [dj, KOp.star_di, V2.star_dj, KOp.di_neg]

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

/-- the coupling as a central element -/
def ca (ν : ℕ) : KOp ν w := KOp.di P.toPar.ca
/-- the energy as a central element -/
def ce (ν : ℕ) : KOp ν w := KOp.di P.toPar.ce

theorem ca_comm (A : KOp ν w) : P.ca ν * A = A * P.ca ν := KOp.cc_comm A
theorem ce_comm (A : KOp ν w) : P.ce ν * A = A * P.ce ν := KOp.cc_comm A

theorem W_ca : KOp.W 0 (P.ca ν) := KOp.W.di P.toPar.W_ca
theorem W_ce : KOp.W 2 (P.ce ν) := KOp.W.di P.toPar.W_ce

/-- the entries of the resolvent, at one parameter -/
def rg (α e : ℝ) : RKm ν := fun a b =>
  ⟨fun p => if a = b then gs e p else 0, fun p q => -α * (gs e p * Mk h α e a b p q * gs e q)⟩

include P in
theorem ok_rg (a b : Fin ν) : w.OK (-4) fun i => (rg h (α i) (e i) a b).k := by
  have h1 := ((P.ok_Mk h a b).Dmul P.od_gs).mulD P.od_gs
  have h2 := V2.KOp.OK_smul (-1) (h1.mono (t := -4) (by norm_num))
  have h3 : w.OK (0 + -4) fun i p q => ((α i : ℝ) : ℂ)
      * (-1 * (gs (e i) p * Mk h (α i) (e i) a b p q * gs (e i) q)) := h2.Dmul P.od_α
  have h4 : (fun i => (rg h (α i) (e i) a b).k) = fun i p q => ((α i : ℝ) : ℂ)
      * (-1 * (gs (e i) p * Mk h (α i) (e i) a b p q * gs (e i) q)) := by
    funext i p q; simp only [rg]; ring
  rw [h4]; exact h3

include P in
theorem od_rg (a b : Fin ν) : w.OD (-2) fun i => (rg h (α i) (e i) a b).D := by
  by_cases hab : a = b
  · simpa only [rg, ite_eq_left hab] using P.od_gs
  · simpa only [rg, ite_eq_right hab] using Wt.OD.zero (-2)

/-- **the resolvent** -/
def Gr : KOp ν w := Matrix.of fun a b =>
  ⟨fun i => rg h (α i) (e i) a b, fun i => by
      have h1 := (BC_gs (P.pos i)).cont.stronglyMeasurable
      by_cases hab : a = b
      · simpa only [rg, ite_eq_left hab] using h1
      · simpa only [rg, ite_eq_right hab] using stronglyMeasurable_const, fun i => by
      have h1 := (BC_gs (P.pos i)).cont
      exact (continuous_const.mul (((h1.comp continuous_fst).mul (continuous_Mk h _ _ a b)).mul
        (h1.comp continuous_snd))).stronglyMeasurable,
    -2, P.od_rg h a b, (P.ok_rg h a b).mono (by norm_num)⟩

theorem Gr_a (i : J) : KOp.at (P.Gr h) i = rg h (α i) (e i) := rfl
theorem Gr_D (a b : Fin ν) (i : J) (p : E3) :
    ((P.Gr h a b).a i).D p = if a = b then gs (e i) p else 0 := rfl
theorem Gr_k (a b : Fin ν) (i : J) (p q : E3) : ((P.Gr h a b).a i).k p q
    = -(α i) * (gs (e i) p * Mk h (α i) (e i) a b p q * gs (e i) q) := rfl

theorem W_Gr : KOp.W (-2) (P.Gr h) := fun a b => ⟨P.od_rg h a b, P.ok_rg h a b⟩

theorem star_Gr : star (P.Gr h) = P.Gr h :=
  KOp.ext' (fun a b i p => by
    rw [KOp.star_co, V2.KOp.star_D, Gr_D, Gr_D]
    rcases eq_or_ne a b with rfl | hab
    · rw [ite_eq_left rfl, gs_conj]
    · rw [ite_eq_right hab, ite_eq_right hab.symm, map_zero]) fun a b i p q => by
    rw [KOp.star_co, V2.KOp.star_k, Gr_k, Gr_k, map_mul, map_mul, map_mul, map_neg,
      Complex.conj_ofReal, gs_conj, gs_conj, conj_Mk h (P.nn i) (P.pos i)]
    ring

/-- `-Δ + αV + e` -/
def Hr : KOp ν w := -∑ j, dj ν w j * dj ν w j + P.ca ν * Mr (rtV h) w + P.ce ν

theorem sum_dj : ∑ j, dj ν w j * dj ν w j = KOp.di (∑ j, V2.dj w j * V2.dj w j) := by
  rw [← KOp.di_sum]
  exact Finset.sum_congr rfl fun j _ => KOp.di_mul _ _

/-- the scalar part of `Hr` -/
theorem Hr_co (a b : Fin ν) : P.Hr h a b
    = (if a = b then -∑ j, V2.dj w j * V2.dj w j else 0)
      + P.toPar.ca * V2.Mr w ((rtV h).rt a b) + if a = b then P.toPar.ce else 0 := by
  rw [Hr, sum_dj, KOp.di_neg, Matrix.add_apply, Matrix.add_apply, ca, KOp.di_mul_co, ce, KOp.di_co,
    KOp.di_co]
  rfl

theorem Hr_D (a b : Fin ν) (i : J) (p : E3) :
    ((P.Hr h a b).a i).D p = if a = b then (((2 * π * ‖p‖) ^ 2 + e i : ℝ) : ℂ) else 0 := by
  rw [Hr_co, V2.KOp.add_D, V2.KOp.add_D, V2.KOp.mul_D, V2.Mr_D, mul_zero, add_zero]
  split_ifs
  · rw [V2.KOp.neg_D, V2.Par.sum_dj_D]
    simp [V2.Par.ce, V2.KOp.cc]
  · simp

theorem Hr_k (a b : Fin ν) (i : J) (p q : E3) :
    ((P.Hr h a b).a i).k p q = α i * fF (rtV h) a b (p - q) := by
  rw [Hr_co, V2.KOp.add_k, V2.KOp.add_k, V2.Par.ca, V2.KOp.cc_mul_k]
  split_ifs
  · rw [V2.KOp.neg_k, V2.Par.isD_sum_dj i p q]
    simp [V2.Par.ce, V2.KOp.cc, fF]
  · simp [fF]

theorem Hr_mul_Gr : P.Hr h * P.Gr h = 1 := by
  have hg : ∀ i p, (((2 * π * ‖p‖) ^ 2 + e i : ℝ) : ℂ) * gs (e i) p = 1 := fun i p => by
    rw [mul_comm]; exact gs_mul (P.pos i) p
  refine KOp.ext' (fun a b i p => ?_) fun a b i p q => ?_
  · rw [Matrix.mul_apply, sum_D, Finset.sum_eq_single a, Matrix.one_apply]
    · rw [V2.KOp.mul_D, Hr_D, Gr_D, ite_eq_left rfl]
      split_ifs
      · rw [hg]; rfl
      · rw [mul_zero]; rfl
    · intro c _ hc; rw [V2.KOp.mul_D, Hr_D, ite_eq_right (Ne.symm hc), zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  · have e0 : (((1 : KOp ν w) a b).a i).k p q = 0 := by
      rw [Matrix.one_apply]; split_ifs <;> rfl
    rw [e0, Matrix.mul_apply, sum_k]
    simp only [V2.KOp.mul_k]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∑ c, ((P.Hr h a c).a i).D p * ((P.Gr h c b).a i).k p q
        = (((2 * π * ‖p‖) ^ 2 + e i : ℝ) : ℂ)
          * (-(α i) * (gs (e i) p * Mk h (α i) (e i) a b p q * gs (e i) q)) := by
      rw [Finset.sum_eq_single a]
      · rw [Hr_D, ite_eq_left rfl, Gr_k]
      · intro c _ hc; rw [Hr_D, ite_eq_right (Ne.symm hc), zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    have e2 : ∑ c, ((P.Hr h a c).a i).k p q * ((P.Gr h c b).a i).D q
        = α i * fF (rtV h) a b (p - q) * gs (e i) q := by
      rw [Finset.sum_eq_single b]
      · rw [Hr_k, Gr_D, ite_eq_left rfl]
      · intro c _ hc; rw [Gr_D, ite_eq_right hc, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
    have e3 : ∑ c, ∫ r, ((P.Hr h a c).a i).k p r * ((P.Gr h c b).a i).k r q
        = -(α i) * α i * gs (e i) q * Kk h (α i) (e i) a b p q := by
      rw [Kk_eq h (P.nn i) (P.pos i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [Hr_k, Gr_k]; ring
    rw [e1, e2, e3, Mk]
    linear_combination (-(α i : ℂ) * (fF (rtV h) a b (p - q) - α i * Kk h (α i) (e i) a b p q)
      * gs (e i) q) * hg i p

theorem star_ca : star (P.ca ν) = P.ca ν := by rw [ca, KOp.star_di, V2.Par.star_ca]

theorem star_ce : star (P.ce ν) = P.ce ν := by rw [ce, KOp.star_di, V2.Par.star_ce]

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

/-- the kernels `2πi(pⱼ-qⱼ) V̂_ab(p-q)` of `[∂ⱼ, V]` -/
def cV (w : Wt J) (j : Fin 3) : KOp ν w := dj ν w j * Mr (rtV h) w - Mr (rtV h) w * dj ν w j

theorem kn_cV (j : Fin 3) : KOp.Kn 0 (cV h w j) := by
  intro a b
  have e0 : cV h w j a b = V2.dj w j * V2.Mr w ((rtV h).rt a b) - V2.Mr w ((rtV h).rt a b) * V2.dj w j := by
    rw [cV, Matrix.sub_apply, dj, KOp.di_mul_co, KOp.mul_di_co]; rfl
  have e1 : ∀ i p q, ((cV h w j a b).a i).k p q
      = 2 * π * I * ((p j : ℂ) - q j) * fF (rtV h) a b (p - q) := fun i p q => by
    rw [e0]
    simp only [V2.KOp.sub_k, V2.KOp.mul_k, V2.dj, V2.KOp.dg_D, V2.KOp.dg_k, V2.Mr_D, V2.Mr_k,
      mul_zero, zero_mul, integral_zero, fF]
    ring
  refine ⟨fun i p => by rw [e0]; simp, fun N => ?_⟩
  obtain ⟨C, hC, h1⟩ := fF_decay (rtV h) (N + 1)
  refine ⟨2 * π * C, by positivity, fun i p q => ?_⟩
  change (1 + ‖p - q‖) ^ N * ‖((cV h w j a b).a i).k p q‖ ≤ _
  rw [zpow_zero, mul_one, e1, norm_mul, norm_mul]
  have e2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos pi_pos]
  have e3 : ‖((p j : ℂ) - q j)‖ ≤ 1 + ‖p - q‖ := by
    have := norm_coord_le (p - q) j
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  rw [e2]
  calc (1 + ‖p - q‖) ^ N * (2 * π * ‖((p j : ℂ) - q j)‖ * ‖fF (rtV h) a b (p - q)‖)
      ≤ (1 + ‖p - q‖) ^ N * (2 * π * (1 + ‖p - q‖) * ‖fF (rtV h) a b (p - q)‖) := by gcongr
    _ = 2 * π * ((1 + ‖p - q‖) ^ (N + 1) * ‖fF (rtV h) a b (p - q)‖) := by ring
    _ ≤ _ := by have := h1 a b (p - q); gcongr

namespace Par
variable {α e : J → ℝ} (P : Par w α e)

theorem comm_dj_Hr (j : Fin 3) :
    P.Hr h * dj ν w j - dj ν w j * P.Hr h = -(P.ca ν * cV h w j) := by
  have h1 : (∑ k, dj ν w k * dj ν w k) * dj ν w j = dj ν w j * ∑ k, dj ν w k * dj ν w k := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, dj_comm k j, ← mul_assoc, dj_comm k j, mul_assoc]
  have h2 : P.ce ν * dj ν w j = dj ν w j * P.ce ν := P.ce_comm _
  have h3 : dj ν w j * (P.ca ν * Mr (rtV h) w) = P.ca ν * (dj ν w j * Mr (rtV h) w) := by
    rw [← mul_assoc, ← P.ca_comm, mul_assoc]
  simp only [Hr, cV, add_mul, mul_add, neg_mul, mul_neg, h1, h2, h3, mul_sub, mul_assoc]
  abel

/-- `[∂ⱼ, G] = -α G [∂ⱼ,V] G` -/
theorem comm_dj_Gr (j : Fin 3) : dj ν w j * P.Gr h - P.Gr h * dj ν w j
    = -(P.ca ν * (P.Gr h * cV h w j * P.Gr h)) := by
  have h1 : dj ν w j * P.Gr h - P.Gr h * dj ν w j
      = P.Gr h * (P.Hr h * dj ν w j - dj ν w j * P.Hr h) * P.Gr h := by
    rw [mul_sub, sub_mul, ← mul_assoc, P.Gr_mul_Hr, one_mul, mul_assoc (P.Gr h),
      mul_assoc (dj ν w j), P.Hr_mul_Gr, mul_one]
  rw [h1, P.comm_dj_Hr, mul_neg, neg_mul, ← mul_assoc, ← P.ca_comm]
  simp only [mul_assoc]

/-- the commutator has order `-2`, one less than its two terms -/
theorem W_comm (j : Fin 3) : KOp.W (-2) (dj ν w j * P.Gr h - P.Gr h * dj ν w j) := by
  rw [P.comm_dj_Gr]
  exact ((P.W_ca.mul_Kn (((P.W_Gr h).mul_Kn (kn_cV h j)).mul_W (P.W_Gr h))).toW.mono
    (by norm_num)).neg

end Par

end

end BeatLieb.V2.Nd
