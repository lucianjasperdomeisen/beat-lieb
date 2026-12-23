module

public import BeatLieb.V2.Gram
public import BeatLieb.Kernel
public import BeatLieb.EnergyInst

/-!
# The link to the operators

`f α e = ∑ⱼ ‖[∂ⱼ, G]‖²` was defined with operators on `L²`. Here it is computed from the kernel of `G`
in momentum space: `T(2; {0,1}) - T(2; {0,0}) = (E/2) f`.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {φ : E3 → ℂ} (h : RT φ)

theorem dj_k (j : Fin 3) (i : Unit) (p q : E3) : ((dj w1 j).a i).k p q = 0 := rfl
theorem dj_D (j : Fin 3) (i : Unit) (p : E3) :
    ((dj w1 j).a i).D p = 2 * Real.pi * Complex.I * (p j : ℂ) := rfl

theorem hs_Fo_mul (A : L2 →L[ℂ] L2) : hs (Fo * A) = hs A := by
  unfold hs hsSq
  refine tsum_congr fun i => ?_
  rw [mul_ap, ← ofReal_norm, norm_Fo, ofReal_norm]

theorem hs_mul_Fi (A : L2 →L[ℂ] L2) : hs (A * Fi) = hs A := by
  rw [← hs_star, star_mul, star_Fi, hs_Fo_mul, hs_star]

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (j : Fin 3)
include hα he

omit hα in
/-- `∂ⱼG` in momentum space -/
theorem Fo_L (u : L2) : Fo (h.op.L α e j u) =ᵐ[volume]
    fun p => ds j e p * (Fo u p - α * ⟪ex (rtV h) p, h.op.G α e u⟫) := by
  have h1 : h.op.L α e j u
      = D0op j e (u - (α : ℂ) • mulOp (VV φ) (h.op.G α e u)) := by
    have h2 : h.op.V = mulOp (VV φ) := h.mulOp_VV
    rw [OpData.L, OpData.Gam, h2, mul_ap, sub_ap, one_ap, smul_ap, mul_ap]; rfl
  have h3 : Fo (h.op.L α e j u)
      = mulOp (ds j e) (Fo u - (α : ℂ) • Fo (mulOp (VV φ) (h.op.G α e u))) := by
    rw [h1]
    change Fo (Fi (mulOp (ds j e) (Fo _))) = _
    rw [Fo_Fi_apply, map_sub, map_smul]
  rw [h3]
  filter_upwards [coeFn_mulOp (BC_ds he j) (Fo u - (α : ℂ) • Fo (mulOp (VV φ) (h.op.G α e u))),
    Lp.coeFn_sub (Fo u) ((α : ℂ) • Fo (mulOp (VV φ) (h.op.G α e u))),
    Lp.coeFn_smul (α : ℂ) (Fo (mulOp (VV φ) (h.op.G α e u))),
    Fo_mulOp_rep (rtV h) (h.op.G α e u)] with p h2 h3 h4 h5
  rw [h2, h3, Pi.sub_apply, h4, Pi.smul_apply, h5, smul_eq_mul]

/-- `G∂ⱼ` in momentum space -/
theorem Fo_R (u : L2) : Fo (h.op.R α e j u) =ᵐ[volume]
    fun p => ds j e p * Fo u p - α * gs e p * ⟪ex (rtV h) p, h.op.R α e j u⟫ := by
  set y := D0op j e u with hy
  have h2 : h.op.V = mulOp (VV φ) := h.mulOp_VV
  have h1 : h.op.R α e j u = y - (α : ℂ) • h.op.G α e (mulOp (VV φ) y) := by
    rw [OpData.R, OpData.Gam', h2, mul_ap, sub_ap, one_ap, smul_ap, mul_ap]; rfl
  have h3 : Fo y = mulOp (ds j e) (Fo u) := Fo_Fi_apply _
  have h4 : Fo (h.op.R α e j u)
      = mulOp (ds j e) (Fo u) - (α : ℂ) • Fo (h.op.G α e (mulOp (VV φ) y)) := by
    rw [h1, map_sub, map_smul, h3]
  rw [h4]
  filter_upwards [coeFn_mulOp (BC_ds he j) (Fo u),
    Lp.coeFn_sub (mulOp (ds j e) (Fo u)) ((α : ℂ) • Fo (h.op.G α e (mulOp (VV φ) y))),
    Lp.coeFn_smul (α : ℂ) (Fo (h.op.G α e (mulOp (VV φ) y))),
    Fo_G h hα he (mulOp (VV φ) y), Fo_mulOp_rep (rtV h) y] with p g1 g2 g3 g4 g5
  rw [g2, Pi.sub_apply, g1, g3, Pi.smul_apply, g4, g5, smul_eq_mul, h1, inner_sub_right,
    inner_smul_right]
  ring

/-- the function `q ↦ conj` of the kernel of `[∂ⱼ, G]` -/
def kap (α e : ℝ) (j : Fin 3) (p : E3) : L2 :=
  (-(α : ℂ) * gs e p) • ((-(2 * Real.pi * Complex.I * (p j : ℂ))) • Fo (h.op.G α e (ex (rtV h) p))
    + Fo (h.op.L α e j (ex (rtV h) p)))

theorem Fo_C (u : L2) : Fo ((h.op.L α e j - h.op.R α e j) u) =ᵐ[volume]
    fun p => ⟪kap h α e j p, Fo u⟫ := by
  rw [sub_ap, map_sub]
  filter_upwards [Lp.coeFn_sub (Fo (h.op.L α e j u)) (Fo (h.op.R α e j u)), Fo_L h he j u,
    Fo_R h hα he j u] with p h1 h2 h3
  have h4 : ⟪ex (rtV h) p, h.op.G α e u⟫ = ⟪h.op.G α e (ex (rtV h) p), u⟫ := by
    rw [← inner_star_left, h.op.star_G hα he]
  have h5 : ⟪ex (rtV h) p, h.op.R α e j u⟫ = -⟪h.op.L α e j (ex (rtV h) p), u⟫ := by
    have h6 : star (h.op.L α e j) = -h.op.R α e j := (h.op.resAlg hα he).star_L j
    have h7 := inner_star_right (h.op.L α e j) (ex (rtV h) p) u
    rw [h6] at h7
    change ⟪ex (rtV h) p, -(h.op.R α e j u)⟫ = _ at h7
    rw [inner_neg_right] at h7
    rw [← h7, neg_neg]
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, kap, inner_smul_left, inner_add_left, inner_smul_left,
    inner_Fo, inner_Fo]
  simp only [map_mul, map_neg, Complex.conj_ofReal, gs_conj, Complex.conj_I, ds, map_ofNat]
  ring

/-- the kernel of `[∂ⱼ, G]` in the ring -/
def cG (j : Fin 3) : KOp w1 := dj w1 j * (pt hα he).Gr h - (pt hα he).Gr h * dj w1 j

theorem cG_D (i : Unit) (p : E3) : ((cG h hα he j).a i).D p = 0 := by
  rw [cG, KOp.sub_D, KOp.mul_D, KOp.mul_D, mul_comm, sub_self]

theorem cG_k (i : Unit) (p q : E3) : ((cG h hα he j).a i).k p q
    = 2 * Real.pi * Complex.I * ((p j : ℂ) - q j) * (-α * (gs e p * Mk h α e p q * gs e q)) := by
  rw [cG, KOp.sub_k, KOp.mul_k, KOp.mul_k]
  simp only [dj_k, dj_D, Par.Gr_k, zero_mul, mul_zero, integral_zero, add_zero, zero_add]
  ring

theorem kap_ae (p : E3) : kap h α e j p =ᵐ[volume] fun q => conj (((cG h hα he j).a ()).k p q) := by
  set y := h.op.G α e (ex (rtV h) p) with hy
  set z := h.op.L α e j (ex (rtV h) p) with hz
  filter_upwards [Lp.coeFn_smul (-(α : ℂ) * gs e p)
      ((-(2 * Real.pi * Complex.I * (p j : ℂ))) • Fo y + Fo z),
    Lp.coeFn_add ((-(2 * Real.pi * Complex.I * (p j : ℂ))) • Fo y) (Fo z),
    Lp.coeFn_smul (-(2 * Real.pi * Complex.I * (p j : ℂ))) (Fo y),
    Fo_G_ex h hα he p, Fo_L h he j (ex (rtV h) p), Fo_ex (rtV h) p] with q h1 h2 h3 h4 h5 h6
  rw [kap, h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, cG_k h hα he j]
  have h7 : conj (Mk h α e p q) = Mk h α e q p := conj_Mk h hα he q p
  have h8 : ft (rtV h) (q - p) - α * ⟪ex (rtV h) q, y⟫ = Mk h α e q p := rfl
  rw [h8]
  simp only [smul_eq_mul, map_mul, map_sub, map_neg, Complex.conj_ofReal, gs_conj, Complex.conj_I, ds,
    map_ofNat, h7]
  ring

theorem hs_C : hs (h.op.L α e j - h.op.R α e j)
    = ∫⁻ p, ∫⁻ q, ‖((cG h hα he j).a ()).k p q‖ₑ ^ 2 := by
  have h1 : hs (h.op.L α e j - h.op.R α e j)
      = hs (Fo * (h.op.L α e j - h.op.R α e j) * Fi) := by rw [hs_mul_Fi, hs_Fo_mul]
  rw [h1, hs_kernel (k := kap h α e j)]
  · refine lintegral_congr fun p => ?_
    rw [eNorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [kap_ae h hα he j p] with q hq
    rw [hq, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
  · intro v
    have h2 := Fo_C h hα he j (Fi v)
    rw [Fo_Fi_apply] at h2
    exact h2

theorem isHS_C : IsHS (h.op.L α e j - h.op.R α e j) := by
  have h1 : h.op.L α e j - h.op.R α e j
      = (h.op.G α e * (-(α : ℂ) • 1)) * (mulOp (pd j (VV φ)) * G0op e * h.op.Gam α e) := by
    have h2 := (h.op.resAlg hα he).L_sub_R j
    change h.op.L α e j - h.op.R α e j
      = -(h.op.G α e * ((α : ℂ) • mulOp (pd j (VV φ))) * h.op.G α e) at h2
    have h3 : G0op e * h.op.Gam α e = h.op.G α e := h.op.G0_Gam hα he
    rw [h2, mul_assoc (mulOp _), h3]
    simp only [mul_smul_comm, smul_mul_assoc, one_mul, neg_smul, neg_mul, mul_neg, mul_assoc]
  rw [h1]
  exact ((isHS_phi_G0 he (h.scV.pd j).bc ((h.scV.pd j).memLp 2)).mul_right _).mul_left _

omit hα he j in
theorem toReal_dbl {k : E3 → E3 → ℂ} (hk : StronglyMeasurable fun z : E3 × E3 => k z.1 z.2)
    (hf : ∫⁻ p, ∫⁻ q, ‖k p q‖ₑ ^ 2 ≠ ⊤) :
    (∫⁻ p, ∫⁻ q, ‖k p q‖ₑ ^ 2).toReal = ∫ p, ∫ q, ‖k p q‖ ^ 2 := by
  have hm : Measurable fun z : E3 × E3 => ‖k z.1 z.2‖ₑ ^ 2 := hk.measurable.eNorm.pow_const 2
  have h1 : Measurable fun p => ∫⁻ q, ‖k p q‖ₑ ^ 2 := hm.lintegral_prod_right'
  rw [← integral_toReal h1.aemeasurable (ae_lt_top h1 hf)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have h2 : StronglyMeasurable fun q => k p q := hk.comp_measurable measurable_prodMk_left
  simp only
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => by positivity)
    (f := fun q => ‖k p q‖ ^ 2) ((h2.norm.pow 2).aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun q => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `f = ∑ⱼ tr [∂ⱼ,G][∂ⱼ,G]*` -/
theorem f_eq_tr : h.op.f α e = ∑ j, (KOp.tr (cG h hα he j * star (cG h hα he j)) ()).re := by
  rw [h.op.f_eq hα he]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (h.op.resAlg hα he).C j = h.op.L α e j - h.op.R α e j :=
    ((h.op.resAlg hα he).L_sub_R j).symm
  have h2 : star ((h.op.resAlg hα he).C j) = (h.op.resAlg hα he).C j := (h.op.resAlg hα he).star_C j
  have h3 := Tr_star_mul_self (isHS_C h hα he j)
  rw [← h1, h2] at h3
  have h4 := isHS_C h hα he j
  rw [IsHS, hs_C h hα he j] at h4
  rw [ResAlg.f, h3, Complex.ofReal_re, h1, hs_C h hα he j,
    toReal_dbl ((cG h hα he j).mK ()) h4, KOp.tr_mul_star (cG_D h hα he j ()), Complex.ofReal_re]

theorem star_cG : star (cG h hα he j) = cG h hα he j := by
  rw [cG, star_sub, star_mul, star_mul, Par.star_Gr, star_dj]
  noncomm_ring

/-- `tr [∂ⱼ,G]² = 2 (tr ∂ⱼG∂ⱼG - tr ∂ⱼ∂ⱼGG)` -/
theorem tr_cG : (KOp.tr (cG h hα he j * star (cG h hα he j)) ()).re
    = 2 * (La h α e 2 [(0, j), (1, j)] - La h α e 2 [(0, j), (0, j)]) := by
  set P := pt hα he
  have hG := P.W_Gr h
  have hd := W_dj (w := w1) j
  have t1 : KOp.Tc (dj w1 j * P.Gr h * (dj w1 j * P.Gr h)) :=
    ((hd.mul hG).mul (hd.mul hG)).tc (by norm_num)
  have t2 : KOp.Tc (dj w1 j * P.Gr h * (P.Gr h * dj w1 j)) :=
    ((hd.mul hG).mul (hG.mul hd)).tc (by norm_num)
  have t3 : KOp.Tc (P.Gr h * dj w1 j * (dj w1 j * P.Gr h)) :=
    ((hG.mul hd).mul (hd.mul hG)).tc (by norm_num)
  have t4 : KOp.Tc (P.Gr h * dj w1 j * (P.Gr h * dj w1 j)) :=
    ((hG.mul hd).mul (hG.mul hd)).tc (by norm_num)
  have e1 : KOp.tr (dj w1 j * P.Gr h * (dj w1 j * P.Gr h)) () = tw h α e (fo 2 [(0, j), (1, j)]) := by
    rw [← Par.tr_wd h P (fo 2 [(0, j), (1, j)]) ()]
    simp only [fo, g0, dn, List.filterMap_cons, List.filterMap_nil]
    simp [Par.wd_cons, Par.wd_nil, Par.lt, mul_assoc]
  have e2 : KOp.tr (dj w1 j * (dj w1 j * (P.Gr h * P.Gr h))) ()
      = tw h α e (fo 2 [(0, j), (0, j)]) := by
    rw [← Par.tr_wd h P (fo 2 [(0, j), (0, j)]) ()]
    simp only [fo, g0, dn, List.filterMap_cons, List.filterMap_nil]
    simp [Par.wd_cons, Par.wd_nil, Par.lt]
  have c2 : KOp.tr (dj w1 j * P.Gr h * (P.Gr h * dj w1 j)) () = tw h α e (fo 2 [(0, j), (0, j)]) := by
    rw [← e2, ← mul_assoc, KOp.tr_comm ((hd.mul hG).mul hG) hd (by norm_num)]
    simp only [mul_assoc]
  have c3 : KOp.tr (P.Gr h * dj w1 j * (dj w1 j * P.Gr h)) () = tw h α e (fo 2 [(0, j), (0, j)]) := by
    rw [← e2, mul_assoc, KOp.tr_comm hG (hd.mul (hd.mul hG)) (by norm_num)]
    simp only [mul_assoc]
  have c4 : KOp.tr (P.Gr h * dj w1 j * (P.Gr h * dj w1 j)) () = tw h α e (fo 2 [(0, j), (1, j)]) := by
    rw [← e1, ← mul_assoc, KOp.tr_comm ((hG.mul hd).mul hG) hd (by norm_num)]
    simp only [mul_assoc]
  rw [star_cG]
  change (KOp.tr ((dj w1 j * P.Gr h - P.Gr h * dj w1 j) * (dj w1 j * P.Gr h - P.Gr h * dj w1 j)) ()).re = _
  rw [sub_mul, mul_sub, mul_sub, KOp.tr_sub (t1.sub t2) (t3.sub t4), KOp.tr_sub t1 t2, KOp.tr_sub t3 t4,
    e1, c2, c3, c4, La, La]
  simp only [Complex.sub_re]
  ring

/-- **the link**: `T(2; {0,1}) - T(2; {0,0}) = (E/2) f` -/
theorem Tw_link {E : ℝ} (hE : 0 < E) :
    Tw h α E e 2 [(0, 1)] - Tw h α E e 2 [(0, 0)] = E / 2 * h.op.f α e := by
  rw [f_eq_tr h hα he]
  simp only [tr_cG, Tw, sA, List.length_cons, List.length_nil]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, zero_add, pow_one]
  field_simp

end

end

end BeatLieb.V2
