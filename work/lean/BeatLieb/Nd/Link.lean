module

public import BeatLieb.V2.Link
public import BeatLieb.Nd.Crt
public import BeatLieb.Nd.Upp

/-!
# The link to the operators

`f α e = ∑ⱼ ‖[∂ⱼ, G]‖²` was defined with operators on `L²(ℝ³; ℂ^ν)`. Here it is computed from the
kernel of `G` in momentum space: `T(2; {0,1}) - T(2; {0,0}) = (E/2) f`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ν : ℕ}

/-! ### The Fourier transform of vectors -/

theorem norm_FoV (u : H ν) : ‖(dia Fo : H ν →L[ℂ] H ν) u‖ = ‖u‖ := by
  have h1 : ‖(dia Fo : H ν →L[ℂ] H ν) u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_co, norm_sq_co]
    exact Finset.sum_congr rfl fun a _ => by rw [dia_apply, norm_Fo]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

theorem hs_FoV_mul (A : H ν →L[ℂ] H ν) : hs ((dia Fo : H ν →L[ℂ] H ν) * A) = hs A := by
  unfold hs hsSq
  refine tsum_congr fun i => ?_
  rw [mul_ap, ← ofReal_norm, norm_FoV, ofReal_norm]

theorem hs_mul_FiV (A : H ν →L[ℂ] H ν) : hs (A * (dia Fi : H ν →L[ℂ] H ν)) = hs A := by
  rw [← hs_star, star_mul, star_dia, star_Fi, hs_FoV_mul, hs_star]

theorem inner_FoV (u v : H ν) :
    ⟪(dia Fo : H ν →L[ℂ] H ν) u, (dia Fo : H ν →L[ℂ] H ν) v⟫ = ⟪u, v⟫ := by
  rw [inner_co, inner_co]
  exact Finset.sum_congr rfl fun a _ => by rw [dia_apply, dia_apply, inner_Fo]

theorem FoV_FiV (v : H ν) : (dia Fo : H ν →L[ℂ] H ν) ((dia Fi : H ν →L[ℂ] H ν) v) = v :=
  hk_ext fun a => by rw [dia_apply, dia_apply, Fo_Fi_apply]

namespace KOp
variable {J : Type} {w : Wt J}

theorem tr_mul_star {s : ℤ} {X : KOp ν w} {i : J} (h : Kn s X) (hs : s + s ≤ -4) :
    tr (X * star X) i = ∑ a, ∑ b, ((∫ p, ∫ q, ‖((X a b).a i).k p q‖ ^ 2 : ℝ) : ℂ) := by
  rw [tr_mul fun a c => ((h a c).mul (h.star c a)).tc hs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [star_co]
  exact V2.KOp.tr_mul_star ((h a b).1 i)

end KOp

variable {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (j : Fin 3)
include hα he

omit hα in
/-- `∂ⱼG` in momentum space -/
theorem Fo_L (u : H ν) (a : Fin ν) : Fo (h.op.L α e j u a) =ᵐ[volume]
    fun p => ds j e p * (Fo (u a) p - α * ⟪exV (rtV h) a p, h.op.G α e u⟫) := by
  have h1 : h.op.L α e j u
      = dia (D0op j e) (u - (α : ℂ) • mF (VV φ) (h.op.G α e u)) := by
    have h2 : h.op.V = mF (VV φ) := h.mF_VV
    rw [OpData.L, OpData.Gam, h2, mul_ap, sub_ap, one_ap, smul_ap, mul_ap]; rfl
  have h3 : Fo (h.op.L α e j u a)
      = mulOp (ds j e) (Fo (u a) - (α : ℂ) • Fo (mF (VV φ) (h.op.G α e u) a)) := by
    rw [h1, dia_apply, sub_co, smul_co]
    change Fo (Fi (mulOp (ds j e) (Fo _))) = _
    rw [Fo_Fi_apply, map_sub, map_smul]
  rw [h3]
  filter_upwards [coeFn_mulOp (BC_ds he j) (Fo (u a) - (α : ℂ) • Fo (mF (VV φ) (h.op.G α e u) a)),
    Lp.coeFn_sub (Fo (u a)) ((α : ℂ) • Fo (mF (VV φ) (h.op.G α e u) a)),
    Lp.coeFn_smul (α : ℂ) (Fo (mF (VV φ) (h.op.G α e u) a)),
    Fo_mF_rep (rtV h) (h.op.G α e u) a] with p h2 h3 h4 h5
  rw [h2, h3, Pi.sub_apply, h4, Pi.smul_apply, h5, smul_eq_mul]

/-- `G∂ⱼ` in momentum space -/
theorem Fo_R (u : H ν) (a : Fin ν) : Fo (h.op.R α e j u a) =ᵐ[volume]
    fun p => ds j e p * Fo (u a) p - α * gs e p * ⟪exV (rtV h) a p, h.op.R α e j u⟫ := by
  set y : H ν := dia (D0op j e) u with hy
  have h2 : h.op.V = mF (VV φ) := h.mF_VV
  have h1 : h.op.R α e j u = y - (α : ℂ) • h.op.G α e (mF (VV φ) y) := by
    rw [OpData.R, OpData.Gam', h2, mul_ap, sub_ap, one_ap, smul_ap, mul_ap]; rfl
  have h3 : Fo (y a) = mulOp (ds j e) (Fo (u a)) := by
    rw [hy, dia_apply]; exact Fo_Fi_apply _
  have h4 : Fo (h.op.R α e j u a)
      = mulOp (ds j e) (Fo (u a)) - (α : ℂ) • Fo (h.op.G α e (mF (VV φ) y) a) := by
    rw [h1, sub_co, smul_co, map_sub, map_smul, h3]
  rw [h4]
  filter_upwards [coeFn_mulOp (BC_ds he j) (Fo (u a)),
    Lp.coeFn_sub (mulOp (ds j e) (Fo (u a))) ((α : ℂ) • Fo (h.op.G α e (mF (VV φ) y) a)),
    Lp.coeFn_smul (α : ℂ) (Fo (h.op.G α e (mF (VV φ) y) a)),
    Fo_G h hα he (mF (VV φ) y) a, Fo_mF_rep (rtV h) y a] with p g1 g2 g3 g4 g5
  rw [g2, Pi.sub_apply, g1, g3, Pi.smul_apply, g4, g5, smul_eq_mul, h1, inner_sub_right,
    inner_smul_right]
  ring

/-- the function `(b, q) ↦ conj` of the kernel of `[∂ⱼ, G]` -/
def kap (α e : ℝ) (j : Fin 3) (a : Fin ν) (p : E3) : H ν :=
  (-(α : ℂ) * gs e p) • ((-(2 * Real.pi * Complex.I * (p j : ℂ)))
    • (dia Fo : H ν →L[ℂ] H ν) (h.op.G α e (exV (rtV h) a p))
    + (dia Fo : H ν →L[ℂ] H ν) (h.op.L α e j (exV (rtV h) a p)))

theorem Fo_C (u : H ν) (a : Fin ν) : Fo ((h.op.L α e j - h.op.R α e j) u a) =ᵐ[volume]
    fun p => ⟪kap h α e j a p, (dia Fo : H ν →L[ℂ] H ν) u⟫ := by
  rw [sub_ap, sub_co, map_sub]
  filter_upwards [Lp.coeFn_sub (Fo (h.op.L α e j u a)) (Fo (h.op.R α e j u a)), Fo_L h he j u a,
    Fo_R h hα he j u a] with p h1 h2 h3
  have h4 : ⟪exV (rtV h) a p, h.op.G α e u⟫ = ⟪h.op.G α e (exV (rtV h) a p), u⟫ := by
    rw [← inner_star_left, h.op.star_G hα he]
  have h5 : ⟪exV (rtV h) a p, h.op.R α e j u⟫ = -⟪h.op.L α e j (exV (rtV h) a p), u⟫ := by
    have h6 : star (h.op.L α e j) = -h.op.R α e j := (h.op.resAlg hα he).star_L j
    have h7 := inner_star_right (h.op.L α e j) (exV (rtV h) a p) u
    rw [h6] at h7
    change ⟪exV (rtV h) a p, -(h.op.R α e j u)⟫ = _ at h7
    rw [inner_neg_right] at h7
    rw [← h7, neg_neg]
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, kap, inner_smul_left, inner_add_left, inner_smul_left,
    inner_FoV, inner_FoV]
  simp only [map_mul, map_neg, Complex.conj_ofReal, gs_conj, Complex.conj_I, ds, map_ofNat]
  ring

/-- the kernel of `[∂ⱼ, G]` in the ring -/
def cG (j : Fin 3) : KOp ν w1 := dj ν w1 j * (pt hα he).Gr h - (pt hα he).Gr h * dj ν w1 j

theorem cG_co (a b : Fin ν) : cG h hα he j a b
    = V2.dj w1 j * (pt hα he).Gr h a b - (pt hα he).Gr h a b * V2.dj w1 j := by
  rw [cG, Matrix.sub_apply, dj, KOp.di_mul_co, KOp.mul_di_co]

theorem cG_D (a b : Fin ν) (i : Unit) (p : E3) : ((cG h hα he j a b).a i).D p = 0 := by
  rw [cG_co, V2.KOp.sub_D, V2.KOp.mul_D, V2.KOp.mul_D, mul_comm, sub_self]

theorem cG_k (a b : Fin ν) (i : Unit) (p q : E3) : ((cG h hα he j a b).a i).k p q
    = 2 * Real.pi * Complex.I * ((p j : ℂ) - q j) * (-α * (gs e p * Mk h α e a b p q * gs e q)) := by
  rw [cG_co, V2.KOp.sub_k, V2.KOp.mul_k, V2.KOp.mul_k]
  simp only [dj_k, dj_D, Par.Gr_k, zero_mul, mul_zero, integral_zero, add_zero, zero_add]
  ring

theorem kn_cG : KOp.Kn (-4) (cG h hα he j) :=
  (((pt hα he).W_comm h j).toKn (cG_D h hα he j)).mono (by norm_num)

theorem kap_ae (a b : Fin ν) (p : E3) :
    kap h α e j a p b =ᵐ[volume] fun q => conj (((cG h hα he j a b).a ()).k p q) := by
  set y := h.op.G α e (exV (rtV h) a p) with hy
  set z := h.op.L α e j (exV (rtV h) a p) with hz
  have h0 : kap h α e j a p b
      = (-(α : ℂ) * gs e p) • ((-(2 * Real.pi * Complex.I * (p j : ℂ))) • Fo (y b) + Fo (z b)) := by
    rw [kap, smul_co, add_co, smul_co, dia_apply, dia_apply]
  filter_upwards [Lp.coeFn_smul (-(α : ℂ) * gs e p)
      ((-(2 * Real.pi * Complex.I * (p j : ℂ))) • Fo (y b) + Fo (z b)),
    Lp.coeFn_add ((-(2 * Real.pi * Complex.I * (p j : ℂ))) • Fo (y b)) (Fo (z b)),
    Lp.coeFn_smul (-(2 * Real.pi * Complex.I * (p j : ℂ))) (Fo (y b)),
    Fo_G_ex h hα he b a p, Fo_L h he j (exV (rtV h) a p) b, Fo_ex ((rtV h).rt b a) p]
    with q h1 h2 h3 h4 h5 h6
  rw [h0, h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, exV_apply, h6,
    cG_k h hα he j]
  have h7 : conj (Mk h α e a b p q) = Mk h α e b a q p := conj_Mk h hα he a b q p
  have h8 : ft ((rtV h).rt b a) (q - p) - α * ⟪exV (rtV h) b q, y⟫ = Mk h α e b a q p := rfl
  rw [h8]
  simp only [smul_eq_mul, map_mul, map_sub, map_neg, Complex.conj_ofReal, gs_conj, Complex.conj_I, ds,
    map_ofNat, h7]
  ring

theorem hs_C : hs (h.op.L α e j - h.op.R α e j)
    = ∑ a, ∑ b, ∫⁻ p, ∫⁻ q, ‖((cG h hα he j a b).a ()).k p q‖ₑ ^ 2 := by
  have h1 : hs (h.op.L α e j - h.op.R α e j)
      = hs ((dia Fo : H ν →L[ℂ] H ν) * (h.op.L α e j - h.op.R α e j) * (dia Fi : H ν →L[ℂ] H ν)) := by
    rw [hs_mul_FiV, hs_FoV_mul]
  rw [h1, hs_kernelV (k := kap h α e j)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hm : ∀ b, Measurable fun p => ∫⁻ q, ‖((cG h hα he j a b).a ()).k p q‖ₑ ^ 2 := fun b =>
      (((cG h hα he j a b).mK ()).measurable.eNorm.pow_const 2).lintegral_prod_right'
    rw [← lintegral_finsetSum _ fun b _ => hm b]
    refine lintegral_congr fun p => ?_
    rw [eNorm_sq_co]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eNorm_sq_L2]
    refine lintegral_congr_ae ?_
    filter_upwards [kap_ae h hα he j a b p] with q hq
    rw [hq, ← ofReal_norm, RCLike.norm_conj, ofReal_norm]
  · intro v a
    have h2 := Fo_C h hα he j ((dia Fi : H ν →L[ℂ] H ν) v) a
    rw [FoV_FiV] at h2
    have h3 : ((dia Fo : H ν →L[ℂ] H ν) * (h.op.L α e j - h.op.R α e j)
        * (dia Fi : H ν →L[ℂ] H ν)) v a
        = Fo ((h.op.L α e j - h.op.R α e j) ((dia Fi : H ν →L[ℂ] H ν) v) a) := by
      rw [mul_ap, mul_ap, dia_apply]
    rw [h3]
    exact h2

theorem isHS_C : IsHS (h.op.L α e j - h.op.R α e j) := by
  have h1 : h.op.L α e j - h.op.R α e j
      = (h.op.G α e * (-(α : ℂ) • 1))
        * (mF (fun a b => BeatLieb.pd j (VV φ a b)) * dia (G0op e) * h.op.Gam α e) := by
    have h2 := (h.op.resAlg hα he).L_sub_R j
    change h.op.L α e j - h.op.R α e j
      = -(h.op.G α e * ((α : ℂ) • mF (fun a b => BeatLieb.pd j (VV φ a b))) * h.op.G α e) at h2
    have h3 : dia (G0op e) * h.op.Gam α e = h.op.G α e := h.op.G0_Gam hα he
    rw [h2, mul_assoc (mF _), h3]
    simp only [mul_smul_comm, smul_mul_assoc, one_mul, neg_smul, neg_mul, mul_neg, mul_assoc]
  rw [h1]
  exact ((isHS_F_G0 he (fun a b => ((h.scV a b).pd j).bc)
    fun a b => ((h.scV a b).pd j).memLp 2).mul_right _).mul_left _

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
  have h5 : ∀ a b, ∫⁻ p, ∫⁻ q, ‖((cG h hα he j a b).a ()).k p q‖ₑ ^ 2 ≠ ⊤ := fun a b =>
    ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp h4 a (Finset.mem_univ a)) b (Finset.mem_univ b)
  rw [ResAlg.f, h3, Complex.ofReal_re, h1, hs_C h hα he j,
    KOp.tr_mul_star (kn_cG h hα he j) (by norm_num), Complex.re_sum,
    ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.mpr fun b _ => h5 a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_sum fun b _ => h5 a b, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [toReal_dbl ((cG h hα he j a b).mK ()) (h5 a b), Complex.ofReal_re]

theorem star_cG : star (cG h hα he j) = cG h hα he j := by
  rw [cG, star_sub, star_mul, star_mul, Par.star_Gr, star_dj]
  noncomm_ring

/-- `tr [∂ⱼ,G]² = 2 (tr ∂ⱼG∂ⱼG - tr ∂ⱼ∂ⱼGG)` -/
theorem tr_cG : (KOp.tr (cG h hα he j * star (cG h hα he j)) ()).re
    = 2 * (La h α e 2 [(0, j), (1, j)] - La h α e 2 [(0, j), (0, j)]) := by
  set P := pt hα he
  have hG := P.W_Gr h
  have hd := W_dj (ν := ν) (w := w1) j
  have t1 : KOp.Tc (dj ν w1 j * P.Gr h * (dj ν w1 j * P.Gr h)) :=
    ((hd.mul hG).mul (hd.mul hG)).tc (by norm_num)
  have t2 : KOp.Tc (dj ν w1 j * P.Gr h * (P.Gr h * dj ν w1 j)) :=
    ((hd.mul hG).mul (hG.mul hd)).tc (by norm_num)
  have t3 : KOp.Tc (P.Gr h * dj ν w1 j * (dj ν w1 j * P.Gr h)) :=
    ((hG.mul hd).mul (hd.mul hG)).tc (by norm_num)
  have t4 : KOp.Tc (P.Gr h * dj ν w1 j * (P.Gr h * dj ν w1 j)) :=
    ((hG.mul hd).mul (hG.mul hd)).tc (by norm_num)
  have e1 : KOp.tr (dj ν w1 j * P.Gr h * (dj ν w1 j * P.Gr h)) () = tw h α e (fo 2 [(0, j), (1, j)]) := by
    rw [← Par.tr_wd h P (fo 2 [(0, j), (1, j)]) ()]
    simp only [fo, g0, dn, List.filterMap_cons, List.filterMap_nil]
    simp [Par.wd_cons, Par.wd_nil, Par.lt, mul_assoc]
  have e2 : KOp.tr (dj ν w1 j * (dj ν w1 j * (P.Gr h * P.Gr h))) ()
      = tw h α e (fo 2 [(0, j), (0, j)]) := by
    rw [← Par.tr_wd h P (fo 2 [(0, j), (0, j)]) ()]
    simp only [fo, g0, dn, List.filterMap_cons, List.filterMap_nil]
    simp [Par.wd_cons, Par.wd_nil, Par.lt]
  have c2 : KOp.tr (dj ν w1 j * P.Gr h * (P.Gr h * dj ν w1 j)) () = tw h α e (fo 2 [(0, j), (0, j)]) := by
    rw [← e2, ← mul_assoc, KOp.tr_comm ((hd.mul hG).mul hG) hd (by norm_num)]
    simp only [mul_assoc]
  have c3 : KOp.tr (P.Gr h * dj ν w1 j * (dj ν w1 j * P.Gr h)) () = tw h α e (fo 2 [(0, j), (0, j)]) := by
    rw [← e2, mul_assoc, KOp.tr_comm hG (hd.mul (hd.mul hG)) (by norm_num)]
    simp only [mul_assoc]
  have c4 : KOp.tr (P.Gr h * dj ν w1 j * (P.Gr h * dj ν w1 j)) () = tw h α e (fo 2 [(0, j), (1, j)]) := by
    rw [← e1, ← mul_assoc, KOp.tr_comm ((hG.mul hd).mul hG) hd (by norm_num)]
    simp only [mul_assoc]
  rw [star_cG]
  change (KOp.tr ((dj ν w1 j * P.Gr h - P.Gr h * dj ν w1 j) * (dj ν w1 j * P.Gr h - P.Gr h * dj ν w1 j))
    ()).re = _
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

end BeatLieb.V2.Nd
