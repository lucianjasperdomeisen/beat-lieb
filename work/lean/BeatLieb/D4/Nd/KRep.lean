module

public import BeatLieb.D4.Nd.VFor

/-!
# The columns of a kernel as vectors of `L²`

`KRep M i f` says that the multiplier part of `M` vanishes and that the column `b, q` of its kernel is the
Fourier transform of `f b q ∈ L²(ℝ⁴; ℂ^ν)`. Products with `V` and with the resolvent act on `f` as operators.
So the trace of `φ GVGVG φ` in the ring is the integral of `⟪φe_p, GVGVG φe_p⟫`.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open BeatLieb.V2.Nd (inner_co)

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {J : Type} {w : Wt J} {ν : ℕ}

/-- the columns of the kernel of `M` are the vectors `f b q`, in momentum space -/
structure KRep (M : KOp ν w) (i : J) (f : Fin ν → E4 → H ν) : Prop where
  D : ∀ a b p, ((M a b).a i).D p = 0
  k : ∀ b q a, Fo (f b q a) =ᵐ[volume] fun p => ((M a b).a i).k p q

variable {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- multiplication by `φ` has the columns `φ e_q` -/
theorem krep_Mr (i : J) : KRep (Mr h w) i (exV h) :=
  ⟨fun _ _ _ => rfl, fun b q a => by
    filter_upwards [Fo_ex (h.rt a b) q] with p hp
    rw [exV_apply, hp]; rfl⟩

/-- `⟪φ e_p e_a, f b q⟫` is the entry of the kernel of `φ M` -/
theorem KRep.inner {M : KOp ν w} {i : J} {f : Fin ν → E4 → H ν} (hM : KRep M i f) (a b : Fin ν)
    (p q : E4) : ⟪exV h a p, f b q⟫ = ∑ c, ∫ r, fF h a c (p - r) * ((M c b).a i).k r q := by
  rw [inner_co]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← inner_Fo, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [Fo_ex (h.rt c a) p, hM.k b q c] with r h1 h2
  rw [exV_apply, h1, h2, fF_symm h a c, ← conj_fF h c a]; rfl

theorem KRep.mulV {M : KOp ν w} {i : J} {f : Fin ν → E4 → H ν} (hM : KRep M i f) :
    KRep (Vr h w * M) i fun b q => mF (VV φ) (f b q) := by
  refine ⟨fun a b p => ?_, fun b q a => ?_⟩
  · rw [Matrix.mul_apply, sum_D]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [D4.KOp.mul_D, hM.D, mul_zero]
  · filter_upwards [Fo_mF_rep (rtV h) (f b q) a] with p hp
    rw [hp, hM.inner (rtV h), Matrix.mul_apply, sum_k]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [D4.KOp.mul_k, hM.D, Vr_co, D4.Vr_D, zero_mul, mul_zero, zero_add, zero_add]; rfl

theorem KRep.mulG {α e : J → ℝ} (P : Par w α e) {M : KOp ν w} {i : J} {f : Fin ν → E4 → H ν}
    (hM : KRep M i f) : KRep (P.Gr h * M) i fun b q => h.op.G (α i) (e i) (f b q) := by
  have hα := P.nn i
  have he := P.pos i
  refine ⟨fun a b p => ?_, fun b q a => ?_⟩
  · rw [Matrix.mul_apply, sum_D]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [D4.KOp.mul_D, hM.D, mul_zero]
  · filter_upwards [Fo_G h hα he (f b q) a, hM.k b q a] with p h1 h2
    have h3 : ⟪exV (rtV h) a p, h.op.G (α i) (e i) (f b q)⟫
        = ∑ c, ∫ r, gs (e i) r * Mk h (α i) (e i) a c p r * ((M c b).a i).k r q := by
      rw [← inner_star_left, h.op.star_G hα he, inner_co]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← inner_Fo, inner_L2]
      refine integral_congr_ae ?_
      filter_upwards [Fo_G_ex h hα he c a p, hM.k b q c] with r h4 h5
      rw [h4, h5, map_mul, gs_conj, conj_Mk h hα he]
    rw [h1, h2, h3, Matrix.mul_apply, sum_k]
    have h4 : ∀ c, ((P.Gr h a c * M c b).a i).k p q
        = (if a = c then gs (e i) p * ((M c b).a i).k p q else 0)
          + -(gs (e i) p * (α i * ∫ r, gs (e i) r * Mk h (α i) (e i) a c p r
            * ((M c b).a i).k r q)) := fun c => by
      rw [D4.KOp.mul_k, hM.D, mul_zero, add_zero, Par.Gr_D, ite_mul, zero_mul]
      congr 1
      rw [← mul_assoc, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [Par.Gr_k]; ring
    simp only [h4]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a),
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- the vector `GVGVG φe_p` of `L²` -/
def g5 (a E : ℝ) : H ν →L[ℂ] H ν :=
  h.op.G a E * (h.op.V * (h.op.G a E * (h.op.V * h.op.G a E)))

/-- **`tr (GV)³ = ∑_a ∫ ⟪φe_p e_a, GVGVG φe_p e_a⟫ dp`** -/
theorem tW_int_eq {a E : ℝ} (ha : 0 ≤ a) (hE : 0 < E) :
    (∀ c, Integrable (fun p => (⟪exV h c p, g5 h a E (exV h c p)⟫).re) (volume : Measure E4)) ∧
    tW h a E = ∑ c, ∫ p, (⟪exV h c p, g5 h a E (exV h c p)⟫).re := by
  have P := pt ha hE
  set M : KOp ν w1 := (pt ha hE).Gr h * (Vr h w1 * ((pt ha hE).Gr h * (Vr h w1
    * ((pt ha hE).Gr h * Mr h w1)))) with hMd
  have hM : KRep M () fun b q => g5 h a E (exV h b q) := by
    have h1 := ((((((krep_Mr h ()).mulG h (pt ha hE)).mulV h).mulG h (pt ha hE)).mulV h).mulG h
      (pt ha hE))
    have h2 : h.op.V = mF (VV φ) := h.mF_VV
    have h3 : (fun (b : Fin ν) q => g5 h a E (exV h b q)) = fun b q => h.op.G a E (mF (VV φ)
        (h.op.G a E (mF (VV φ) (h.op.G a E (exV h b q))))) := by
      funext b q; rw [g5, h2]; rfl
    rw [h3]; exact h1
  have hk : ∀ c p, (((Mr h w1 * M) c c).a ()).k p p = ⟪exV h c p, g5 h a E (exV h c p)⟫ := by
    intro c p
    rw [hM.inner h, Matrix.mul_apply, sum_k]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [D4.KOp.mul_k, hM.D, Mr_co, D4.Mr_D, zero_mul, mul_zero, zero_add, zero_add]; rfl
  have hk1 : ∀ c p, (((Mr h w1 * M) c c).a ()).k1 p p = 0 := by
    intro c p
    rw [Matrix.mul_apply, sum_k1]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [D4.KOp.mul_k1, hM.D, Mr_co, D4.Mr_D, zero_mul, mul_zero, zero_add]
  have hp : KOp.Pn (-6) (Mr h w1 * M) := by
    have hG := (pt ha hE).W_Gr h
    have h1 := hG.mul_Pn ((kn_Vr h).mul (hG.mul_Kn (kn_Mr h)))
    have h2 := hG.mul_Pn ((kn_Vr h).mul h1.kn)
    exact ((kn_Mr h).mul h2.kn).mono (by norm_num)
  have hT : KOp.Tc (Mr h w1 * M) := hp.tc (by norm_num)
  have hi : ∀ c, Integrable (fun p => ⟪exV h c p, g5 h a E (exV h c p)⟫) (volume : Measure E4) := by
    intro c
    refine (D4.KOp.integrable_diag (hT c c) ()).congr (Eventually.of_forall fun p => ?_)
    simp only [D4.KOp.k2, hk, hk1, sub_zero]
  refine ⟨fun c => (hi c).re, ?_⟩
  have h2 : Mr h w1 * (pt ha hE).Gr h * Vr h w1 * (pt ha hE).Gr h
      * star (Mr h w1 * (pt ha hE).Gr h * Vr h w1) = Mr h w1 * M := by
    rw [hMd]
    simp only [star_mul, star_Vr, star_Mr, P.star_Gr, mul_assoc]
  rw [tW_eq h ha hE, h2, KOp.tr, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [D4.KOp.tr, D4.RK.tr]
  simp only [hk, hk1, sub_zero]
  exact (Complex.reCLM.integral_comp_comm (hi c)).symm

end

end BeatLieb.D4.Nd
