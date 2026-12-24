module

public import BeatLieb.D4.Nd.VWord

/-!
# Derivatives of the traces in the coupling and in the energy

`∂ₐ tr G = -tr GVG`, `∂ₐ tr GVG = -2 tr GVGVG`, `∂ₐ tr GVGVG = -3 tr GVGVGVG`, `∂_E tr G = -tr G²` and
`∂_E tr (GV)³ = -3 tr GVGVGVG`. The gauge identity expresses `F` by these traces.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-- the parameter `x = 0` -/
def i0 : Jx := ⟨0, by simp⟩

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

/-- the trace of an expansion of a word, for a family `(α', e')` through `(α, e)` -/
theorem der_jet {α' e' : Jx → ℝ} (Q : Par wx α' e') {F : List Bool} {A₁ : KOp ν wx}
    (hj : IsJet (-2) 0 (Q.vw h F) ((p0 hα he).vw h F) A₁) (hc : Cst A₁) {f : ℝ → ℂ}
    (hf : ∀ i : Jx, f i.1 = vt h (α' i) (e' i) F) (hf0 : f 0 = vt h α e F) :
    HasDerivAt f (KOp.tr A₁ i0) 0 :=
  hj.deriv (hj.1.tc (by norm_num)) (by norm_num) (fun i => by rw [hf, Q.tr_vw])
    (fun i => by rw [hf0, (p0 hα he).tr_vw]) fun i => hc.tr i i0

end

section
variable {α e : ℝ} (hα : 0 < α) (he : 0 < e)
include hα he

/-- a derivative in the coupling -/
theorem der_a {F : List Bool} {A₁ : KOp ν wx} {c : ℂ}
    (hj : IsJet (-2) 0 ((pa hα.le he).vw h F) ((p0 hα.le he).vw h F) A₁) (hc : Cst A₁)
    (hc' : KOp.tr A₁ i0 = α * c) : HasDerivAt (fun a => (vt h a e F).re) c.re α := by
  refine deriv_ray hα.ne' (f := fun a => vt h a e F) ?_
  rw [← hc']
  exact der_jet h hα.le he (pa hα.le he) hj hc (f := fun x => vt h ((1 + x) * α) e F) (fun i => rfl)
    (by simp)

theorem tA_da : HasDerivAt (fun a => tA h a e) (-tB h α e) α := by
  have P := p0 hα.le he
  have hj : IsJet (-2) 0 ((pa hα.le he).vw h [false]) (P.vw h [false])
      ((-α : ℂ) • P.vw h [false, true, false]) := by
    simpa [Par.vl, mul_assoc] using jet_a h hα.le he
  refine der_a h hα he hj ((cst_vw h hα.le he _).smul _) (c := -vt h α e [false, true, false]) ?_
  rw [KOp.tr_smul, P.tr_vw]; ring

theorem tB_da : HasDerivAt (fun a => tB h a e) (-2 * tU h α e) α := by
  have P := p0 hα.le he
  have jG := jet_a h hα.le he
  have jV : IsJet 2 0 (Vr h wx) (Vr h wx) 0 := IsJet.const (W_Vr h)
  have hj : IsJet (-2) 0 ((pa hα.le he).vw h [false, true, false]) (P.vw h [false, true, false])
      ((-α : ℂ) • P.vw h [false, true, false, true, false]
        + (-α : ℂ) • P.vw h [false, true, false, true, false]) := by
    have := (jG.mul le_rfl jV).mul le_rfl jG
    simpa [Par.vl, mul_assoc] using this
  have t := P.tc_vw h (F := [false, true, false, true, false]) (by simp [ng, nv])
  have hd := der_a h hα he hj (((cst_vw h hα.le he _).smul _).add ((cst_vw h hα.le he _).smul _))
    (c := ((-2 : ℝ) : ℂ) * vt h α e [false, true, false, true, false]) (by
      rw [KOp.tr_add (t.smul _) (t.smul _), KOp.tr_smul, P.tr_vw]; push_cast; ring)
  rwa [Complex.re_ofReal_mul] at hd

theorem tU_da : HasDerivAt (fun a => tU h a e) (-3 * tX h α e) α := by
  have P := p0 hα.le he
  have jG := jet_a h hα.le he
  have jV : IsJet 2 0 (Vr h wx) (Vr h wx) 0 := IsJet.const (W_Vr h)
  have hj : IsJet (-2) 0 ((pa hα.le he).vw h [false, true, false, true, false])
      (P.vw h [false, true, false, true, false])
      ((-α : ℂ) • P.vw h [false, true, false, true, false, true, false]
        + (-α : ℂ) • P.vw h [false, true, false, true, false, true, false]
        + (-α : ℂ) • P.vw h [false, true, false, true, false, true, false]) := by
    have := (((jG.mul le_rfl jV).mul le_rfl jG).mul le_rfl jV).mul le_rfl jG
    simpa [Par.vl, mul_assoc, add_mul] using this
  have t := P.tc_vw h (F := [false, true, false, true, false, true, false]) (by simp [ng, nv])
  have hd := der_a h hα he hj ((((cst_vw h hα.le he _).smul _).add
    ((cst_vw h hα.le he _).smul _)).add ((cst_vw h hα.le he _).smul _))
    (c := ((-3 : ℝ) : ℂ) * vt h α e [false, true, false, true, false, true, false]) (by
      rw [KOp.tr_add ((t.smul _).add (t.smul _)) (t.smul _), KOp.tr_add (t.smul _) (t.smul _),
        KOp.tr_smul, P.tr_vw]; push_cast; ring)
  rwa [Complex.re_ofReal_mul] at hd

/-- `tr (GV)³` is differentiable in the coupling -/
theorem tW_da : DifferentiableAt ℝ (fun a => tW h a e) α := by
  have P := p0 hα.le he
  have hj : IsJet (-2) 0 ((pa hα.le he).vw h [false, true, false, true, false, true])
      (P.vw h [false, true, false, true, false, true])
      ((-α : ℂ) • P.vw h [false, true, false, true, false, true, false, true]
        + (-α : ℂ) • P.vw h [false, true, false, true, false, true, false, true]
        + (-α : ℂ) • P.vw h [false, true, false, true, false, true, false, true]) := by
    have := jet_W h (jet_a h hα.le he)
    simpa [Par.vl, mul_assoc, add_mul] using this
  have t := P.tc_vw h (F := [false, true, false, true, false, true, false, true]) (by simp [ng, nv])
  have hd := der_a h hα he hj ((((cst_vw h hα.le he _).smul _).add
    ((cst_vw h hα.le he _).smul _)).add ((cst_vw h hα.le he _).smul _))
    (c := (-3) * vt h α e [false, true, false, true, false, true, false, true]) (by
      rw [KOp.tr_add ((t.smul _).add (t.smul _)) (t.smul _), KOp.tr_add (t.smul _) (t.smul _),
        KOp.tr_smul, P.tr_vw]; ring)
  exact hd.differentiableAt

end

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

/-- a derivative in the energy -/
theorem der_e {F : List Bool} {A₁ : KOp ν wx} {c : ℂ}
    (hj : IsJet (-2) 0 ((pe hα he).vw h F) ((p0 hα he).vw h F) A₁) (hc : Cst A₁)
    (hc' : KOp.tr A₁ i0 = e * c) : HasDerivAt (fun E => (vt h α E F).re) c.re e := by
  refine deriv_ray he.ne' (f := fun E => vt h α E F) ?_
  rw [← hc']
  exact der_jet h hα he (pe hα he) hj hc (f := fun x => vt h α ((1 + x) * e) F) (fun i => rfl)
    (by simp)

theorem tA_dE : HasDerivAt (fun E => tA h α E) (-tG h α e) e := by
  have P := p0 hα he
  have hj : IsJet (-2) 0 ((pe hα he).vw h [false]) (P.vw h [false])
      ((-e : ℂ) • P.vw h [false, false]) := by
    simpa [Par.vl, mul_assoc] using jet_e h hα he
  refine der_e h hα he hj ((cst_vw h hα he _).smul _) (c := -vt h α e [false, false]) ?_
  rw [KOp.tr_smul, P.tr_vw]; ring

theorem tW_dE : HasDerivAt (fun E => tW h α E) (-3 * tX h α e) e := by
  have P := p0 hα he
  have hj : IsJet (-2) 0 ((pe hα he).vw h [false, true, false, true, false, true])
      (P.vw h [false, true, false, true, false, true])
      ((-e : ℂ) • P.vw h [false, false, true, false, true, false, true]
        + (-e : ℂ) • P.vw h [false, true, false, false, true, false, true]
        + (-e : ℂ) • P.vw h [false, true, false, true, false, false, true]) := by
    have := jet_W h (jet_e h hα he)
    simpa [Par.vl, mul_assoc, add_mul] using this
  have t1 := P.tc_vw h (F := [false, false, true, false, true, false, true]) (by simp [ng, nv])
  have t2 := P.tc_vw h (F := [false, true, false, false, true, false, true]) (by simp [ng, nv])
  have t3 := P.tc_vw h (F := [false, true, false, true, false, false, true]) (by simp [ng, nv])
  have c1 := vt_cyc h hα he [false] [false, true, false, true, false, true] (by simp [nv])
    (by simp [ng])
  have c2 := vt_cyc h hα he [false, true, false] [false, true, false, true] (by simp [nv])
    (by simp [ng])
  have c3 := vt_cyc h hα he [false, true, false, true, false] [false, true] (by simp [nv])
    (by simp [ng])
  simp only [List.cons_append, List.nil_append] at c1 c2 c3
  have hd := der_e h hα he hj ((((cst_vw h hα he _).smul _).add
    ((cst_vw h hα he _).smul _)).add ((cst_vw h hα he _).smul _))
    (c := ((-3 : ℝ) : ℂ) * vt h α e [false, true, false, true, false, true, false]) (by
      rw [KOp.tr_add ((t1.smul _).add (t2.smul _)) (t3.smul _), KOp.tr_add (t1.smul _) (t2.smul _),
        KOp.tr_smul, KOp.tr_smul, KOp.tr_smul, P.tr_vw, P.tr_vw, P.tr_vw, c1, c2, c3]
      push_cast; ring)
  rwa [Complex.re_ofReal_mul] at hd

/-! ### `F` as a combination of traces -/

theorem tw_vt : tw h α e [none] = vt h α e [false] := by
  rw [← (pt hα he).tr_wd h _ (), ← (pt hα he).tr_vw h _ ()]; simp [Par.vl, Par.lt]

/-- the gauge identity -/
theorem gau_A : sA [(0, 1)] (La h α e 2) = -2 * tA h α e := by
  have h1 := gaT_zero h hα he 1 one_pos (m := 1) (ps := []) (by simp) (by simp)
  simp only [gaT, gp_nil, Finset.sum_range_one, List.map_nil, Tw, List.length_nil, List.length_cons,
    zero_add] at h1
  have h2 : sA [] (La h α e 1) = tA h α e := by
    change (tw h α e [none]).re = _
    rw [tw_vt h hα he]; rfl
  rw [h2] at h1
  norm_num at h1
  linarith

/-- `tr G = -∑ tr G∂ⱼ∂ⱼG + a tr GVG + E tr G²` -/
theorem split_A : tA h α e = -sA [(0, 0)] (La h α e 2) + α * tB h α e + e * tG h α e := by
  have P := pt hα he
  have h1 : ∀ j, KOp.W (-2) (P.Gr h * dj ν w1 j * dj ν w1 j * P.Gr h) := fun j =>
    ((((P.W_Gr h).mul (W_dj j)).mul (W_dj j)).mul (P.W_Gr h)).mono (by norm_num)
  have h2 : KOp.W (-2) (P.Gr h * Vr h w1 * P.Gr h) :=
    (((P.W_Gr h).mul (W_Vr h)).mul (P.W_Gr h)).mono (by norm_num)
  have h3 : KOp.W (-2) (P.Gr h * P.Gr h) := ((P.W_Gr h).mul (P.W_Gr h)).mono (by norm_num)
  have h4 := congrArg (fun A => (KOp.tr A ()).re) (Gr_split h hα he)
  have t1 := fun j => (h1 j).tc (by norm_num)
  have t2 := h2.tc (by norm_num)
  have t3 := h3.tc (by norm_num)
  have e1 : ∀ j, (KOp.tr (P.Gr h * dj ν w1 j * dj ν w1 j * P.Gr h) ()).re
      = La h α e 2 [(1, j), (1, j)] := fun j => by
    have := P.tr_wd h [none, some j, some j, none] ()
    simp only [Par.wd_cons, Par.wd_nil, Par.lt, mul_one] at this
    rw [mul_assoc, mul_assoc, this, tw_re]; rfl
  have e2 : (KOp.tr (P.Gr h * Vr h w1 * P.Gr h) ()).re = tB h α e := by
    have := P.tr_vw h [false, true, false] ()
    simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at this
    rw [mul_assoc, this]; rfl
  have e3 : (KOp.tr (P.Gr h * P.Gr h) ()).re = tG h α e := by
    have := P.tr_vw h [false, false] ()
    simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at this
    rw [this]; rfl
  have e4 : (KOp.tr (P.Gr h) ()).re = tA h α e := by
    have := P.tr_vw h [false] ()
    simp only [Par.vw_cons, Par.vw_nil, Par.vl, mul_one] at this
    rw [this]; rfl
  have e5 : ∀ j, La h α e 2 [(1, j), (1, j)] = La h α e 2 [(0, j), (0, j)] := fun j => by
    have := La_rot1 h hα he (m := 2) (L := [(1, j), (1, j)]) (by simp) (by simp)
    simpa using this
  rw [KOp.tr_add ((((((t1 0).add (t1 1)).add (t1 2)).add (t1 3)).neg).add (t2.smul _)) (t3.smul _),
    KOp.tr_add ((((t1 0).add (t1 1)).add (t1 2)).add (t1 3)).neg (t2.smul _), KOp.tr_neg,
    KOp.tr_add (((t1 0).add (t1 1)).add (t1 2)) (t1 3), KOp.tr_add ((t1 0).add (t1 1)) (t1 2),
    KOp.tr_add (t1 0) (t1 1), KOp.tr_smul, KOp.tr_smul] at h4
  simp only [Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, e1, e2, e3, e4, e5] at h4
  rw [h4]
  have e6 : sA [(0, 0)] (La h α e 2) = ∑ j : Fin 4, La h α e 2 [(0, j), (0, j)] := rfl
  rw [e6, Fin.sum_univ_four]

/-- **`F` as a combination of traces** -/
theorem Fh_eq : Fh h α e = -tA h α e - α * tB h α e - e * tG h α e := by
  have h1 := gau_A h hα he
  have h2 := split_A h hα he
  rw [Fh, h1]; linarith

end

end

end BeatLieb.D4.Nd
