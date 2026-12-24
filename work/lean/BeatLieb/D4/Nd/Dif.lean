module

public import BeatLieb.D4.Dif
public import BeatLieb.D4.Nd.Jet

/-!
# Derivatives of traces of words

* `La_ray`: derivative along the ray `(α, e) ↦ (1+x)(α, e)`.
* `La_en`: derivative in the energy.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-! ### Families that do not depend on the parameter -/

section
variable {J : Type} {w : Wt J}

/-- constant family -/
def Cst (A : KOp ν w) : Prop := ∀ a b, D4.Cst (A a b)

theorem cst_sum {ι : Type*} (S : Finset ι) {f : ι → D4.KOp w} (h : ∀ i ∈ S, D4.Cst (f i)) :
    D4.Cst (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using D4.Cst.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Cst.mul {A B : KOp ν w} (hA : Cst A) (hB : Cst B) : Cst (A * B) := fun a b => by
  rw [Matrix.mul_apply]
  exact cst_sum _ fun c _ => (hA a c).mul (hB c b)
theorem Cst.add {A B : KOp ν w} (hA : Cst A) (hB : Cst B) : Cst (A + B) := fun a b =>
  (hA a b).add (hB a b)
theorem Cst.smul {A : KOp ν w} (c : ℂ) (hA : Cst A) : Cst (c • A) := fun a b => (hA a b).smul c
theorem Cst.sub {A B : KOp ν w} (hA : Cst A) (hB : Cst B) : Cst (A - B) := fun a b =>
  (hA a b).sub (hB a b)
theorem Cst.di {d : D4.KOp w} (hd : D4.Cst d) : Cst (KOp.di d : KOp ν w) := fun a b => by
  rw [KOp.di_co]; split_ifs; exacts [hd, D4.Cst.zero]


theorem Cst.zero : Cst (0 : KOp ν w) := fun _ _ => D4.Cst.zero
theorem Cst.one : Cst (1 : KOp ν w) := by rw [← KOp.di_one]; exact Cst.di D4.Cst.one
theorem Cst.tr {A : KOp ν w} (hA : Cst A) (i i' : J) : KOp.tr A i = KOp.tr A i' := by
  exact Finset.sum_congr rfl fun a _ => (hA a a).tr i i'

theorem Cst.prod {l : Lt → KOp ν w} (hl : ∀ a, Cst (l a)) (F : List Lt) : Cst (F.map l).prod := by
  induction F with
  | nil => exact Cst.one
  | cons a F ih => rw [List.map_cons, List.prod_cons]; exact (hl a).mul ih

theorem Cst.dw {l d : Lt → KOp ν w} (hl : ∀ a, Cst (l a)) (hd : ∀ a, Cst (d a)) (F : List Lt) :
    Cst (dw l d F) := by
  induction F with
  | nil => exact Cst.zero
  | cons a F ih => exact ((hd a).mul (Cst.prod hl F)).add ((hl a).mul ih)

theorem Cst.dI {l : Lt → KOp ν w} (hl : ∀ a, Cst (l a)) (r : List Lt) (a : Lt) : Cst (dI l r a) := by
  cases a
  exacts [Cst.prod hl r, Cst.zero]
theorem Cst.dD (j : Fin 4) (a : Lt) : Cst (dD w j a : KOp ν w) := by
  cases a with
  | none => exact Cst.zero
  | some i =>
    have : (Nd.dD w j (some i) : KOp ν w) = if i = j then 1 else 0 := rfl
    rw [this]; split_ifs; exacts [Cst.one, Cst.zero]
theorem Cst.dN {l : Lt → KOp ν w} (hl : ∀ a, Cst (l a)) (a : Lt) : Cst (dN l a) := by
  cases a
  exacts [hl none, Cst.zero]

end

/-! ### Words with the same letters -/

section
variable {J : Type} {w : Wt J} {α e : J → ℝ} (P : Par w α e)


theorem W_comm_lt (a b : Lt) :
    KOp.W (od [a] + od [b] - 1) (P.lt h a * P.lt h b - P.lt h b * P.lt h a) := by
  cases a with
  | none =>
    cases b with
    | none => rw [sub_self]; exact KOp.W.zero _
    | some j =>
      have := (P.W_comm h j).neg
      rw [neg_sub] at this
      exact this.mono (by rw [od_none1, od_some1]; norm_num)
  | some i =>
    cases b with
    | none => exact (P.W_comm h i).mono (by rw [od_none1, od_some1]; norm_num)
    | some j => rw [Par.lt, Par.lt, dj_comm, sub_self]; exact KOp.W.zero _

/-- permuting the letters changes a word by an operator of lower order -/
theorem wd_perm {F F' : List Lt} (hF : F.Perm F') :
    od F = od F' ∧ KOp.W (od F - 1) (P.wd h F - P.wd h F') := by
  induction hF with
  | nil => exact ⟨rfl, by rw [sub_self]; exact KOp.W.zero _⟩
  | cons a _ ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [od_cons, h1, ← od_cons], ?_⟩
    rw [Par.wd_cons, Par.wd_cons, ← mul_sub, od_cons]
    have h3 : KOp.W (od [a]) (P.lt h a) := by simpa using P.W_wd h [a]
    exact (h3.mul h2).mono (by omega)
  | swap a b F =>
    have h1 := od_cons b (a :: F)
    have h2 := od_cons a F
    have h3 := od_cons a (b :: F)
    have h4 := od_cons b F
    refine ⟨by omega, ?_⟩
    simp only [Par.wd_cons, ← mul_assoc]
    rw [← sub_mul]
    exact ((W_comm_lt h P b a).mul (P.W_wd h F)).mono (by omega)
  | trans _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := ih1
    obtain ⟨h3, h4⟩ := ih2
    refine ⟨h1.trans h3, ?_⟩
    have h5 := h2.add (h4.mono (by omega))
    rwa [sub_add_sub_cancel] at h5

end

/-! ### The three families -/

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)


include hα he

/-- no dependence on `x` -/
theorem p0 : Par wx (fun _ => α) (fun _ => e) :=
  ⟨D4.p0 hα he⟩

/-- the ray `(1+x)(α, e)` -/
theorem pry : Par wx (fun x => (1 + x.1) * α) (fun x => (1 + x.1) * e) :=
  ⟨D4.pr hα he⟩

/-- the energy `(1+x)e` -/
theorem pe : Par wx (fun _ => α) (fun x => (1 + x.1) * e) :=
  ⟨D4.pe hα he⟩

theorem cst_lt (a : Lt) : Cst ((p0 hα he).lt h a) := by
  cases a with
  | none => exact fun _ _ => fun _ _ => rfl
  | some j => exact Cst.di fun _ _ => rfl

/-- the derivation for the ray: `G ↦ -G - ∑ G ∂ₐ∂ₐ G` -/
def dR (l : Lt → KOp ν wx) (a : Lt) : KOp ν wx :=
  (-1 : ℂ) • dN l a + ((((-1 : ℂ) • dI l (loop [0, 0]) a + (-1 : ℂ) • dI l (loop [1, 1]) a)
    + (-1 : ℂ) • dI l (loop [2, 2]) a) + (-1 : ℂ) • dI l (loop [3, 3]) a)

omit h in
theorem ce_jet : (pry hα he).ce ν = (p0 hα he).ce ν + X * (p0 hα he).ce ν := by
  have h0 : (D4.pr hα he).ce = (D4.p0 hα he).ce + D4.X * (D4.p0 hα he).ce :=
    D4.KOp.ext' (fun i p => by simp [D4.Par.ce, D4.KOp.cc, D4.X]; ring)
      (fun i p q => by simp [D4.Par.ce, D4.KOp.cc, D4.X, D4.KOp.mul_k])
      fun i p q => by simp [D4.Par.ce, D4.KOp.cc, D4.X, D4.KOp.mul_k1]
  have h0' := congrArg (KOp.di (ν := ν)) h0
  rwa [← KOp.di_add, ← KOp.di_mul] at h0'

theorem jet_ray (a : Lt) : IsJet (od [a]) 0 ((pry hα he).lt h a) ((p0 hα he).lt h a)
    (dR ((p0 hα he).lt h) a) := by
  cases a with
  | some j =>
    have : dR ((p0 hα he).lt h) (some j) = 0 := by simp [dR, dN, dI]
    rw [this]; exact IsJet.const (W_dj j)
  | none =>
    have hH : (pry hα he).Hr h = (p0 hα he).Hr h
        + X * ((p0 hα he).ca ν * Vr h wx + (p0 hα he).ce ν) + X * (X * 0) := by
      have h1 : (pry hα he).ca ν = (p0 hα he).ca ν + X * (p0 hα he).ca ν := by
        have h0 : (D4.pr hα he).ca = (D4.p0 hα he).ca + D4.X * (D4.p0 hα he).ca :=
          D4.KOp.ext' (fun i p => by simp [D4.Par.ca, D4.KOp.cc, D4.X]; ring)
            (fun i p q => by simp [D4.Par.ca, D4.KOp.cc, D4.X, D4.KOp.mul_k])
            fun i p q => by simp [D4.Par.ca, D4.KOp.cc, D4.X, D4.KOp.mul_k1]
        have h0' := congrArg (KOp.di (ν := ν)) h0
        rwa [← KOp.di_add, ← KOp.di_mul] at h0'
      have h2 : (pry hα he).ce ν = (p0 hα he).ce ν + X * (p0 hα he).ce ν := ce_jet hα he
      rw [Par.Hr, Par.Hr, h1, h2]
      simp only [mul_add, add_mul, mul_assoc, mul_zero]
      abel
    have hY : KOp.W 2 ((p0 hα he).ca ν * Vr h wx + (p0 hα he).ce ν) :=
      (((p0 hα he).W_ca.mul (W_Vr h)).mono (by norm_num)).add (p0 hα he).W_ce
    have h1 := IsJet.inv le_rfl ((p0 hα he).Hr_mul_Gr h) ((pry hα he).Gr_mul_Hr h)
      ((p0 hα he).W_Gr h) ((pry hα he).W_Gr h) hH (by simpa using hY) (KOp.W.zero _)
    have h2 : -((p0 hα he).Gr h * ((p0 hα he).ca ν * Vr h wx + (p0 hα he).ce ν)
        * (p0 hα he).Gr h) = dR ((p0 hα he).lt h) none := by
      have h3 : (p0 hα he).ca ν * Vr h wx + (p0 hα he).ce ν
          = (p0 hα he).Hr h + ∑ j, dj ν wx j * dj ν wx j := by rw [Par.Hr]; abel
      rw [h3, mul_add, (p0 hα he).Gr_mul_Hr, add_mul, one_mul, Fin.sum_univ_four]
      simp only [dR, dN, dI, loop, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.cons_append, List.nil_append, Par.lt, neg_smul, one_smul, mul_one, mul_add, add_mul,
        mul_assoc]
      abel
    rw [h2] at h1
    exact h1

theorem jet_en (a : Lt) : IsJet (od [a]) 0 ((pe hα he).lt h a) ((p0 hα he).lt h a)
    ((-e : ℂ) • dI ((p0 hα he).lt h) (loop []) a) := by
  cases a with
  | some j =>
    have : (-e : ℂ) • dI ((p0 hα he).lt h) (loop []) (some j) = 0 := by simp [dI]
    rw [this]; exact IsJet.const (W_dj j)
  | none =>
    have hce : (p0 hα he).ce ν = (e : ℂ) • (1 : KOp ν wx) := by
      have h0 : (D4.p0 hα he).ce = (e : ℂ) • (1 : D4.KOp wx) :=
        D4.KOp.ext' (fun i p => by rw [D4.KOp.smul_D]; simp [D4.Par.ce, D4.KOp.cc])
          (fun i p q => by rw [D4.KOp.smul_k]; simp [D4.Par.ce, D4.KOp.cc])
          fun i p q => by rw [D4.KOp.smul_k1]; simp [D4.Par.ce, D4.KOp.cc]
      have h0' := congrArg (KOp.di (ν := ν)) h0
      rwa [← KOp.di_smul, KOp.di_one] at h0'
    have hH : (pe hα he).Hr h = (p0 hα he).Hr h + X * (p0 hα he).ce ν + X * (X * 0) := by
      have h2 : (pe hα he).ce ν = (p0 hα he).ce ν + X * (p0 hα he).ce ν := ce_jet hα he
      have h1 : (pe hα he).ca ν = (p0 hα he).ca ν := rfl
      rw [Par.Hr, Par.Hr, h1, h2, mul_zero, mul_zero]
      abel
    have h1 := IsJet.inv le_rfl ((p0 hα he).Hr_mul_Gr h) ((pe hα he).Gr_mul_Hr h)
      ((p0 hα he).W_Gr h) ((pe hα he).W_Gr h) hH (by simpa using (p0 hα he).W_ce) (KOp.W.zero _)
    have h2 : -((p0 hα he).Gr h * (p0 hα he).ce ν * (p0 hα he).Gr h)
        = (-e : ℂ) • dI ((p0 hα he).lt h) (loop []) none := by
      rw [hce]
      simp [dI, loop, Par.lt]
    rw [h2] at h1
    exact h1

/-- **Derivative along the ray.** -/
theorem La_ray {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m) :
    HasDerivAt (fun x : ℝ => La h ((1 + x) * α) ((1 + x) * e) m L)
      (-(m * La h α e m L) - ∑ a : Fin 4, ∑ g ∈ Finset.range m,
        La h α e (m + 1) (L.map (aft g) ++ [(g + 1, a), (g + 1, a)])) 0 := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have ho : od (fo m L) ≤ -1 := by simp only [od, h1, h2.length_eq]; omega
  have hj := IsJet.word le_rfl (jet_ray h hα he) (fo m L)
  have i0 : Jx := ⟨0, by simp⟩
  have hc : ∀ a, Cst (dR ((p0 hα he).lt h) a) := fun a =>
    ((Cst.dN (cst_lt h hα he) a).smul _).add (((((Cst.dI (cst_lt h hα he) _ a).smul _).add
      ((Cst.dI (cst_lt h hα he) _ a).smul _)).add ((Cst.dI (cst_lt h hα he) _ a).smul _)).add
      ((Cst.dI (cst_lt h hα he) _ a).smul _))
  have hd := hj.deriv (f := fun x => tw h ((1 + x) * α) ((1 + x) * e) (fo m L))
    ((p0 hα he).tc_wd h ho) (by omega) (fun i => ((pry hα he).tr_wd h (fo m L) i).symm)
    (fun i => ((p0 hα he).tr_wd h (fo m L) i).trans (by simp))
    (fun i => (Cst.dw (cst_lt h hα he) hc (fo m L)).tr i i0)
  have hd' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  refine (hd'.congr_deriv ?_)
  change (KOp.tr (dw ((p0 hα he).lt h) (dR ((p0 hα he).lt h)) (fo m L)) i0).re = _
  have t : ∀ a : Fin 4, _ := fun a => tr_ins h (p0 hα he) (D := [a, a]) (F := fo m L)
    (by simp only [List.length_cons, List.length_nil]; push_cast; omega) i0
  have t0 : KOp.Tc (((nn (fo m L) : ℕ) : ℂ) • ((fo m L).map ((p0 hα he).lt h)).prod) :=
    ((p0 hα he).tc_wd h ho).smul _
  have e1 : dw ((p0 hα he).lt h) (dR ((p0 hα he).lt h)) (fo m L)
      = (-1 : ℂ) • (((nn (fo m L) : ℕ) : ℂ) • ((fo m L).map ((p0 hα he).lt h)).prod)
      + ((((-1 : ℂ) • dw ((p0 hα he).lt h) (dI ((p0 hα he).lt h) (loop [0, 0])) (fo m L)
      + (-1 : ℂ) • dw ((p0 hα he).lt h) (dI ((p0 hα he).lt h) (loop [1, 1])) (fo m L))
      + (-1 : ℂ) • dw ((p0 hα he).lt h) (dI ((p0 hα he).lt h) (loop [2, 2])) (fo m L))
      + (-1 : ℂ) • dw ((p0 hα he).lt h) (dI ((p0 hα he).lt h) (loop [3, 3])) (fo m L)) := by
    unfold dR
    rw [dw_add, dw_add, dw_add, dw_add, dw_smul, dw_smul, dw_smul, dw_smul, dw_smul, dw_G]
  rw [e1, KOp.tr_add (t0.smul _) (((((t 0).1.smul _).add ((t 1).1.smul _)).add
      ((t 2).1.smul _)).add ((t 3).1.smul _)),
    KOp.tr_add ((((t 0).1.smul _).add ((t 1).1.smul _)).add ((t 2).1.smul _)) ((t 3).1.smul _),
    KOp.tr_add (((t 0).1.smul _).add ((t 1).1.smul _)) ((t 2).1.smul _),
    KOp.tr_add ((t 0).1.smul _) ((t 1).1.smul _), KOp.tr_smul, KOp.tr_smul, KOp.tr_smul,
    KOp.tr_smul, KOp.tr_smul, KOp.tr_smul]
  have e2 : KOp.tr ((fo m L).map ((p0 hα he).lt h)).prod i0 = tw h α e (fo m L) :=
    (p0 hα he).tr_wd h (fo m L) i0
  have e3 : ∀ a : Fin 4, (KOp.tr (dw ((p0 hα he).lt h)
      (dI ((p0 hα he).lt h) (loop [a, a])) (fo m L)) i0).re
      = ∑ g ∈ Finset.range m, La h α e (m + 1) (L.map (aft g) ++ [(g + 1, a), (g + 1, a)]) :=
    fun a => by
      rw [(t a).2, h1]
      exact Finset.sum_congr rfl fun g _ => La_perm h hα he _ ((h2.map _).append_right _)
  simp only [neg_mul, one_mul, Complex.add_re, Complex.neg_re, e2, e3, h1, Fin.sum_univ_four]
  have e4 : ((m : ℂ) * tw h α e (fo m L)).re = m * La h α e m L := by
    have : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]; rfl
  rw [e4]; ring

/-- **Derivative in the energy.** -/
theorem La_en {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m) :
    HasDerivAt (fun x : ℝ => La h α ((1 + x) * e) m L)
      (-e * ∑ g ∈ Finset.range m, La h α e (m + 1) (L.map (aft g))) 0 := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have ho : od (fo m L) ≤ -1 := by simp only [od, h1, h2.length_eq]; omega
  have hj := IsJet.word le_rfl (jet_en h hα he) (fo m L)
  have i0 : Jx := ⟨0, by simp⟩
  have hd := hj.deriv (f := fun x => tw h α ((1 + x) * e) (fo m L))
    ((p0 hα he).tc_wd h ho) (by omega) (fun i => ((pe hα he).tr_wd h (fo m L) i).symm)
    (fun i => ((p0 hα he).tr_wd h (fo m L) i).trans (by simp))
    (fun i => (Cst.dw (cst_lt h hα he) (fun a => (Cst.dI (cst_lt h hα he) _ a).smul _)
      (fo m L)).tr i i0)
  have hd' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  refine (hd'.congr_deriv ?_)
  change (KOp.tr (dw ((p0 hα he).lt h) _ (fo m L)) i0).re = _
  have t := tr_ins h (p0 hα he) (D := []) (F := fo m L)
    (by simp only [List.length_nil]; push_cast; omega) i0
  rw [dw_smul, KOp.tr_smul]
  have e1 : (-e : ℂ) = ((-e : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, Complex.re_ofReal_mul, t.2, h1]
  congr 1
  refine Finset.sum_congr rfl fun g _ => La_perm h hα he _ ?_
  simpa using h2.map (aft g)

end

end

end BeatLieb.D4.Nd
