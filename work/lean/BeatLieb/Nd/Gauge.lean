module

public import BeatLieb.V2.Gauge
public import BeatLieb.Nd.Dif

/-!
# Gauge identities

The trace does not change under `p ↦ p + x eⱼ`. The first order in `x` gives
`∑ (one ∂ⱼ removed) + 2 ∑ (one G replaced by G∂ⱼG) = 0`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
open Complex (I)

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

theorem X_co (A : KOp ν wx) (a b : Fin ν) : (X * A : KOp ν wx) a b = V2.X * A a b :=
  KOp.di_mul_co _ _ _ _

/-- translation by `x eⱼ` -/
def sx (j : Fin 3) : KOp ν wx → KOp ν wx := KOp.sh (fun x : Jx => x.1 • ej j) (norm_shx j)

theorem sx_prod (j : Fin 3) (l : Lt → KOp ν wx) (F : List Lt) :
    sx j (F.map l).prod = (F.map fun a => sx j (l a)).prod := by
  induction F with
  | nil => exact KOp.sh_one
  | cons a F ih => simp only [List.map_cons, List.prod_cons, ← ih]; exact KOp.sh_mul _ _

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

/-- the derivation: `∂ᵢ ↦ 2πi δᵢⱼ`, `G ↦ 4πi G∂ⱼG` -/
def dS (j : Fin 3) (l : Lt → KOp ν wx) (a : Lt) : KOp ν wx :=
  (2 * π * I : ℂ) • (dD wx j a + (2 : ℂ) • dI l (loop [j]) a)

theorem jet_sh (j : Fin 3) (a : Lt) : IsJet (od [a]) 1 (sx j ((p0 hα he).lt h a))
    ((p0 hα he).lt h a) (dS j ((p0 hα he).lt h) a) := by
  cases a with
  | some i =>
    have hd : dS j ((p0 hα he).lt h) (some i)
        = KOp.di ((2 * π * I : ℂ) • if i = j then 1 else 0) := by
      have h1 : dS j ((p0 hα he).lt h) (some i)
          = (2 * π * I : ℂ) • ((if i = j then 1 else 0 : KOp ν wx) + (2 : ℂ) • 0) := rfl
      rw [h1, smul_zero, add_zero, ← KOp.di_smul]
      split_ifs
      · rw [KOp.di_one]
      · rw [KOp.di_zero]
    refine ⟨W_dj i, ?_, 0, KOp.W.zero _, ?_⟩
    · have h1 : V2.KOp.W 0 (if i = j then 1 else 0 : V2.KOp wx) := by
        split_ifs; exacts [V2.KOp.W.one, V2.KOp.W.zero _]
      have h0 : od [some i] - 1 = 0 := by rw [od_some1]; norm_num
      rw [h0, hd]
      exact KOp.W.di (h1.smul _)
    · have h0 : V2.sx j (V2.dj wx i) = V2.dj wx i
          + V2.X * ((2 * π * I : ℂ) • if i = j then 1 else 0) := by
        refine V2.KOp.ext' (fun x p => ?_) fun x p q => ?_
        · simp only [V2.sx, V2.KOp.sh_D, V2.dj, V2.KOp.dg_D,
            V2.KOp.add_D, V2.KOp.mul_D, V2.X, V2.KOp.cc, V2.KOp.smul_D, PiLp.add_apply,
            PiLp.smul_apply, ej_apply, smul_eq_mul]
          split_ifs <;> simp <;> ring
        · simp only [V2.sx, V2.KOp.sh_k, V2.dj, V2.KOp.dg_k,
            V2.KOp.add_k, V2.X, V2.KOp.cc_mul_k, V2.KOp.smul_k]
          split_ifs <;> simp
      rw [hd, mul_zero, mul_zero, add_zero]
      have h1 : sx j ((p0 hα he).lt h (some i)) = KOp.di (V2.sx j (V2.dj wx i)) := KOp.sh_di _
      rw [h1, h0, ← KOp.di_add, ← KOp.di_mul]
      rfl
  | none =>
    have hc : ∀ c : ℂ, KOp.W 0 (c • (1 : KOp ν wx)) := fun c => KOp.W.one.smul c
    have hH : sx j ((p0 hα he).Hr h) = (p0 hα he).Hr h
        + X * ((-4 * π * I : ℂ) • dj ν wx j) + X * (X * ((4 * π ^ 2 : ℂ) • 1)) := by
      have hs : ((-4 * π * I : ℂ) • dj ν wx j) = KOp.di ((-4 * π * I : ℂ) • V2.dj wx j) :=
        KOp.di_smul _ _
      have hs' : ((4 * π ^ 2 : ℂ) • (1 : KOp ν wx)) = KOp.di ((4 * π ^ 2 : ℂ) • 1) := by
        rw [← KOp.di_one, KOp.di_smul]
      have hsx : ∀ (A : KOp ν wx) (a b : Fin ν), sx j A a b = V2.sx j (A a b) := fun _ _ _ => rfl
      rw [hs, hs']
      refine KOp.ext' (fun a b x p => ?_) fun a b x p q => ?_
      · have h1 : ‖p + x.1 • ej j‖ ^ 2 = ‖p‖ ^ 2 + 2 * (x.1 * p j) + x.1 ^ 2 := by
          have h2 : ‖ej j‖ = 1 := by simp [ej]
          rw [norm_add_sq_real, inner_smul_right, inner_ej, norm_smul, h2, mul_one,
            Real.norm_eq_abs, sq_abs]
        rw [hsx, Matrix.add_apply, Matrix.add_apply, X_co, X_co, X_co, KOp.di_co, KOp.di_co]
        by_cases hab : a = b
        · simp only [ite_eq_left hab, V2.sx, V2.KOp.sh_D, Par.Hr_D, V2.KOp.add_D, V2.KOp.mul_D,
            V2.X, V2.KOp.cc, V2.KOp.dg_D, V2.KOp.smul_D, V2.dj, V2.KOp.one_D, mul_pow, h1]
          push_cast
          linear_combination (8 * π ^ 2 * (x.1 : ℂ) * (p j : ℂ)) * Complex.I_sq
        · simp only [ite_eq_right hab, V2.sx, V2.KOp.sh_D, Par.Hr_D, V2.KOp.add_D, V2.KOp.mul_D,
            V2.KOp.zero_D, mul_zero, add_zero]
      · rw [hsx, Matrix.add_apply, Matrix.add_apply, X_co, X_co, X_co, KOp.di_co, KOp.di_co]
        by_cases hab : a = b
        · simp only [ite_eq_left hab, V2.sx, V2.KOp.sh_k, Par.Hr_k, V2.KOp.add_k, V2.X,
            V2.KOp.cc_mul_k, V2.KOp.smul_k, V2.dj, V2.KOp.dg_k, V2.KOp.one_k,
            add_sub_add_right_eq_sub, mul_zero, add_zero]
        · simp only [ite_eq_right hab, V2.sx, V2.KOp.sh_k, Par.Hr_k, V2.KOp.add_k, V2.X,
            V2.KOp.cc_mul_k, V2.KOp.zero_k, add_sub_add_right_eq_sub, mul_zero, add_zero]
    have h0 : sx j ((p0 hα he).Gr h) * sx j ((p0 hα he).Hr h) = 1 := by
      have := congrArg (sx j) ((p0 hα he).Gr_mul_Hr h)
      rw [sx, KOp.sh_mul, KOp.sh_one] at this
      exact this
    have hW : KOp.W (-2) (sx j ((p0 hα he).Gr h)) := by
      intro a b
      have h1 := (p0 hα he).W_Gr h a b
      refine ⟨?_, ?_⟩
      · obtain ⟨C, hC, h2⟩ := h1.1
        refine ⟨C * 2 ^ 2, by positivity, fun i p => (h2 i _).trans ?_⟩
        rw [mul_assoc, mul_comm (2 ^ 2)]
        exact mul_le_mul_of_nonneg_left (KOp.lam_shift (norm_shx j) (-2) i p) hC
      · intro N
        obtain ⟨C, hC, h2⟩ := h1.2 N
        refine ⟨C * 2 ^ 4, by positivity, fun i p q => ?_⟩
        have h3 := h2 i (p + i.1 • ej j) (q + i.1 • ej j)
        rw [add_sub_add_right_eq_sub] at h3
        refine h3.trans ?_
        rw [mul_assoc, mul_comm (2 ^ 4)]
        exact mul_le_mul_of_nonneg_left (KOp.lam_shift (norm_shx j) (-2 - 2) i q) hC
    have h1 := IsJet.inv (ε := 1) (by norm_num) ((p0 hα he).Hr_mul_Gr h) h0
      ((p0 hα he).W_Gr h) hW hH ((W_dj j).smul _) (((KOp.W.one).smul _).mono (by norm_num))
    have h2 : -((p0 hα he).Gr h * ((-4 * π * I : ℂ) • dj ν wx j) * (p0 hα he).Gr h)
        = dS j ((p0 hα he).lt h) none := by
      have h3 : (2 * π * I : ℂ) * 2 = -(-4 * π * I) := by ring
      have h4 : dS j ((p0 hα he).lt h) none
          = (2 * π * I : ℂ) • ((2 : ℂ) • ((p0 hα he).Gr h * (dj ν wx j * (p0 hα he).Gr h))) := by
        simp only [dS, dD, dI, loop, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.cons_append, List.nil_append, Par.lt, mul_one, zero_add]
      rw [h4, smul_smul, h3, neg_smul, mul_smul_comm, smul_mul_assoc,
        mul_assoc ((p0 hα he).Gr h) (dj ν wx j)]
    rw [h2] at h1
    exact h1

theorem dS_split (j : Fin 3) (F : List Lt) :
    dw ((p0 hα he).lt h) (dS j ((p0 hα he).lt h)) F
      = (2 * π * I : ℂ) • (dw ((p0 hα he).lt h) (dD wx j) F
        + (2 : ℂ) • dw ((p0 hα he).lt h) (dI ((p0 hα he).lt h) (loop [j])) F) := by
  unfold dS
  rw [dw_smul, dw_add, dw_smul]

theorem cst_dS (j : Fin 3) (F : List Lt) :
    Cst (dw ((p0 hα he).lt h) (dS j ((p0 hα he).lt h)) F) :=
  Cst.dw (cst_lt h hα he) (fun a => ((Cst.dD j a).add ((Cst.dI (cst_lt h hα he) _ a).smul _)).smul _) F

/-- the left side of the gauge identity for one index `j` and one index assignment -/
def gau (α e : ℝ) (j : Fin 3) (m : ℕ) (L : Gl) : ℝ :=
  dl j L (La h α e m) + 2 * ∑ g ∈ Finset.range m, La h α e (m + 1) (L.map (aft g) ++ [(g + 1, j)])

theorem gau_eq (j : Fin 3) {m : ℕ} {L : Gl} (hm : L.length + 1 ≤ 2 * m) (hL : ∀ x ∈ L, x.1 ≤ m)
    (i : Jx) : KOp.Tc (dw ((p0 hα he).lt h) (dS j ((p0 hα he).lt h)) (fo m L)) ∧
      KOp.tr (dw ((p0 hα he).lt h) (dS j ((p0 hα he).lt h)) (fo m L)) i
        = (2 * π * I : ℂ) * (KOp.tr (dw ((p0 hα he).lt h) (dD wx j) (fo m L)) i
        + 2 * KOp.tr (dw ((p0 hα he).lt h) (dI ((p0 hα he).lt h) (loop [j])) (fo m L)) i) ∧
      (KOp.tr (dw ((p0 hα he).lt h) (dD wx j) (fo m L)) i
        + 2 * KOp.tr (dw ((p0 hα he).lt h) (dI ((p0 hα he).lt h) (loop [j])) (fo m L)) i).re
        = gau h α e j m L := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have ho : od (fo m L) ≤ -1 := by simp only [od, h1, h2.length_eq]; omega
  have t1 := tr_del h (p0 hα he) (j := j) ho i
  have t2 := tr_ins h (p0 hα he) (D := [j]) (F := fo m L)
    (by simp only [List.length_cons, List.length_nil]; push_cast; omega) i
  refine ⟨?_, ?_, ?_⟩
  · rw [dS_split h hα he]; exact (t1.1.add (t2.1.smul _)).smul _
  · rw [dS_split h hα he, KOp.tr_smul, KOp.tr_add t1.1 (t2.1.smul _), KOp.tr_smul]
  · have h3 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.add_re, h3, Complex.re_ofReal_mul, t1.2, t2.2, h1, gau,
      dl_perm (PI_La h hα he m) j h2]
    congr 2
    exact Finset.sum_congr rfl fun g _ => La_perm h hα he _ ((h2.map _).append_right _)

/-- **Gauge identity**, difference of two words with the same letters -/
theorem gau_sub (j : Fin 3) {m : ℕ} {L L' : Gl} (hm : L.length + 1 ≤ 2 * m)
    (hL : ∀ x ∈ L, x.1 ≤ m) (hL' : ∀ x ∈ L', x.1 ≤ m) (hLL : (fo m L).Perm (fo m L')) :
    gau h α e j m L = gau h α e j m L' := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  obtain ⟨h1', h2'⟩ := fo_spec m L' hL'
  have ho : od (fo m L) ≤ -1 := by simp only [od, h1, h2.length_eq]; omega
  obtain ⟨p1, p2⟩ := wd_perm h (p0 hα he) hLL
  have hm' : L'.length + 1 ≤ 2 * m := by
    simp only [od, h1, h2.length_eq, h1', h2'.length_eq] at p1; omega
  have i0 : Jx := ⟨0, by simp⟩
  obtain ⟨c1, c2, c3⟩ := gau_eq h hα he j hm hL i0
  obtain ⟨c1', c2', c3'⟩ := gau_eq h hα he j hm' hL' i0
  have j1 := IsJet.word (by norm_num : (0 : ℤ) ≤ 1) (jet_sh h hα he j) (fo m L)
  have j2 := IsJet.word (by norm_num : (0 : ℤ) ≤ 1) (jet_sh h hα he j) (fo m L')
  rw [← p1] at j2
  rw [← sx_prod] at j1 j2
  have j3 := j1.sub j2
  have hT : KOp.Tc ((p0 hα he).wd h (fo m L) - (p0 hα he).wd h (fo m L')) := p2.tc (by omega)
  have hS : sx j ((fo m L).map ((p0 hα he).lt h)).prod - sx j ((fo m L').map ((p0 hα he).lt h)).prod
      = sx j ((p0 hα he).wd h (fo m L) - (p0 hα he).wd h (fo m L')) := (KOp.sh_sub _ _).symm
  rw [hS] at j3
  have hcst : Cst ((p0 hα he).wd h (fo m L) - (p0 hα he).wd h (fo m L')) :=
    (Cst.prod (cst_lt h hα he) _).sub (Cst.prod (cst_lt h hα he) _)
  have hd := j3.deriv
    (f := fun _ => KOp.tr ((p0 hα he).wd h (fo m L) - (p0 hα he).wd h (fo m L')) i0)
    hT (by omega) (fun i => ((KOp.tr_sh _ i).trans (hcst.tr i i0)).symm) (fun i => hcst.tr i i0)
    (fun i => ((cst_dS h hα he j _).sub (cst_dS h hα he j _)).tr i i0)
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) _)
  rw [KOp.tr_sub c1 c1', c2, c2', ← mul_sub] at h0
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  have h3 := (mul_eq_zero.mp h0).resolve_left hpi
  have h4 := congrArg Complex.re h3
  rw [Complex.sub_re, c3, c3', Complex.zero_re] at h4
  linarith

/-- **Gauge identity** for words of order `≤ -2` -/
theorem gau_zero (j : Fin 3) {m : ℕ} {L : Gl} (hm : L.length + 2 ≤ 2 * m)
    (hL : ∀ x ∈ L, x.1 ≤ m) : gau h α e j m L = 0 := by
  obtain ⟨h1, h2⟩ := fo_spec m L hL
  have ho : od (fo m L) ≤ -2 := by simp only [od, h1, h2.length_eq]; omega
  have i0 : Jx := ⟨0, by simp⟩
  obtain ⟨c1, c2, c3⟩ := gau_eq h hα he j (by omega) hL i0
  have j1 := IsJet.word (by norm_num : (0 : ℤ) ≤ 1) (jet_sh h hα he j) (fo m L)
  rw [← sx_prod] at j1
  have hcst : Cst ((fo m L).map ((p0 hα he).lt h)).prod := Cst.prod (cst_lt h hα he) _
  have hd := j1.deriv (f := fun _ => KOp.tr ((fo m L).map ((p0 hα he).lt h)).prod i0)
    ((p0 hα he).tc_wd h ho) (by omega)
    (fun i => ((KOp.tr_sh _ i).trans (hcst.tr i i0)).symm) (fun i => hcst.tr i i0)
    (fun i => (cst_dS h hα he j _).tr i i0)
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) _)
  rw [c2] at h0
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  rw [← c3, (mul_eq_zero.mp h0).resolve_left hpi, Complex.zero_re]

end

end

end BeatLieb.V2.Nd
