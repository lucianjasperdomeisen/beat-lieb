module

public import BeatLieb.V2.Gram
public import BeatLieb.Nd.Form

/-!
# Word expansion of the squares

`gr_eq` identifies the combination `gr T k F μ ρ` of values of the functional on words with the bilinear
form on matrices of operators, contracted with the tensor kernel. `gr_pos`: squares are nonnegative.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (E : ℝ)

/-- a word as an operator of order `s`, zero if its order is larger -/
def wo (s : ℤ) (F : List Lt) : Ws ν s :=
  if hF : od F ≤ s then ⟨(pt hα he).wd h F, ((pt hα he).W_wd h F).mono hF⟩ else 0

theorem wo_val {s : ℤ} {F : List Lt} (hF : od F ≤ s) : (wo h hα he s F).1 = (pt hα he).wd h F := by
  rw [wo, dite_eq_left hF]

theorem Ph_wo {s : ℤ} {M N F F' : List Lt} (hs : 2 * s + od M + od N ≤ -2) (hF : od F ≤ s)
    (hF' : od F' ≤ s) : Ph h hα he s M N hs (wo h hα he s F) (wo h hα he s F')
      = (-1) ^ (gl F').length * (tw h α e (F ++ (M ++ (F'.reverse ++ N)))).re := by
  rw [Ph_apply, wo_val h hα he hF, wo_val h hα he hF', Par.star_wd]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [KOp.tr_smul, ← Par.wd_append, ← Par.wd_append, ← Par.wd_append, Par.tr_wd]
  have h3 : ((-1 : ℂ) ^ (gl F').length) = (((-1) ^ (gl F').length : ℝ) : ℂ) := by push_cast; rfl
  rw [h3, Complex.re_ofReal_mul]
  simp only [List.append_assoc]

/-- the same for words given by gap lists -/
theorem Ph_fo {s : ℤ} {M : List Lt} {l t t' : ℕ} {L L' : Gl}
    (hs : 2 * s + od M + od (List.replicate l none) ≤ -2)
    (hL : ∀ x ∈ L, x.1 ≤ t) (hL' : ∀ x ∈ L', x.1 ≤ t') (ho : (L.length : ℤ) - 2 * t ≤ s)
    (ho' : (L'.length : ℤ) - 2 * t' ≤ s) :
    Ph h hα he s M (List.replicate l none) hs (wo h hα he s (fo t L)) (wo h hα he s (fo t' L'))
      = (-1) ^ L'.length * La h α e (t + nn M + t' + l)
        (L ++ (L'.map (fun x => (t + nn M + (t' - x.1), x.2)) ++ (gl M).map fun x => (x.1 + t, x.2))) := by
  obtain ⟨h1, h2⟩ := fo_spec t L hL
  obtain ⟨h1', h2'⟩ := fo_spec t' L' hL'
  obtain ⟨h3, h4⟩ := gl_reverse (fo t' L')
  rw [Ph_wo h hα he hs (by rw [od, h1, h2.length_eq]; omega) (by rw [od, h1', h2'.length_eq]; omega),
    h2'.length_eq, tw_re]
  have e1 : nn (fo t L ++ (M ++ ((fo t' L').reverse ++ List.replicate l none)))
      = t + nn M + t' + l := by
    simp only [nn_append, h1, h4, h1', (gl_rep l).2]; ring
  rw [e1]
  congr 1
  refine La_perm h hα he _ ?_
  simp only [gl_append, (gl_rep l).1, List.map_nil, List.append_nil, h1, List.map_append, List.map_map]
  refine h2.append (List.perm_append_comm.trans (List.Perm.append_right _ ?_))
  refine ((h3.trans (h2'.map _)).map _).trans (List.Perm.of_eq ?_)
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, h1']
  congr 1; ring

/-- the forms on words -/
theorem ph_fo (hE : E ≠ 0) {F : Fm} {t t' : ℕ} {L L' : Gl} (hL : ∀ x ∈ L, x.1 ≤ t)
    (hL' : ∀ x ∈ L', x.1 ≤ t') (ho : (L.length : ℤ) - 2 * t ≤ F.s)
    (ho' : (L'.length : ℤ) - 2 * t' ≤ F.s) :
    Fm.ph h hα he E F (wo h hα he F.s (fo t L)) (wo h hα he F.s (fo t' L'))
      = (-1) ^ L'.length * (F.mid.map fun x => (x.1 : ℝ) *
        (E ^ (x.2.1 + F.l) * E⁻¹ ^ (lpP t x.2.2).length
          * sA (lpP t x.2.2) fun K => La h α e (t + x.2.1 + t' + F.l)
            (L ++ (L'.map (fun x' => (t + x.2.1 + (t' - x'.1), x'.2)) ++ K)))).sum := by
  cases F with
  | u r l =>
    have h1 := Ph_fo h hα he (s := (r : ℤ) + l - 1) (M := List.replicate r none) (l := l)
      (by rw [od_rep, od_rep]; omega) hL hL' ho ho'
    rw [(gl_rep r).1, (gl_rep r).2] at h1
    refine (congrArg (fun y => E ^ (r + l) * y) h1).trans ?_
    simp only [Fm.mid, Fm.l, lpP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sA,
      List.length_nil, pow_zero, Int.cast_one]
    ring
  | V =>
    have h1 := Ph_fo h hα he (s := 0) (M := [none]) (l := 0) (by decide) hL hL' ho ho'
    have h2 := Ph_fo h hα he (s := 0) (M := [none, none]) (l := 0) (by decide) hL hL' ho ho'
    have h3 := fun a : Fin 3 => Ph_fo h hα he (s := 0) (M := [none, some a, some a, none]) (l := 0)
      (od_loop a) hL hL' ho ho'
    have e1 : ∀ a : Fin 3, (gl [none, some a, some a, none]).map (fun x => (x.1 + t, x.2))
        = [(t + 1, a), (t + 1, a)] := by
      intro a
      simp only [gl, up, List.map_cons, List.map_nil]
      rw [add_comm]
    refine (V_ph h hα he E _ _).trans ?_
    simp only [List.replicate_zero] at h1 h2 h3
    change E * (Ph h hα he 0 [none] [] _ (wo h hα he 0 (fo t L)) (wo h hα he 0 (fo t' L'))
      - E * Ph h hα he 0 [none, none] [] _ (wo h hα he 0 (fo t L)) (wo h hα he 0 (fo t' L'))
      + ∑ a : Fin 3, Ph h hα he 0 [none, some a, some a, none] [] _ (wo h hα he 0 (fo t L))
        (wo h hα he 0 (fo t' L'))) = _
    rw [h1, h2, Finset.sum_congr rfl fun a _ => h3 a]
    simp only [e1]
    simp only [Fm.mid, Fm.l, lpP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sA,
      List.length_nil, List.length_cons, pow_zero, Int.cast_one, Int.cast_neg, gl, nn,
      ← Finset.mul_sum]
    set S := ∑ a : Fin 3, La h α e _ _
    have h4 : E ^ 2 * E⁻¹ = E := by field_simp
    linear_combination (-(-1) ^ L'.length * S) * h4

/-! ### The word expansion -/

/-- the operators of a monomial -/
def Xo (s : ℤ) (μ : Mo) (I : List (Fin 3)) : Ws ν s :=
  sP μ.e fun L => (E ^ μ.t * (√E)⁻¹ ^ (μ.f.length + 2 * μ.e.length)) •
    wo h hα he s (fo μ.t (μ.f.zip I ++ L))

theorem ph_sP (F : Fm) (ps qs : List (ℕ × ℕ)) (f g : Gl → Ws ν F.s) :
    Fm.ph h hα he E F (sP ps f) (sP qs g)
      = sA ps fun L => sA qs fun L' => Fm.ph h hα he E F (f L) (g L') := by
  have h1 := map_sP ((Fm.ph h hα he E F).flip (sP qs g)).toAddMonoidHom ps f
  have h2 := fun L => map_sP (Fm.ph h hα he E F (f L)).toAddMonoidHom qs g
  rw [sP_eq] at h1
  refine h1.trans ?_
  congr 1; funext L
  exact (h2 L).trans (sP_eq _ _)

theorem ph_Xo (hE : 0 < E) {F : Fm} {k : Kd} {μ ρ : Mo} (hμ : μ.ok k F) (hρ : ρ.ok k F)
    {I K : List (Fin 3)} (hI : I.length = k.n) (hK : K.length = k.n) :
    Fm.ph h hα he E F (Xo h hα he E F.s μ I) (Xo h hα he E F.s ρ K)
      = (-1) ^ k.n * (F.mid.map fun x => (x.1 : ℝ) * (E ^ (μ.t + x.2.1 + ρ.t + F.l)
        * E⁻¹ ^ ((bp μ ρ x.2.1 x.2.2).length + k.n)
        * sA (bp μ ρ x.2.1 x.2.2) fun L => La h α e (μ.t + x.2.1 + ρ.t + F.l)
          (L ++ (slt μ ρ x.2.1).zip (I ++ K)))).sum := by
  rw [Xo, Xo, ph_sP]
  simp only [sA_bp, ← sA_mul, ← sA_lsum]
  refine sA_congr fun L hL1 hL2 => sA_congr fun L' hL1' hL2' => ?_
  have e1 : ∀ x ∈ μ.f.zip I ++ L, x.1 ≤ μ.t := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hμ.gf _ (zip_fst_mem hx)
    · obtain ⟨p, hp, hp'⟩ := hL2 x hx
      have := hμ.ge p hp
      omega
  have e2 : ∀ x ∈ ρ.f.zip K ++ L', x.1 ≤ ρ.t := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hρ.gf _ (zip_fst_mem hx)
    · obtain ⟨p, hp, hp'⟩ := hL2' x hx
      have := hρ.ge p hp
      omega
  have l1 : (μ.f.zip I ++ L).length = k.n + 2 * μ.e.length := by
    rw [List.length_append, List.length_zip, hμ.f, hI, hL1, Nat.min_self]
  have l2 : (ρ.f.zip K ++ L').length = k.n + 2 * ρ.e.length := by
    rw [List.length_append, List.length_zip, hρ.f, hK, hL1', Nat.min_self]
  have h1 := ph_fo h hα he E hE.ne' (F := F) e1 e2 (by rw [l1]; exact hμ.o) (by rw [l2]; exact hρ.o)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h1, l2, hμ.f, hρ.f]
  simp only [← lsum_mul]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  have h2 : ∀ K', (μ.f.zip I ++ L ++ ((ρ.f.zip K ++ L').map
      (fun x' => (μ.t + x.2.1 + (ρ.t - x'.1), x'.2)) ++ K')).Perm
      (L ++ (L'.map (fun x' => (μ.t + x.2.1 + (ρ.t - x'.1), x'.2)) ++ K')
        ++ (slt μ ρ x.2.1).zip (I ++ K)) := by
    intro K'
    rw [slt, List.zip_append (by rw [hμ.f, hI]), zip_map_fst, List.map_append,
      List.perm_iff_count]
    intro a
    simp only [List.count_append]
    ring
  simp only [fun K' => La_perm h hα he (μ.t + x.2.1 + ρ.t + F.l) (h2 K'), ← sA_mul]
  congr 1; funext K'
  have h3 := scal E hE μ.t ρ.t μ.e.length ρ.e.length k.n x.2.1 F.l
  have h4 : (bp μ ρ x.2.1 x.2.2).length + k.n
      = μ.e.length + ρ.e.length + k.n + (lpP μ.t x.2.2).length := by
    simp only [bp, List.length_append, List.length_map]; ring
  have h5 : (-1 : ℝ) ^ (k.n + 2 * ρ.e.length) = (-1) ^ k.n := by
    rw [pow_add, pow_mul]; simp
  rw [h4, pow_add E⁻¹, h5, ← mul_assoc (E ^ (μ.t + x.2.1 + ρ.t + F.l)), ← h3]
  ring

include hα he in
theorem gr_ker {F : Fm} {k : Kd} {μ ρ : Mo} (hμ : μ.ok k F) (hρ : ρ.ok k F) :
    gr (Tw h α E e) k F μ ρ = (-1) ^ k.n * (F.mid.map fun x => (x.1 : ℝ) *
      (E ^ (μ.t + x.2.1 + ρ.t + F.l) * E⁻¹ ^ ((bp μ ρ x.2.1 x.2.2).length + k.n)
        * sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) * sA (bp μ ρ x.2.1 x.2.2)
          fun L => La h α e (μ.t + x.2.1 + ρ.t + F.l) (L ++ (slt μ ρ x.2.1).zip (I ++ K)))).sum := by
  rw [gr]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun x hx => congrArg _ ?_))
  have hs : (slt μ ρ x.2.1).length = 2 * k.n := by
    rw [slt, List.length_append, List.length_map, hμ.f, hρ.f, two_mul]
  rw [← contr_sA k (PI_La h hα he _) hs, ← lsum_mul]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  have hl : (gwp μ ρ x.2.1 x.2.2 y.2).length = (bp μ ρ x.2.1 x.2.2).length + k.n := by
    rw [gwp_eq, List.length_append, List.length_map, ker_length k y hy]
  have hg : ∀ p ∈ gwp μ ρ x.2.1 x.2.2 y.2,
      p.1 ≤ μ.t + x.2.1 + ρ.t + F.l ∧ p.2 ≤ μ.t + x.2.1 + ρ.t + F.l := by
    intro p hp
    rw [gwp_eq, List.mem_append] at hp
    rcases hp with hp | hp
    · exact bp_le hμ hx p hp
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨getD_le (slt_le hμ _) _, getD_le (slt_le hμ _) _⟩
  have hb := bp_len hμ hρ hx
  rw [Tw, List.length_map, hl, sA_map (fun g => g % (μ.t + x.2.1 + ρ.t + F.l)), ← gwp_eq,
    sA_congr (g := La h α e (μ.t + x.2.1 + ρ.t + F.l)) fun L hL1 hL2 => (La_mod h hα he
      (by rw [hL1, hl]; omega) fun z hz => by
        obtain ⟨p, hp, hp'⟩ := hL2 z hz
        have := hg p hp
        omega).symm]
  ring

theorem gr_eq (hE : 0 < E) {F : Fm} {k : Kd} {μ ρ : Mo} (hμ : μ.ok k F) (hρ : ρ.ok k F) :
    gr (Tw h α E e) k F μ ρ = sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) *
      Fm.ph h hα he E F (Xo h hα he E F.s μ I) (Xo h hα he E F.s ρ K) := by
  rw [gr_ker h hα he E hμ hρ]
  have h1 : ∀ I : List (Fin 3), I.length = k.n → ∀ K : List (Fin 3), K.length = k.n →
      (k.pro I K : ℝ) * Fm.ph h hα he E F (Xo h hα he E F.s μ I) (Xo h hα he E F.s ρ K)
      = (-1) ^ k.n * (F.mid.map fun x => (x.1 : ℝ) * (E ^ (μ.t + x.2.1 + ρ.t + F.l)
        * E⁻¹ ^ ((bp μ ρ x.2.1 x.2.2).length + k.n) * ((k.pro I K : ℝ)
        * sA (bp μ ρ x.2.1 x.2.2) fun L => La h α e (μ.t + x.2.1 + ρ.t + F.l)
          (L ++ (slt μ ρ x.2.1).zip (I ++ K))))).sum := by
    intro I hI K hK
    rw [ph_Xo h hα he E hE hμ hρ hI hK, mul_left_comm, ← lsum_mul]
    congr 3
    funext x
    ring
  rw [sI_congr fun I hI => sI_congr (h1 I hI)]
  simp only [sI_mul, sI_lsum]

end

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (E : ℝ)

theorem wd_sym (F : List Lt) (a b : Fin ν) (i : Unit) (p : E3) : (((pt hα he).wd h F a b).a i).D p
    = sym (dsy p) (gs e p) F * if a = b then 1 else 0 := by
  induction F generalizing a with
  | nil =>
    rw [Par.wd_nil, Matrix.one_apply, sym, one_mul]
    split_ifs <;> rfl
  | cons c F ih =>
    rw [Par.wd_cons]
    cases c with
    | none =>
      rw [Matrix.mul_apply, sum_D]
      simp only [V2.KOp.mul_D, ih, Par.lt, Par.Gr_D, sym]
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left rfl]; ring
      · intro x _ hx; rw [ite_eq_right (Ne.symm hx), zero_mul]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    | some j =>
      have h1 : ((pt hα he).lt h (some j) * (pt hα he).wd h F) a b
          = V2.dj w1 j * (pt hα he).wd h F a b := KOp.di_mul_co _ _ _ _
      rw [h1, V2.KOp.mul_D, ih, sym, mul_assoc]; rfl

/-- the multiplication part at `p` -/
def Dp (s : ℤ) (p : E3) (a b : Fin ν) : Ws ν s →ₗ[ℝ] ℂ where
  toFun A := ((A.1 a b).a ()).D p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Dp_Xo {F : Fm} {k : Kd} {μ : Mo} (hμ : μ.ok k F) {I : List (Fin 3)} (hI : I.length = k.n)
    (p : E3) (a b : Fin ν) : Dp F.s p a b (Xo h hα he E F.s μ I)
      = (E ^ μ.t * (√E)⁻¹ ^ (k.n + 2 * μ.e.length) : ℝ) * (gs e p ^ μ.t
        * (∑ j, dsy p j ^ 2) ^ μ.e.length) * (I.map (dsy p)).prod * if a = b then 1 else 0 := by
  have h1 := map_sP (Dp F.s p a b).toAddMonoidHom μ.e fun L =>
    (E ^ μ.t * (√E)⁻¹ ^ (μ.f.length + 2 * μ.e.length)) • wo h hα he F.s (fo μ.t (μ.f.zip I ++ L))
  refine h1.trans ?_
  rw [sP_congr (g := fun L => ((E ^ μ.t * (√E)⁻¹ ^ (k.n + 2 * μ.e.length) : ℝ) * gs e p ^ μ.t
    * (I.map (dsy p)).prod * if a = b then 1 else 0) * (L.map fun x => dsy p x.2).prod), sP_prod]
  · ring
  · intro L hL1 hL2
    have e1 : ∀ x ∈ μ.f.zip I ++ L, x.1 ≤ μ.t := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hμ.gf _ (zip_fst_mem hx)
      · obtain ⟨p, hp, hp'⟩ := hL2 x hx
        have := hμ.ge p hp
        omega
    have l1 : (μ.f.zip I ++ L).length = k.n + 2 * μ.e.length := by
      rw [List.length_append, List.length_zip, hμ.f, hI, hL1, Nat.min_self]
    obtain ⟨h2, h3⟩ := fo_spec μ.t _ e1
    have h4 : od (fo μ.t (μ.f.zip I ++ L)) ≤ F.s := by
      rw [od, h2, h3.length_eq, l1]; exact hμ.o
    change (Dp F.s p a b) ((E ^ μ.t * (√E)⁻¹ ^ (μ.f.length + 2 * μ.e.length)) •
      wo h hα he F.s (fo μ.t (μ.f.zip I ++ L))) = _
    rw [map_smul]
    have h5 : Dp F.s p a b (wo h hα he F.s (fo μ.t (μ.f.zip I ++ L)))
        = sym (dsy p) (gs e p) (fo μ.t (μ.f.zip I ++ L)) * if a = b then 1 else 0 := by
      change ((((wo h hα he F.s (fo μ.t (μ.f.zip I ++ L))).1 a b).a ())).D p = _
      rw [wo_val h hα he h4, wd_sym h hα he]
    rw [h5, sym_eq, h2, (h3.map _).prod_eq, List.map_append, List.prod_append,
      zip_map_snd _ (hμ.f.trans hI.symm), hμ.f, Complex.real_smul]
    ring

include hα he in
/-- **squares are nonnegative** -/
theorem gr_pos (hE : 0 < E) (hEe : E ≤ e) {k : Kd} {F : Fm} (hF : F.ok = true) (ms : List (ℝ × Mo))
    (hms : ∀ a ∈ ms, a.2.ok k F)
    (h0 : (k = .A2 ∨ k = .A3 ∨ k = .M3) ∨ ∀ θ : ℕ → ℕ → ℂ,
      (ms.map fun a => (a.1 : ℂ) * θ a.2.t a.2.e.length).sum = 0) :
    0 ≤ (ms.map fun a => (ms.map fun b => a.1 * b.1 * gr (Tw h α E e) k F a.2 b.2).sum).sum := by
  set Z : List (Fin 3) → Ws ν F.s := fun I => (ms.map fun a => a.1 • Xo h hα he E F.s a.2 I).sum with hZ
  have h1 : (ms.map fun a => (ms.map fun b => a.1 * b.1 * gr (Tw h α E e) k F a.2 b.2).sum).sum
      = sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) * Fm.ph h hα he E F (Z I) (Z K) := by
    simp only [hZ, form_list, map_smul, LinearMap.smul_apply, smul_eq_mul, ← lsum_mul, sI_lsum]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    rw [gr_eq h hα he E hE (hms a ha) (hms b hb), ← sI_mul]
    congr 1; funext I
    rw [← sI_mul]
    congr 1; funext K
    ring
  have hc : (0 : ℝ) < k.c := by exact_mod_cast k.c_pos
  rw [h1]
  refine nonneg_of_mul_nonneg_right ?_ hc
  rw [← form_sq]
  refine sI_nonneg fun J hJ => Fm.pos h hα he E hF hE.le hEe _ ?_
  rintro a' b' ⟨⟩ p
  have h2 := map_sI (Dp F.s p a' b').toAddMonoidHom k.n fun I => (k.pro J I : ℝ) • Z I
  refine h2.trans ?_
  have h3 : ∀ I : List (Fin 3), I.length = k.n → (Dp F.s p a' b').toAddMonoidHom ((k.pro J I : ℝ) • Z I)
      = (ms.map fun a => (a.1 : ℂ) * ((E ^ a.2.t * (√E)⁻¹ ^ (k.n + 2 * a.2.e.length) : ℝ)
        * (gs e p ^ a.2.t * (∑ j, dsy p j ^ 2) ^ a.2.e.length))).sum
        * (if a' = b' then 1 else 0) * ((k.pro J I : ℂ) * (I.map (dsy p)).prod) := by
    intro I hI
    change (Dp F.s p a' b') ((k.pro J I : ℝ) • Z I) = _
    have h4 := map_list_sum (Dp F.s p a' b').toAddMonoidHom (ms.map fun a => a.1 • Xo h hα he E F.s a.2 I)
    have h5 : Dp F.s p a' b' (Z I) = (ms.map fun a => (a.1 : ℂ) * ((E ^ a.2.t
        * (√E)⁻¹ ^ (k.n + 2 * a.2.e.length) : ℝ)
        * (gs e p ^ a.2.t * (∑ j, dsy p j ^ 2) ^ a.2.e.length))).sum * (if a' = b' then 1 else 0)
        * (I.map (dsy p)).prod := by
      refine h4.trans ?_
      rw [List.map_map, mul_assoc, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      change (Dp F.s p a' b') (a.1 • Xo h hα he E F.s a.2 I) = _
      rw [map_smul, Dp_Xo h hα he E (hms a ha) hI, Complex.real_smul]
      ring
    rw [map_smul, h5, Complex.real_smul]
    push_cast
    ring
  rw [sI_congr h3]
  rcases h0 with hk | h0
  · have h6 : ∀ c : ℂ, sI k.n (fun I => c * ((k.pro J I : ℂ) * (I.map (dsy p)).prod)) = 0 := by
      intro c
      have h7 := sI_sw2 hk fun I => c * ((k.pro J I : ℂ) * (I.map (dsy p)).prod)
      have h8 : sI k.n (fun I => c * ((k.pro J (sw2 I) : ℂ) * ((sw2 I).map (dsy p)).prod))
          = - sI k.n (fun I => c * ((k.pro J I : ℂ) * (I.map (dsy p)).prod)) := by
        refine Eq.trans ?_ (map_sI (-AddMonoidHom.id ℂ) k.n _).symm
        refine sI_congr fun I hI => ?_
        rw [pro_asym hk hJ hI, ((sw2_perm I).map _).prod_eq]
        change _ = -(c * ((k.pro J I : ℂ) * (I.map (dsy p)).prod))
        push_cast; ring
      rw [h8] at h7
      exact self_eq_neg.mp h7.symm
    exact h6 _
  · rw [h0 fun t l => ((E ^ t * (√E)⁻¹ ^ (k.n + 2 * l) : ℝ) : ℂ)
      * (gs e p ^ t * (∑ j, dsy p j ^ 2) ^ l)]
    simp only [zero_mul, sI_zero]

end

end

end BeatLieb.V2.Nd
