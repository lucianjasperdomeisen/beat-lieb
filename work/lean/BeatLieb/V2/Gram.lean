module

public import BeatLieb.V2.Form

/-!
# Word expansion of the squares

A monomial `Mo` is a word with free letters and pairs. `gr T k F μ ν` is the combination of values
of `T` on words that belongs to the pair of monomials `μ, ν`, the tensor type `k` and the form `F`.
`gr_eq` identifies it with the bilinear form on operators, contracted with the tensor kernel.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

/-- a monomial: `t` factors `G`, the gaps of the free letters, the pairs -/
structure Mo where
  t : ℕ
  f : List ℕ
  e : List (ℕ × ℕ)

/-- the part between `A` and `A*`: coefficient, number of `G`, and whether there is a loop -/
def Fm.mid : Fm → List (ℤ × ℕ × Bool)
  | .u r _ => [(1, r, false)]
  | .V => [(1, 1, false), (-1, 2, false), (1, 2, true)]

/-- number of `G` behind `A*` -/
def Fm.l : Fm → ℕ
  | .u _ l => l
  | .V => 0

/-- the loop -/
def lpP (t : ℕ) : Bool → List (ℕ × ℕ)
  | true => [(t + 1, t + 1)]
  | false => []

/-- the pairs of a word, gaps not yet reduced mod `m` -/
def gwp (μ ν : Mo) (q : ℕ) (lp : Bool) (p : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  μ.e ++ (ν.e.map (fun x => (μ.t + q + (ν.t - x.1), μ.t + q + (ν.t - x.2))) ++ (lpP μ.t lp ++
    p.map fun x => ((μ.f ++ ν.f.map fun g => μ.t + q + (ν.t - g)).getD x.1 0,
      (μ.f ++ ν.f.map fun g => μ.t + q + (ν.t - g)).getD x.2 0)))

/-- the combination of words for two monomials -/
def gr (T : ℕ → List (ℕ × ℕ) → ℝ) (k : Kd) (F : Fm) (μ ν : Mo) : ℝ :=
  (-1) ^ k.n * (F.mid.map fun x => (x.1 : ℝ) * (k.ker.map fun y => (y.1 : ℝ) *
    T (μ.t + x.2.1 + ν.t + F.l) ((gwp μ ν x.2.1 x.2.2 y.2).map fun p =>
      (p.1 % (μ.t + x.2.1 + ν.t + F.l), p.2 % (μ.t + x.2.1 + ν.t + F.l)))).sum).sum

/-- a monomial that may be used with type `k` and form `F` -/
structure Mo.ok (μ : Mo) (k : Kd) (F : Fm) : Prop where
  f : μ.f.length = k.n
  gf : ∀ g ∈ μ.f, g ≤ μ.t
  ge : ∀ p ∈ μ.e, p.1 ≤ μ.t ∧ p.2 ≤ μ.t
  o : ((k.n + 2 * μ.e.length : ℕ) : ℤ) - 2 * μ.t ≤ F.s

/-! ### Sums -/

theorem sA_lsum {β : Type*} (ps : List (ℕ × ℕ)) (l : List β) (f : β → Gl → ℝ) :
    sA ps (fun L => (l.map fun x => f x L).sum) = (l.map fun x => sA ps (f x)).sum := by
  induction l with
  | nil => simpa using sA_zero ps
  | cons x l ih => simp only [List.map_cons, List.sum_cons, sA_add, ih]

theorem sA_sI (ps : List (ℕ × ℕ)) (n : ℕ) (f : List (Fin 3) → Gl → ℝ) :
    sA ps (fun L => sI n fun I => f I L) = sI n fun I => sA ps (f I) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sI, sA_sum, ih]

theorem sI_lsum {β : Type*} (n : ℕ) (l : List β) (f : β → List (Fin 3) → ℝ) :
    sI n (fun I => (l.map fun x => f x I).sum) = (l.map fun x => sI n (f x)).sum := by
  induction l with
  | nil => simpa using sI_zero n
  | cons x l ih => simp only [List.map_cons, List.sum_cons, sI_add, ih]

theorem lsum_mul {β : Type*} (l : List β) (c : ℝ) (f : β → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem PI.append {f : Gl → ℝ} (hf : PI f) (L : Gl) : PI fun K => f (L ++ K) :=
  fun _ _ hK => hf _ _ (hK.append_left L)

/-- contraction of the last pairs of a word -/
theorem contr_sA (k : Kd) {f : Gl → ℝ} (hf : PI f) {sl : List ℕ} (hs : sl.length = 2 * k.n)
    (ps : List (ℕ × ℕ)) :
    (k.ker.map fun x => (x.1 : ℝ) * sA (ps ++ x.2.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) f).sum
      = sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) * sA ps fun L => f (L ++ sl.zip (I ++ K)) := by
  have h1 : ∀ L : Gl, _ := fun L => contr k (hf.append L) hs
  calc _ = sA ps fun L => (k.ker.map fun x => (x.1 : ℝ) *
        sA (x.2.map fun p => (sl.getD p.1 0, sl.getD p.2 0)) fun K => f (L ++ K)).sum := by
        rw [sA_lsum]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        rw [sA_mul, sA_append]
    _ = sA ps fun L => sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) * f (L ++ sl.zip (I ++ K)) := by
        congr 1; funext L; exact (h1 L).symm
    _ = _ := by simp only [sA_sI, sA_mul]

/-! ### Words as elements of the space of operators -/

variable {φ : E3 → ℂ} (h : RT φ)

theorem gl_rep (r : ℕ) : gl (List.replicate r none) = [] ∧ nn (List.replicate r none) = r := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih => rw [List.replicate_succ, gl, nn, ih.1, ih.2]; exact ⟨rfl, rfl⟩

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (E : ℝ)

/-- a word as an operator of order `s`, zero if its order is larger -/
def wo (s : ℤ) (F : List Lt) : Ws s :=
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
    F.ph h hα he E (wo h hα he F.s (fo t L)) (wo h hα he F.s (fo t' L'))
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
def Xo (s : ℤ) (μ : Mo) (I : List (Fin 3)) : Ws s :=
  sP μ.e fun L => (E ^ μ.t * (√E)⁻¹ ^ (μ.f.length + 2 * μ.e.length)) •
    wo h hα he s (fo μ.t (μ.f.zip I ++ L))

omit hα he in
theorem mid_le {F : Fm} : ∀ x ∈ F.mid, 2 * F.s + 2 * ((lpP 0 x.2.2).length : ℤ) + 2
    ≤ 2 * (x.2.1 + F.l) ∧ (x.2.2 = true → 1 ≤ x.2.1) := by
  intro x hx
  cases F with
  | u r l =>
    simp only [Fm.mid, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    simp only [lpP, Fm.s, Fm.l, List.length_nil]
    exact ⟨by push_cast; omega, by simp⟩
  | V =>
    simp only [Fm.mid, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lpP, Fm.s, Fm.l]

theorem lpP_length (t : ℕ) (b : Bool) : (lpP t b).length = (lpP 0 b).length := by
  cases b <;> rfl

/-- the pairs without the tensor kernel -/
def bp (μ ν : Mo) (q : ℕ) (lp : Bool) : List (ℕ × ℕ) :=
  μ.e ++ (ν.e.map (fun x => (μ.t + q + (ν.t - x.1), μ.t + q + (ν.t - x.2))) ++ lpP μ.t lp)

/-- the slots -/
def slt (μ ν : Mo) (q : ℕ) : List ℕ := μ.f ++ ν.f.map fun g => μ.t + q + (ν.t - g)

theorem gwp_eq (μ ν : Mo) (q : ℕ) (lp : Bool) (p : List (ℕ × ℕ)) :
    gwp μ ν q lp p = bp μ ν q lp ++ p.map fun x => ((slt μ ν q).getD x.1 0, (slt μ ν q).getD x.2 0) := by
  simp only [gwp, bp, slt, List.append_assoc]

theorem ph_sP (F : Fm) (ps qs : List (ℕ × ℕ)) (f g : Gl → Ws F.s) :
    F.ph h hα he E (sP ps f) (sP qs g)
      = sA ps fun L => sA qs fun L' => F.ph h hα he E (f L) (g L') := by
  have h1 := map_sP ((F.ph h hα he E).flip (sP qs g)).toAddMonoidHom ps f
  have h2 := fun L => map_sP (F.ph h hα he E (f L)).toAddMonoidHom qs g
  rw [sP_eq] at h1
  refine h1.trans ?_
  congr 1; funext L
  exact (h2 L).trans (sP_eq _ _)

theorem sA_bp (μ ν : Mo) (q : ℕ) (lp : Bool) (f : Gl → ℝ) :
    sA (bp μ ν q lp) f = sA μ.e fun L => sA ν.e fun L' => sA (lpP μ.t lp) fun K =>
      f (L ++ (L'.map (fun x => (μ.t + q + (ν.t - x.1), x.2)) ++ K)) := by
  rw [bp, sA_append]
  congr 1; funext L
  rw [sA_append, sA_map (fun g => μ.t + q + (ν.t - g))]

theorem zip_map_fst (l : List ℕ) (K : List (Fin 3)) (u : ℕ → ℕ) :
    (l.map u).zip K = (l.zip K).map fun x => (u x.1, x.2) := by
  rw [List.zip_map_left]; rfl

theorem zip_fst_mem {l : List ℕ} {K : List (Fin 3)} {x : ℕ × Fin 3} (hx : x ∈ l.zip K) : x.1 ∈ l :=
  (List.of_mem_zip (a := x.1) (b := x.2) hx).1

theorem scal (hE : 0 < E) (a b c d n q l : ℕ) :
    E ^ a * (√E)⁻¹ ^ (n + 2 * c) * (E ^ b * (√E)⁻¹ ^ (n + 2 * d)) * (E ^ (q + l))
      = E ^ (a + q + b + l) * E⁻¹ ^ (c + d + n) := by
  have h1 : (√E)⁻¹ ^ (n + 2 * c) * (√E)⁻¹ ^ (n + 2 * d) = E⁻¹ ^ (c + d + n) := by
    rw [← pow_add, show n + 2 * c + (n + 2 * d) = 2 * (c + d + n) by ring, pow_mul, inv_pow,
      Real.sq_sqrt hE.le]
  rw [← h1]
  ring

theorem ph_Xo (hE : 0 < E) {F : Fm} {k : Kd} {μ ν : Mo} (hμ : μ.ok k F) (hν : ν.ok k F)
    {I K : List (Fin 3)} (hI : I.length = k.n) (hK : K.length = k.n) :
    F.ph h hα he E (Xo h hα he E F.s μ I) (Xo h hα he E F.s ν K)
      = (-1) ^ k.n * (F.mid.map fun x => (x.1 : ℝ) * (E ^ (μ.t + x.2.1 + ν.t + F.l)
        * E⁻¹ ^ ((bp μ ν x.2.1 x.2.2).length + k.n)
        * sA (bp μ ν x.2.1 x.2.2) fun L => La h α e (μ.t + x.2.1 + ν.t + F.l)
          (L ++ (slt μ ν x.2.1).zip (I ++ K)))).sum := by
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
  have e2 : ∀ x ∈ ν.f.zip K ++ L', x.1 ≤ ν.t := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hν.gf _ (zip_fst_mem hx)
    · obtain ⟨p, hp, hp'⟩ := hL2' x hx
      have := hν.ge p hp
      omega
  have l1 : (μ.f.zip I ++ L).length = k.n + 2 * μ.e.length := by
    rw [List.length_append, List.length_zip, hμ.f, hI, hL1, Nat.min_self]
  have l2 : (ν.f.zip K ++ L').length = k.n + 2 * ν.e.length := by
    rw [List.length_append, List.length_zip, hν.f, hK, hL1', Nat.min_self]
  have h1 := ph_fo h hα he E hE.ne' (F := F) e1 e2 (by rw [l1]; exact hμ.o) (by rw [l2]; exact hν.o)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h1, l2, hμ.f, hν.f]
  simp only [← lsum_mul]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  have h2 : ∀ K', (μ.f.zip I ++ L ++ ((ν.f.zip K ++ L').map
      (fun x' => (μ.t + x.2.1 + (ν.t - x'.1), x'.2)) ++ K')).Perm
      (L ++ (L'.map (fun x' => (μ.t + x.2.1 + (ν.t - x'.1), x'.2)) ++ K')
        ++ (slt μ ν x.2.1).zip (I ++ K)) := by
    intro K'
    rw [slt, List.zip_append (by rw [hμ.f, hI]), zip_map_fst, List.map_append,
      List.perm_iff_count]
    intro a
    simp only [List.count_append]
    ring
  simp only [fun K' => La_perm h hα he (μ.t + x.2.1 + ν.t + F.l) (h2 K'), ← sA_mul]
  congr 1; funext K'
  have h3 := scal E hE μ.t ν.t μ.e.length ν.e.length k.n x.2.1 F.l
  have h4 : (bp μ ν x.2.1 x.2.2).length + k.n
      = μ.e.length + ν.e.length + k.n + (lpP μ.t x.2.2).length := by
    simp only [bp, List.length_append, List.length_map]; ring
  have h5 : (-1 : ℝ) ^ (k.n + 2 * ν.e.length) = (-1) ^ k.n := by
    rw [pow_add, pow_mul]; simp
  rw [h4, pow_add E⁻¹, h5, ← mul_assoc (E ^ (μ.t + x.2.1 + ν.t + F.l)), ← h3]
  ring

theorem ker_length (k : Kd) : ∀ y ∈ k.ker, y.2.length = k.n := by
  cases k <;> decide

theorem getD_le {sl : List ℕ} {m : ℕ} (hs : ∀ g ∈ sl, g ≤ m) (i : ℕ) : sl.getD i 0 ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : sl[i]? with
  | none => simp
  | some g => exact hs g (List.mem_of_getElem? hi)

theorem bp_le {k : Kd} {F : Fm} {μ ν : Mo} (hμ : μ.ok k F) {x : ℤ × ℕ × Bool} (hx : x ∈ F.mid) :
    ∀ p ∈ bp μ ν x.2.1 x.2.2, p.1 ≤ μ.t + x.2.1 + ν.t + F.l ∧ p.2 ≤ μ.t + x.2.1 + ν.t + F.l := by
  intro p hp
  rw [bp, List.mem_append, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · have := hμ.ge p hp
    omega
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    dsimp only
    omega
  · have h1 := (mid_le x hx).2
    cases hb : x.2.2 with
    | false => rw [hb] at hp; simp [lpP] at hp
    | true =>
      have := h1 hb
      rw [hb] at hp
      simp only [lpP, List.mem_singleton] at hp
      subst hp
      dsimp only
      omega

theorem slt_le {k : Kd} {F : Fm} {μ ν : Mo} (hμ : μ.ok k F) (q : ℕ) :
    ∀ g ∈ slt μ ν q, g ≤ μ.t + q + ν.t + F.l := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · have := hμ.gf g hg
    omega
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
    omega

theorem bp_len {k : Kd} {F : Fm} {μ ν : Mo} (hμ : μ.ok k F) (hν : ν.ok k F) {x : ℤ × ℕ × Bool}
    (hx : x ∈ F.mid) : (bp μ ν x.2.1 x.2.2).length + k.n + 1 ≤ μ.t + x.2.1 + ν.t + F.l := by
  have h1 := (mid_le x hx).1
  have h2 := hμ.o
  have h3 := hν.o
  rw [bp, List.length_append, List.length_append, List.length_map, lpP_length]
  push_cast at h2 h3
  omega

include hα he in
theorem gr_ker {F : Fm} {k : Kd} {μ ν : Mo} (hμ : μ.ok k F) (hν : ν.ok k F) :
    gr (Tw h α E e) k F μ ν = (-1) ^ k.n * (F.mid.map fun x => (x.1 : ℝ) *
      (E ^ (μ.t + x.2.1 + ν.t + F.l) * E⁻¹ ^ ((bp μ ν x.2.1 x.2.2).length + k.n)
        * sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) * sA (bp μ ν x.2.1 x.2.2)
          fun L => La h α e (μ.t + x.2.1 + ν.t + F.l) (L ++ (slt μ ν x.2.1).zip (I ++ K)))).sum := by
  rw [gr]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun x hx => congrArg _ ?_))
  have hs : (slt μ ν x.2.1).length = 2 * k.n := by
    rw [slt, List.length_append, List.length_map, hμ.f, hν.f, two_mul]
  rw [← contr_sA k (PI_La h hα he _) hs, ← lsum_mul]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  have hl : (gwp μ ν x.2.1 x.2.2 y.2).length = (bp μ ν x.2.1 x.2.2).length + k.n := by
    rw [gwp_eq, List.length_append, List.length_map, ker_length k y hy]
  have hg : ∀ p ∈ gwp μ ν x.2.1 x.2.2 y.2,
      p.1 ≤ μ.t + x.2.1 + ν.t + F.l ∧ p.2 ≤ μ.t + x.2.1 + ν.t + F.l := by
    intro p hp
    rw [gwp_eq, List.mem_append] at hp
    rcases hp with hp | hp
    · exact bp_le hμ hx p hp
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨getD_le (slt_le hμ _) _, getD_le (slt_le hμ _) _⟩
  have hb := bp_len hμ hν hx
  rw [Tw, List.length_map, hl, sA_map (fun g => g % (μ.t + x.2.1 + ν.t + F.l)), ← gwp_eq,
    sA_congr (g := La h α e (μ.t + x.2.1 + ν.t + F.l)) fun L hL1 hL2 => (La_mod h hα he
      (by rw [hL1, hl]; omega) fun z hz => by
        obtain ⟨p, hp, hp'⟩ := hL2 z hz
        have := hg p hp
        omega).symm]
  ring

theorem gr_eq (hE : 0 < E) {F : Fm} {k : Kd} {μ ν : Mo} (hμ : μ.ok k F) (hν : ν.ok k F) :
    gr (Tw h α E e) k F μ ν = sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) *
      F.ph h hα he E (Xo h hα he E F.s μ I) (Xo h hα he E F.s ν K) := by
  rw [gr_ker h hα he E hμ hν]
  have h1 : ∀ I : List (Fin 3), I.length = k.n → ∀ K : List (Fin 3), K.length = k.n →
      (k.pro I K : ℝ) * F.ph h hα he E (Xo h hα he E F.s μ I) (Xo h hα he E F.s ν K)
      = (-1) ^ k.n * (F.mid.map fun x => (x.1 : ℝ) * (E ^ (μ.t + x.2.1 + ν.t + F.l)
        * E⁻¹ ^ ((bp μ ν x.2.1 x.2.2).length + k.n) * ((k.pro I K : ℝ)
        * sA (bp μ ν x.2.1 x.2.2) fun L => La h α e (μ.t + x.2.1 + ν.t + F.l)
          (L ++ (slt μ ν x.2.1).zip (I ++ K))))).sum := by
    intro I hI K hK
    rw [ph_Xo h hα he E hE hμ hν hI hK, mul_left_comm, ← lsum_mul]
    congr 3
    funext x
    ring
  rw [sI_congr fun I hI => sI_congr (h1 I hI)]
  simp only [sI_mul, sI_lsum]

end

/-! ### Positivity -/

section
variable {M : Type*} [AddCommGroup M] [Module ℝ M] (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)

theorem form_sI (n m : ℕ) (f g : List (Fin 3) → M) :
    B (sI n f) (sI m g) = sI n fun I => sI m fun K => B (f I) (g K) := by
  refine (map_sI (B.flip (sI m g)).toAddMonoidHom n f).trans ?_
  congr 1; funext I
  exact map_sI (B (f I)).toAddMonoidHom m g

theorem form_list {β : Type*} (l : List β) (f g : β → M) :
    B ((l.map f).sum) ((l.map g).sum) = (l.map fun a => (l.map fun b => B (f a) (g b)).sum).sum := by
  have h1 := map_list_sum (B.flip ((l.map g).sum)).toAddMonoidHom (l.map f)
  refine h1.trans ?_
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  have h2 := map_list_sum (B (f a)).toAddMonoidHom (l.map g)
  refine h2.trans ?_
  rw [List.map_map]; rfl

theorem form_sq (k : Kd) (Z : List (Fin 3) → M) :
    sI k.n (fun J => B (sI k.n fun I => (k.pro J I : ℝ) • Z I) (sI k.n fun I => (k.pro J I : ℝ) • Z I))
      = (k.c : ℝ) * sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) * B (Z I) (Z K) := by
  simp only [form_sI, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [sI_comm, ← sI_mul]
  refine sI_congr fun I hI => ?_
  rw [sI_comm, ← sI_mul]
  refine sI_congr fun K hK => ?_
  have h1 := pro_sq k hI hK
  calc _ = sI k.n fun J => B (Z I) (Z K) * ((k.pro J I : ℝ) * k.pro J K) := by
        congr 1; funext J; ring
    _ = _ := by rw [sI_mul, h1]; ring

end

/-- the symbol of a word -/
def sym (d : Fin 3 → ℂ) (g : ℂ) : List Lt → ℂ
  | [] => 1
  | none :: F => g * sym d g F
  | some j :: F => d j * sym d g F

theorem sym_eq (d : Fin 3 → ℂ) (g : ℂ) (F : List Lt) :
    sym d g F = g ^ nn F * ((gl F).map fun x => d x.2).prod := by
  induction F with
  | nil => simp [sym, nn, gl]
  | cons a F ih =>
    cases a with
    | none =>
      rw [sym, ih, nn, gl, List.map_map, pow_succ]
      have : ((fun x : ℕ × Fin 3 => d x.2) ∘ up) = fun x => d x.2 := rfl
      rw [this]; ring
    | some j => rw [sym, ih, nn, gl, List.map_cons, List.prod_cons]; ring

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (E : ℝ)

/-- the symbol of `∂ⱼ` -/
def dsy (p : E3) (j : Fin 3) : ℂ := 2 * Real.pi * Complex.I * (p j : ℂ)

theorem wd_sym (F : List Lt) (i : Unit) (p : E3) : (((pt hα he).wd h F).a i).D p
    = sym (dsy p) (gs e p) F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [Par.wd_cons, KOp.mul_D, ih]
    cases a <;> rfl

/-- the multiplication part at `p` -/
def Dp (s : ℤ) (p : E3) : Ws s →ₗ[ℝ] ℂ where
  toFun A := (A.1.a ()).D p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sP_prod (d : Fin 3 → ℂ) (c : ℂ) (ps : List (ℕ × ℕ)) :
    sP ps (fun L => c * (L.map fun x => d x.2).prod) = c * (∑ j, d j ^ 2) ^ ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [sP, List.map_cons, List.prod_cons]
    have h1 : ∀ j : Fin 3, (fun L : Gl => c * (d j * (d j * (L.map fun x => d x.2).prod)))
        = fun L => (c * d j ^ 2) * (L.map fun x => d x.2).prod := fun j => by funext L; ring
    simp only [h1, ih, List.length_cons, pow_succ, ← Finset.sum_mul, ← Finset.mul_sum]
    ring

theorem sP_congr {M : Type*} [AddCommMonoid M] {ps : List (ℕ × ℕ)} {f g : Gl → M}
    (hfg : ∀ L : Gl, L.length = 2 * ps.length → (∀ x ∈ L, ∃ p ∈ ps, x.1 = p.1 ∨ x.1 = p.2) →
      f L = g L) : sP ps f = sP ps g := by
  induction ps generalizing f g with
  | nil => exact hfg [] rfl (by simp)
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    refine Finset.sum_congr rfl fun j _ => ih fun L h1 h2 => ?_
    refine hfg _ (by simp [h1]; ring) fun x hx => ?_
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨(a, b), by simp, Or.inl rfl⟩
    · exact ⟨(a, b), by simp, Or.inr rfl⟩
    · obtain ⟨p, hp, hp'⟩ := h2 x hx
      exact ⟨p, List.mem_cons_of_mem _ hp, hp'⟩

theorem zip_map_snd (d : Fin 3 → ℂ) {l : List ℕ} {I : List (Fin 3)} (hl : l.length = I.length) :
    (l.zip I).map (fun x => d x.2) = I.map d := by
  have h1 : (l.zip I).map (fun x => d x.2) = ((l.zip I).map Prod.snd).map d := by
    rw [List.map_map]; rfl
  rw [h1, List.map_snd_zip hl.ge]

theorem Dp_Xo {F : Fm} {k : Kd} {μ : Mo} (hμ : μ.ok k F) {I : List (Fin 3)} (hI : I.length = k.n)
    (p : E3) : Dp F.s p (Xo h hα he E F.s μ I)
      = (E ^ μ.t * (√E)⁻¹ ^ (k.n + 2 * μ.e.length) : ℝ) * (gs e p ^ μ.t
        * (∑ j, dsy p j ^ 2) ^ μ.e.length) * (I.map (dsy p)).prod := by
  have h1 := map_sP (Dp F.s p).toAddMonoidHom μ.e fun L =>
    (E ^ μ.t * (√E)⁻¹ ^ (μ.f.length + 2 * μ.e.length)) • wo h hα he F.s (fo μ.t (μ.f.zip I ++ L))
  refine h1.trans ?_
  rw [sP_congr (g := fun L => ((E ^ μ.t * (√E)⁻¹ ^ (k.n + 2 * μ.e.length) : ℝ) * gs e p ^ μ.t
    * (I.map (dsy p)).prod) * (L.map fun x => dsy p x.2).prod), sP_prod]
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
    change (Dp F.s p) ((E ^ μ.t * (√E)⁻¹ ^ (μ.f.length + 2 * μ.e.length)) •
      wo h hα he F.s (fo μ.t (μ.f.zip I ++ L))) = _
    rw [map_smul]
    have h5 : Dp F.s p (wo h hα he F.s (fo μ.t (μ.f.zip I ++ L)))
        = sym (dsy p) (gs e p) (fo μ.t (μ.f.zip I ++ L)) := by
      change ((wo h hα he F.s (fo μ.t (μ.f.zip I ++ L))).1.a ()).D p = _
      rw [wo_val h hα he h4, wd_sym h hα he]
    rw [h5, sym_eq, h2, (h3.map _).prod_eq, List.map_append, List.prod_append,
      zip_map_snd _ (hμ.f.trans hI.symm), hμ.f, Complex.real_smul]
    ring

theorem sI_sw2 {k : Kd} (hk : k = .A2 ∨ k = .A3 ∨ k = .M3) (f : List (Fin 3) → ℂ) :
    sI k.n (fun I => f (sw2 I)) = sI k.n f := by
  rcases hk with rfl | rfl | rfl
  · simp only [Kd.n, sI, sw2]
    exact Finset.sum_comm
  · simp only [Kd.n, sI, sw2]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · simp only [Kd.n, sI, sw2]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sw2_perm (I : List (Fin 3)) : (sw2 I).Perm I := by
  unfold sw2
  split
  · exact List.Perm.swap _ _ _
  · exact (List.Perm.swap _ _ _).cons _
  · exact List.Perm.refl _

include hα he in
/-- **squares are nonnegative** -/
theorem gr_pos (hE : 0 < E) (hEe : E ≤ e) {k : Kd} {F : Fm} (hF : F.ok = true) (ms : List (ℝ × Mo))
    (hms : ∀ a ∈ ms, a.2.ok k F)
    (h0 : (k = .A2 ∨ k = .A3 ∨ k = .M3) ∨ ∀ θ : ℕ → ℕ → ℂ,
      (ms.map fun a => (a.1 : ℂ) * θ a.2.t a.2.e.length).sum = 0) :
    0 ≤ (ms.map fun a => (ms.map fun b => a.1 * b.1 * gr (Tw h α E e) k F a.2 b.2).sum).sum := by
  set Z : List (Fin 3) → Ws F.s := fun I => (ms.map fun a => a.1 • Xo h hα he E F.s a.2 I).sum with hZ
  have h1 : (ms.map fun a => (ms.map fun b => a.1 * b.1 * gr (Tw h α E e) k F a.2 b.2).sum).sum
      = sI k.n fun I => sI k.n fun K => (k.pro I K : ℝ) * F.ph h hα he E (Z I) (Z K) := by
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
  rintro ⟨⟩ p
  have h2 := map_sI (Dp F.s p).toAddMonoidHom k.n fun I => (k.pro J I : ℝ) • Z I
  refine h2.trans ?_
  have h3 : ∀ I : List (Fin 3), I.length = k.n → (Dp F.s p).toAddMonoidHom ((k.pro J I : ℝ) • Z I)
      = (ms.map fun a => (a.1 : ℂ) * ((E ^ a.2.t * (√E)⁻¹ ^ (k.n + 2 * a.2.e.length) : ℝ)
        * (gs e p ^ a.2.t * (∑ j, dsy p j ^ 2) ^ a.2.e.length))).sum
        * ((k.pro J I : ℂ) * (I.map (dsy p)).prod) := by
    intro I hI
    change (Dp F.s p) ((k.pro J I : ℝ) • Z I) = _
    have h4 := map_list_sum (Dp F.s p).toAddMonoidHom (ms.map fun a => a.1 • Xo h hα he E F.s a.2 I)
    have h5 : Dp F.s p (Z I) = (ms.map fun a => (a.1 : ℂ) * ((E ^ a.2.t
        * (√E)⁻¹ ^ (k.n + 2 * a.2.e.length) : ℝ)
        * (gs e p ^ a.2.t * (∑ j, dsy p j ^ 2) ^ a.2.e.length))).sum * (I.map (dsy p)).prod := by
      refine h4.trans ?_
      rw [List.map_map, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      change (Dp F.s p) (a.1 • Xo h hα he E F.s a.2 I) = _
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

end BeatLieb.V2
