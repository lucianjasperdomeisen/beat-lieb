module

public import BeatLieb.D4.Sq

/-!
# Word expansion of the squares

A monomial `Mo` is a word with free letters and pairs. `gr T k F μ ν` is the combination of values
of `T` on words that belongs to the pair of monomials `μ, ν`, the tensor type `k` and the form `F`.
`D4.Nd.gr_eq` identifies it with the bilinear form on operators, contracted with the tensor kernel.
-/

@[expose] public section

namespace BeatLieb.D4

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

theorem sA_sI (ps : List (ℕ × ℕ)) (n : ℕ) (f : List (Fin 4) → Gl → ℝ) :
    sA ps (fun L => sI n fun I => f I L) = sI n fun I => sA ps (f I) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sI, sA_sum, ih]

theorem sI_lsum {β : Type*} (n : ℕ) (l : List β) (f : β → List (Fin 4) → ℝ) :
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

theorem gl_rep (r : ℕ) : gl (List.replicate r none) = [] ∧ nn (List.replicate r none) = r := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih => rw [List.replicate_succ, gl, nn, ih.1, ih.2]; exact ⟨rfl, rfl⟩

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

theorem sA_bp (μ ν : Mo) (q : ℕ) (lp : Bool) (f : Gl → ℝ) :
    sA (bp μ ν q lp) f = sA μ.e fun L => sA ν.e fun L' => sA (lpP μ.t lp) fun K =>
      f (L ++ (L'.map (fun x => (μ.t + q + (ν.t - x.1), x.2)) ++ K)) := by
  rw [bp, sA_append]
  congr 1; funext L
  rw [sA_append, sA_map (fun g => μ.t + q + (ν.t - g))]

theorem zip_map_fst (l : List ℕ) (K : List (Fin 4)) (u : ℕ → ℕ) :
    (l.map u).zip K = (l.zip K).map fun x => (u x.1, x.2) := by
  rw [List.zip_map_left]; rfl

theorem zip_fst_mem {l : List ℕ} {K : List (Fin 4)} {x : ℕ × Fin 4} (hx : x ∈ l.zip K) : x.1 ∈ l :=
  (List.of_mem_zip (a := x.1) (b := x.2) hx).1

theorem scal (E : ℝ) (hE : 0 < E) (a b c d n q l : ℕ) :
    E ^ a * (√E)⁻¹ ^ (n + 2 * c) * (E ^ b * (√E)⁻¹ ^ (n + 2 * d)) * (E ^ (q + l))
      = E ^ (a + q + b + l) * E⁻¹ ^ (c + d + n) := by
  have h1 : (√E)⁻¹ ^ (n + 2 * c) * (√E)⁻¹ ^ (n + 2 * d) = E⁻¹ ^ (c + d + n) := by
    rw [← pow_add, show n + 2 * c + (n + 2 * d) = 2 * (c + d + n) by ring, pow_mul, inv_pow,
      Real.sq_sqrt hE.le]
  rw [← h1]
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

/-! ### Positivity -/

section
variable {M : Type*} [AddCommGroup M] [Module ℝ M] (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)

theorem form_sI (n m : ℕ) (f g : List (Fin 4) → M) :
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

theorem form_sq (k : Kd) (Z : List (Fin 4) → M) :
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
def sym (d : Fin 4 → ℂ) (g : ℂ) : List Lt → ℂ
  | [] => 1
  | none :: F => g * sym d g F
  | some j :: F => d j * sym d g F

theorem sym_eq (d : Fin 4 → ℂ) (g : ℂ) (F : List Lt) :
    sym d g F = g ^ nn F * ((gl F).map fun x => d x.2).prod := by
  induction F with
  | nil => simp [sym, nn, gl]
  | cons a F ih =>
    cases a with
    | none =>
      rw [sym, ih, nn, gl, List.map_map, pow_succ]
      have : ((fun x : ℕ × Fin 4 => d x.2) ∘ up) = fun x => d x.2 := rfl
      rw [this]; ring
    | some j => rw [sym, ih, nn, gl, List.map_cons, List.prod_cons]; ring

/-- the symbol of `∂ⱼ` -/
def dsy (p : E4) (j : Fin 4) : ℂ := 2 * Real.pi * Complex.I * (p j : ℂ)

theorem sP_prod (d : Fin 4 → ℂ) (c : ℂ) (ps : List (ℕ × ℕ)) :
    sP ps (fun L => c * (L.map fun x => d x.2).prod) = c * (∑ j, d j ^ 2) ^ ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [sP, List.map_cons, List.prod_cons]
    have h1 : ∀ j : Fin 4, (fun L : Gl => c * (d j * (d j * (L.map fun x => d x.2).prod)))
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

theorem zip_map_snd (d : Fin 4 → ℂ) {l : List ℕ} {I : List (Fin 4)} (hl : l.length = I.length) :
    (l.zip I).map (fun x => d x.2) = I.map d := by
  have h1 : (l.zip I).map (fun x => d x.2) = ((l.zip I).map Prod.snd).map d := by
    rw [List.map_map]; rfl
  rw [h1, List.map_snd_zip hl.ge]

theorem sI_sw2 {k : Kd} (hk : k = .A2) (f : List (Fin 4) → ℂ) :
    sI k.n (fun I => f (sw2 I)) = sI k.n f := by
  subst hk
  simp only [Kd.n, sI, sw2]
  exact Finset.sum_comm

theorem sw2_perm (I : List (Fin 4)) : (sw2 I).Perm I := by
  unfold sw2
  split
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

end

end BeatLieb.D4
