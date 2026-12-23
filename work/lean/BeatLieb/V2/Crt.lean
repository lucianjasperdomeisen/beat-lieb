module

public import BeatLieb.V2.Gram
public import BeatLieb.V2.TwD

/-!
# What the certificate uses

`TF T` collects the properties of the functional `T` on words that the finite certificate uses:
symmetries, gauge identities and nonnegative squares. `Crt P` is the statement that has to be proved
by computation. It says nothing about operators.
-/

@[expose] public section

namespace BeatLieb.V2

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

/-- valid words -/
def Vw (m : ℕ) (ps : List (ℕ × ℕ)) : Prop := ps.length + 1 ≤ m ∧ ∀ p ∈ ps, p.1 < m ∧ p.2 < m

/-- the properties of the functional -/
structure TF (T : ℕ → List (ℕ × ℕ) → ℝ) : Prop where
  perm : ∀ m ps qs, ps.Perm qs → T m ps = T m qs
  swap : ∀ m a b ps, T m ((a, b) :: ps) = T m ((b, a) :: ps)
  rot : ∀ m ps, Vw m ps → ∀ r, T m ps = T m (ps.map fun p => ((p.1 + r) % m, (p.2 + r) % m))
  refl : ∀ m ps, Vw m ps → T m ps = T m (ps.map fun p => ((m - p.1) % m, (m - p.2) % m))
  gau0 : ∀ m ps, ps.length + 2 ≤ m → (∀ p ∈ ps, p.1 < m ∧ p.2 < m) → gaT T m ps = 0
  gau1 : ∀ m ps qs, Vw m ps → Vw m qs → ps.length = qs.length → gaT T m ps = gaT T m qs
  sym : ∀ (k : Kd) (F : Fm) (μ ν : Mo), μ.ok k F → ν.ok k F → gr T k F μ ν = gr T k F ν μ
  sq : ∀ (k : Kd) (F : Fm), F.ok = true → ∀ ms : List (ℝ × Mo), (∀ a ∈ ms, a.2.ok k F) →
    ((k = .A2 ∨ k = .A3 ∨ k = .M3) ∨ ∀ θ : ℕ → ℕ → ℂ,
      (ms.map fun a => (a.1 : ℂ) * θ a.2.t a.2.e.length).sum = 0) →
    0 ≤ (ms.map fun a => (ms.map fun b => a.1 * b.1 * gr T k F a.2 b.2).sum).sum

/-- integer combinations of words -/
abbrev Cb := List (ℤ × ℕ × List (ℕ × ℕ))

/-- the value of `T` on a combination -/
def ev (T : ℕ → List (ℕ × ℕ) → ℝ) (L : Cb) : ℝ := (L.map fun x => (x.1 : ℝ) * T x.2.1 x.2.2).sum

/-- a certificate for `p(θ) R ≥ 0`; `P` is a positive multiple of the coefficients of `p` -/
structure Crt (P : List ℤ) where
  /-- `Θ^k r` -/
  rs : ℕ → Cb
  /-- the multipliers of the identities `∂_σ(T(m; ps) - T(m; qs))` -/
  hc : List (ℚ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))
  rs0 : rs 0 = [(1, 2, [(0, 1)]), (-1, 2, [(0, 0)])]
  rsv : ∀ k < P.length, ∀ x ∈ rs k, Vw x.2.1 x.2.2
  hcv : ∀ x ∈ hc, Vw x.2.1 x.2.2.1 ∧ Vw x.2.1 x.2.2.2 ∧ x.2.2.1.length = x.2.2.2.length
  step : ∀ T, TF T → ∀ k, k + 1 < P.length → ev (thT T) (rs k) = ev T (rs (k + 1))
  main : ∀ T, TF T → (hc.map fun x => (x.1 : ℝ) * (omT T x.2.1 x.2.2.1 - omT T x.2.1 x.2.2.2)).sum
    ≤ ∑ k ∈ Finset.range P.length, (P.getD k 0 : ℝ) * ev T (rs k)

/-! ### Symmetry of the forms -/

variable {φ : E3 → ℂ} (h : RT φ)

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (E : ℝ)

theorem Ph_symm {s : ℤ} {M N : List Lt} (hs : 2 * s + od M + od N ≤ -2)
    (hM : star ((pt hα he).wd h M) = (pt hα he).wd h M)
    (hN : star ((pt hα he).wd h N) = (pt hα he).wd h N) (A B : Ws s) :
    Ph h hα he s M N hs A B = Ph h hα he s M N hs B A := by
  rw [Ph_apply, Ph_apply]
  have h1 : KOp.W (s + od M + s) (B.1 * (pt hα he).wd h M * star A.1) :=
    (KOp.W.mul B.2 ((pt hα he).W_wd h M)).mul (KOp.W.star A.2)
  rw [KOp.tr_comm h1 ((pt hα he).W_wd h N) (by omega)]
  have h2 : (pt hα he).wd h N * (B.1 * (pt hα he).wd h M * star A.1)
      = star (A.1 * (pt hα he).wd h M * star B.1 * (pt hα he).wd h N) := by
    simp only [star_mul, star_star, hM, hN, mul_assoc]
  rw [h2, KOp.tr_star, Complex.conj_re]

theorem star_rep (r : ℕ) : star ((pt hα he).wd h (List.replicate r none))
    = (pt hα he).wd h (List.replicate r none) := by
  rw [Par.star_wd, List.reverse_replicate, (gl_rep r).1]
  simp

theorem star_loop (a : Fin 3) : star ((pt hα he).wd h [none, some a, some a, none])
    = (pt hα he).wd h [none, some a, some a, none] := by
  rw [Par.star_wd]
  simp [gl]

theorem V_symm (A B : Ws 0) : Fm.ph h hα he E .V A B = Fm.ph h hα he E .V B A := by
  have h1 := Ph_symm h hα he (s := 0) (M := [none]) (N := []) (by decide) (star_rep h hα he 1)
    (star_rep h hα he 0) A B
  have h2 := Ph_symm h hα he (s := 0) (M := [none, none]) (N := []) (by decide) (star_rep h hα he 2)
    (star_rep h hα he 0) A B
  have h3 := Finset.sum_congr rfl fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    Ph_symm h hα he (od_loop a) (star_loop h hα he a) (star_rep h hα he 0) A B
  rw [V_ph h hα he E A B, V_ph h hα he E B A, h1, h2, h3]

theorem Fm.ph_symm (F : Fm) (A B : Ws F.s) : F.ph h hα he E A B = F.ph h hα he E B A := by
  cases F with
  | u r l =>
    exact congrArg (E ^ (r + l) * ·) (Ph_symm h hα he _ (star_rep h hα he r) (star_rep h hα he l) A B)
  | V => exact V_symm h hα he E A B

theorem pro_symm_chk (k : Kd) : (idx k.n).all (fun I => (idx k.n).all fun K =>
    k.pro I K == k.pro K I) = true := by
  cases k <;> decide +kernel

theorem pro_symm (k : Kd) {I K : List (Fin 3)} (hI : I.length = k.n) (hK : K.length = k.n) :
    k.pro I K = k.pro K I := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (pro_symm_chk k) I (mem_idx hI)) K (mem_idx hK)
  exact beq_iff_eq.mp h1

include hα he in
theorem gr_symm (hE : 0 < E) {F : Fm} {k : Kd} {μ ν : Mo} (hμ : μ.ok k F) (hν : ν.ok k F) :
    gr (Tw h α E e) k F μ ν = gr (Tw h α E e) k F ν μ := by
  rw [gr_eq h hα he E hE hμ hν, gr_eq h hα he E hE hν hμ, sI_comm]
  refine sI_congr fun K hK => sI_congr fun I hI => ?_
  rw [Fm.ph_symm, pro_symm k hI hK]

include hα he in
/-- the functional has all the properties -/
theorem Tw_TF (hE : 0 < E) (hEe : E ≤ e) : TF (Tw h α E e) where
  perm m _ _ hp := Tw_perm h hα he E m hp
  swap m a b ps := Tw_swap h hα he E m a b ps
  rot _ _ hp r := Tw_rot h hα he E hp.1 hp.2 r
  refl _ _ hp := Tw_refl h hα he E hp.1 fun p h1 => ⟨(hp.2 p h1).1.le, (hp.2 p h1).2.le⟩
  gau0 _ _ hm hp := gaT_zero h hα he E hE hm fun p h1 => ⟨(hp p h1).1.le, (hp p h1).2.le⟩
  gau1 _ _ _ hp hq hl := gaT_sub h hα he E hE hp.1 hl
    (fun p h1 => ⟨(hp.2 p h1).1.le, (hp.2 p h1).2.le⟩)
    (fun p h1 => ⟨(hq.2 p h1).1.le, (hq.2 p h1).2.le⟩)
  sym _ _ _ _ hμ hν := gr_symm h hα he E hE hμ hν
  sq _ _ hF ms hms h0 := gr_pos h hα he E hE hEe hF ms hms h0

end

theorem TT_TF {δ : ℝ} (hδ : 0 ≤ δ) (s σ : ℝ) : TF (TT h δ s σ) := by
  have h1 : 0 < Real.exp s * (Real.exp σ + δ) := by positivity
  refine Tw_TF h (Real.exp_pos s).le h1 _ (Real.exp_pos _) ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos s).le

end

end BeatLieb.V2
