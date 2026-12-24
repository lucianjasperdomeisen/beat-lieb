module

public import BeatLieb.D4.Gram
public import BeatLieb.D4.TwD

/-!
# What the certificate uses

`TF T` collects the properties of the functional `T` on words that the finite certificate uses:
symmetries, gauge identities and nonnegative squares. `Crt P` is the statement that has to be proved
by computation. It says nothing about operators.
-/

@[expose] public section

namespace BeatLieb.D4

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
  gau : ∀ m ps, Vw m ps → gaT T m ps = 0
  sym : ∀ (k : Kd) (F : Fm) (μ ν : Mo), μ.ok k F → ν.ok k F → gr T k F μ ν = gr T k F ν μ
  sq : ∀ (k : Kd) (F : Fm), F.ok = true → ∀ ms : List (ℝ × Mo), (∀ a ∈ ms, a.2.ok k F) →
    (k = .A2 ∨ ∀ θ : ℕ → ℕ → ℂ,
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

theorem pro_symm_chk (k : Kd) : (idx k.n).all (fun I => (idx k.n).all fun K =>
    k.pro I K == k.pro K I) = true := by
  cases k <;> decide +kernel

theorem pro_symm (k : Kd) {I K : List (Fin 4)} (hI : I.length = k.n) (hK : K.length = k.n) :
    k.pro I K = k.pro K I := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (pro_symm_chk k) I (mem_idx hI)) K (mem_idx hK)
  exact beq_iff_eq.mp h1

end

end BeatLieb.D4
