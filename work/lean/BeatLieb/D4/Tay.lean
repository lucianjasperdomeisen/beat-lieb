module

public import BeatLieb.V2.Tay
public import BeatLieb.D4.OneG

/-!
# Sums of functions of one variable in four dimensions

`gF p L x = p g(x) + x L(t)` with `t = x/(1+x)`. The operator `x d/dx` maps `gF p L` to `gF 0 (dF p L)`.
`Hj X j` is a combination of such functions, `j` times differentiated.
-/

@[expose] public section

namespace BeatLieb.D4.One

open Real Filter Topology Set
open BeatLieb.V2 (pv ad dv nx pv_ad pv_neg pv_dv pv_nx trm pv_trm tay_deriv tay)
open BeatLieb.D4 (gg gk gg_deriv gg_zero gk_deriv)

/-- the polynomial of the derivative -/
def dF (p : ℤ) (L : List ℤ) : List ℤ := ad [0, 0, p] (nx L)

/-- one summand: multiplier, coupling, coefficient of `g`, and the polynomials of the function and of
its derivatives -/
structure At where
  c : ℚ
  a : ℚ
  p : ℤ
  L : List (List ℤ)

/-- the list of polynomials is the list of derivatives -/
def At.ok (N : ℕ) (x : At) : Bool :=
  decide (0 < x.a) && (x.L.getD 1 [] == trm (dF x.p (x.L.getD 0 []))) &&
    (List.range N).all fun j => j == 0 || x.L.getD (j + 1) [] == trm (dF 0 (x.L.getD j []))

noncomputable section

/-- `p g(x) + x L(t)` -/
def gF (p : ℤ) (L : List ℤ) (x : ℝ) : ℝ := p * gg x + x * pv L (x / (1 + x))

theorem gF_trm (p : ℤ) (L : List ℤ) (x : ℝ) : gF p (trm L) x = gF p L x := by
  rw [gF, gF, pv_trm]

theorem pv_dF (p : ℤ) (L : List ℤ) (t : ℝ) : pv (dF p L) t
    = p * t ^ 2 + (pv L t + t * (1 - t) * pv (dv L) t) := by
  rw [dF, pv_ad, pv_nx]
  simp only [pv]
  push_cast
  ring

theorem gF_deriv {x : ℝ} (hx : 0 ≤ x) (p : ℤ) (L : List ℤ) (s : ℝ) :
    HasDerivAt (fun s => gF p L (x * exp s)) (gF 0 (dF p L) (x * exp s)) s := by
  have h0 : HasDerivAt (fun s => x * exp s) (x * exp s) s := (Real.hasDerivAt_exp s).const_mul x
  have hy : 0 ≤ x * exp s := by positivity
  have h5 : HasDerivAt (fun s => gg (x * exp s)) (gk 1 (x * exp s)) s := gk_deriv hx 0 s
  set y := x * exp s with hyd
  have h1 : (1 + y) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun s => 1 + x * exp s) y s := h0.const_add 1
  have h4 : HasDerivAt (fun s => x * exp s / (1 + x * exp s)) (y / (1 + y) * (1 - y / (1 + y))) s := by
    refine (h0.div h2 h1).congr_deriv ?_
    field_simp
    ring
  have h3 := h0.mul ((pv_dv L (y / (1 + y))).comp s h4)
  refine ((h5.const_mul (p : ℝ)).add h3).congr_deriv ?_
  simp only [gF, pv_dF, gk, D4.ql, pv, Function.comp_apply]
  push_cast
  ring

/-- the `j`-th derivative of one summand -/
def At.f (x : At) (j : ℕ) (μ : ℝ) : ℝ :=
  x.c * gF (if j = 0 then x.p else 0) (x.L.getD j []) (x.a * μ)

/-- the `j`-th derivative of the sum -/
def Hj (X : List At) (j : ℕ) (μ : ℝ) : ℝ := (X.map fun x => x.f j μ).sum

theorem At.ok_pos {N : ℕ} {x : At} (h : x.ok N = true) : (0 : ℝ) < x.a := by
  simp only [At.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.1.1

theorem At.f_deriv {N : ℕ} {x : At} (h : x.ok N = true) {m : ℝ} (hm : 0 ≤ m) {j : ℕ} (hj : j < N)
    (s : ℝ) : HasDerivAt (fun s => x.f j (m * exp s)) (x.f (j + 1) (m * exp s)) s := by
  have ha := At.ok_pos h
  simp only [At.ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  have h1 := gF_deriv (mul_nonneg ha.le hm) (if j = 0 then x.p else 0) (x.L.getD j []) s
  have h2 : x.L.getD (j + 1) [] = trm (dF (if j = 0 then x.p else 0) (x.L.getD j [])) := by
    rcases Nat.eq_zero_or_pos j with rfl | h3
    · simpa using h.1.2
    · have h4 := (h.2 j hj).resolve_left h3.ne'
      rwa [ite_eq_right h3.ne']
  simp only [At.f, h2, gF_trm, ite_eq_right (Nat.succ_ne_zero j), ← mul_assoc]
  exact h1.const_mul _

theorem Hj_deriv {N : ℕ} {X : List At} (hX : ∀ x ∈ X, x.ok N = true) {m : ℝ} (hm : 0 ≤ m) {j : ℕ}
    (hj : j < N) (s : ℝ) :
    HasDerivAt (fun s => Hj X j (m * exp s)) (Hj X (j + 1) (m * exp s)) s := by
  induction X with
  | nil => exact hasDerivAt_const _ _
  | cons x X ih =>
    exact (At.f_deriv (hX x (by simp)) hm hj s).add (ih fun y hy => hX y (by simp [hy]))

end

end BeatLieb.D4.One
