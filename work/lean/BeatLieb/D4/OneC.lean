module

public import BeatLieb.V2.OneS
public import BeatLieb.D4.Tay

/-!
# A checker for the inequality of one variable in four dimensions

The tests are those of round 2 with `g` instead of `ρ`, and with the weight `x³/(1+x)²`.
-/

@[expose] public section

namespace BeatLieb.D4.One

open Real Filter Topology Set
open BeatLieb.V2 (pv ad dv nx pv_ad pv_neg pv_dv pv_nx trm pv_trm tay_deriv tay pvQ av shh sh1 ath lgLU
  hsm pvQ_cast av_nonneg av_le pv_shh pv_sh1 pv_head lgLU_sound sum_cast hsm_le sum_abs_le sum_le'
  quad_nonneg)
open BeatLieb.D4 (gg gk gg_deriv gg_zero gk_deriv)

/-! ### The computations -/

/-- bound for `L(t)/t²` on `[0,1]` if `L` has a double zero at `0` -/
def cr (L : List ℤ) : ℚ := av (shh L.tail.tail) 1 / 2 ^ L.tail.tail.length

/-- the first two coefficients vanish -/
def zz (L : List ℤ) : Bool := (L.headD 0 == 0) && (L.tail.headD 0 == 0)

/-- `x³/(1+x)²` -/
def wQ (x : ℚ) : ℚ := x * (x / (1 + x)) ^ 2

/-- lower bound for `c p g(x)` -/
def rhQ (c : ℚ) (p : ℤ) (x : ℚ) : ℚ :=
  if p = 0 then 0 else
  if 0 ≤ c * p then c * p * (x + x / (1 + x) - 2 * (lgLU x).2)
    else c * p * (x + x / (1 + x) - 2 * (lgLU x).1)

/-- the `j`-th derivative without the `g` term -/
def At.v (x : At) (j : ℕ) (m : ℚ) : ℚ :=
  x.c * (x.a * m * pvQ (x.L.getD j []) (x.a * m / (1 + x.a * m)))

/-- lower bound for the function -/
def At.lo (x : At) (m : ℚ) : ℚ := rhQ x.c x.p (x.a * m) + x.v 0 m

/-- bound for the `N`-th derivative on `[0, r]`, `C` is a bound for `cr` -/
def At.r (x : At) (C r : ℚ) : ℚ := |x.c| * (C * wQ (x.a * r))

/-- `f_j(m)/j!` -/
def cf (X : List At) (m : ℚ) (j : ℕ) : ℚ := (X.map fun x => x.v j m).sum / j.factorial

/-- bound for the remainder -/
def rmd (X : List (At × ℚ)) (N : ℕ) (m d : ℚ) : ℚ :=
  (X.map fun x => x.1.r x.2 (m / (1 - d))).sum * d ^ N / (N - 1).factorial

/-- the test at one centre, Taylor polynomial of degree `N = n + 3` -/
def cet (X : List (At × ℚ)) (n : ℕ) (need l m d : ℚ) : Bool :=
  let Y := X.map Prod.fst
  let c0 := (Y.map fun x => x.lo m).sum
  let g := cf Y m
  let K := rmd X (n + 4) m d
  decide (0 < l) && decide (0 < m) && decide (0 < d) && decide (d < 1) && decide (m ≤ l * (1 + d)) &&
  if m ≤ l then
    decide (need ≤ c0) && decide (d * hsm g d (n + 2) 2 + K / d ≤ g 1)
  else
    let b := c0 - need - d ^ 3 * hsm g d (n + 1) 3 - K
    decide (0 ≤ b) && (decide (0 ≤ g 2) && decide (g 1 * g 1 ≤ 4 * g 2 * b)
      || decide (|g 1| * d + |g 2| * d ^ 2 ≤ b))

/-- a chain of centres covers `(l, h]` -/
def cov (X : List (At × ℚ)) (n : ℕ) (need : ℚ) : ℚ → List (ℚ × ℚ) → ℚ → Bool
  | l, [], h => decide (h ≤ l)
  | l, (m, d) :: cs, h => cet X n need l m d && cov X n need (m * (1 + d)) cs h

/-- multiplication by `1-t` -/
def m1 (l : List ℤ) : List ℤ := ad l (0 :: l.map fun a => -a)

/-- the summand of the lower end: `c a³ (1-t)² L₁(t)/t² ≥ lowA` for `t ≤ a r` -/
def At.lowA (x : At) (r : ℚ) : ℚ :=
  let D := m1 (m1 (x.L.getD 1 []).tail.tail)
  x.c * x.a ^ 3 * (D.headD 0 : ℤ) - |x.c| * x.a ^ 3 * (x.a * r * av D.tail (x.a * r))

/-- the derivative is nonnegative on `(0, r]` -/
def lowE (X : List At) (r : ℚ) : Bool :=
  decide (0 < r) && X.all (fun x => zz (x.L.getD 1 [])) &&
    decide (0 ≤ (X.map fun x => x.lowA r).sum)

/-- the summand of the upper end: `c a L₁(t) ≥ uppA` for `1 - t ≤ 1/(1+ar)` -/
def At.uppA (x : At) (r : ℚ) : ℚ :=
  let D := sh1 (x.L.getD 1 [])
  let v := 1 / (1 + x.a * r)
  x.c * x.a * (D.headD 0 : ℤ) - |x.c| * x.a * (v * av D.tail v)

/-- the derivative is nonnegative on `[r, ∞)` -/
def uppE (X : List At) (r : ℚ) : Bool :=
  decide (0 < r) && decide (0 ≤ (X.map fun x => x.uppA r).sum)

/-! ### Soundness -/

noncomputable section

/-- `x³/(1+x)²` -/
def w3 (x : ℝ) : ℝ := x * (x / (1 + x)) ^ 2

theorem w3_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ w3 x := by unfold w3; positivity

theorem w3_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : w3 x ≤ w3 y := by
  have hy := hx.trans hxy
  have h1 : x / (1 + x) ≤ y / (1 + y) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  unfold w3
  gcongr

theorem zz_iff {L : List ℤ} (h : zz L = true) (t : ℝ) : pv L t = t ^ 2 * pv L.tail.tail t := by
  simp only [zz, Bool.and_eq_true, beq_iff_eq] at h
  rw [pv_head L, h.1, pv_head L.tail, h.2]; push_cast; ring

theorem cr_le {L : List ℤ} (h0 : zz L = true) {x : ℝ} (hx : 0 ≤ x) : |gF 0 L x| ≤ cr L * w3 x := by
  have h1 : 0 < 1 + x := by linarith
  set t := x / (1 + x) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one h1).mpr (by linarith)
  have h2 : |pv L.tail.tail t| * 2 ^ L.tail.tail.length ≤ av (shh L.tail.tail) 1 := by
    have h3 := av_le (shh L.tail.tail) (t := 2 * t - 1) (r := 1) (by
      rw [abs_le]; push_cast; constructor <;> linarith)
    rw [pv_shh, show (1 + (2 * t - 1)) / 2 = t by ring, abs_mul, abs_of_pos (by positivity)] at h3
    linarith
  have h3 : gF 0 L x = w3 x * pv L.tail.tail t := by
    rw [gF, ← ht, zz_iff h0, w3, ← ht]
    push_cast
    ring
  have h4 := w3_nonneg hx
  rw [h3, abs_mul, abs_of_nonneg h4, mul_comm, cr]
  refine mul_le_mul_of_nonneg_right ?_ h4
  push_cast
  rwa [le_div_iff₀ (by positivity)]

theorem wQ_cast (x : ℚ) : ((wQ x : ℚ) : ℝ) = w3 x := by
  unfold wQ w3; push_cast; ring

theorem gg_eq {x : ℝ} (hx : 0 ≤ x) : gg x = x + x / (1 + x) - 2 * log (1 + x) := by
  have h1 : 1 + x ≠ 0 := by linarith
  rw [gg]; field_simp; ring

theorem rhQ_le (c : ℚ) (p : ℤ) {x : ℚ} (hx : 0 ≤ x) : ((rhQ c p x : ℚ) : ℝ) ≤ c * (p * gg x) := by
  obtain ⟨h1, h2⟩ := lgLU_sound hx
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  unfold rhQ
  split_ifs with h3 h4
  · simp [h3]
  · have h5 : (0 : ℝ) ≤ c * p := by exact_mod_cast h4
    rw [← mul_assoc]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ h5
    rw [gg_eq hx']
    linarith
  · have h5 : (c : ℝ) * p ≤ 0 := by exact_mod_cast (not_le.mp h4).le
    rw [← mul_assoc]
    push_cast
    refine mul_le_mul_of_nonpos_left ?_ h5
    rw [gg_eq hx']
    linarith

theorem At.v_eq (x : At) {j : ℕ} (hj : j ≠ 0) (m : ℚ) : ((x.v j m : ℚ) : ℝ) = x.f j m := by
  rw [At.v, At.f, ite_eq_right hj, gF]
  push_cast
  rw [pvQ_cast]
  push_cast
  ring

theorem At.lo_le (x : At) {m : ℚ} (hm : 0 ≤ x.a * m) : ((x.lo m : ℚ) : ℝ) ≤ x.f 0 m := by
  have h1 := rhQ_le x.c x.p hm
  rw [At.lo, At.v, At.f, ite_eq_left rfl, gF]
  push_cast at h1 ⊢
  rw [pvQ_cast]
  push_cast
  linarith

/-- the bound `x.2` for the `N`-th derivative is correct -/
def okC (N : ℕ) (x : At × ℚ) : Bool :=
  x.1.ok N && zz (x.1.L.getD N []) && decide (cr (x.1.L.getD N []) ≤ x.2)

theorem At.r_le {N : ℕ} {x : At × ℚ} (hx : okC N x = true) (hN : N ≠ 0) {μ : ℝ} {r : ℚ} (hμ : 0 ≤ μ)
    (hr : μ ≤ r) : |x.1.f N μ| ≤ x.1.r x.2 r := by
  simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have ha := At.ok_pos h1
  have h4 := cr_le h2 (mul_nonneg ha.le hμ)
  have h5 : w3 (x.1.a * μ) ≤ w3 (x.1.a * r) :=
    w3_mono (mul_nonneg ha.le hμ) (mul_le_mul_of_nonneg_left hr ha.le)
  have h6 : (0 : ℝ) ≤ cr (x.1.L.getD N []) := by
    have : 0 ≤ cr (x.1.L.getD N []) := div_nonneg (av_nonneg _ zero_le_one) (by positivity)
    exact_mod_cast this
  rw [At.f, ite_eq_right hN, At.r, abs_mul]
  push_cast
  rw [wQ_cast]
  push_cast
  refine mul_le_mul_of_nonneg_left (h4.trans ?_) (abs_nonneg _)
  exact mul_le_mul (by exact_mod_cast h3) h5 (w3_nonneg (mul_nonneg ha.le hμ))
    (h6.trans (by exact_mod_cast h3))

end

end BeatLieb.D4.One
