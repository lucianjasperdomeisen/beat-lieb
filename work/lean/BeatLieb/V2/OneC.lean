module

public import BeatLieb.V2.Tay
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Rat.Cast.Order

/-!
# A checker for the inequality of one variable

All computations are done with rational numbers. `cov` covers an interval by centres `m` with radius
`d` in `log μ`, `lowE` and `uppE` treat the two ends. The theorems say that these tests are sound.
-/

@[expose] public section

namespace BeatLieb.V2

open Real Filter Topology Set

/-! ### The computations -/

/-- value of a polynomial at a rational point -/
def pvQ : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: l, t => a + t * pvQ l t

/-- `∑ |aᵢ| tⁱ` -/
def av : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: l, t => |(a : ℚ)| + t * av l t

/-- coefficients in the variable `2t-1`, times `2^length` -/
def shh : List ℤ → List ℤ
  | [] => []
  | a :: l => ad [a * 2 ^ (l.length + 1)] (ad (shh l) (0 :: shh l))

/-- coefficients in the variable `1-t` -/
def sh1 : List ℤ → List ℤ
  | [] => []
  | a :: l => ad [a] (ad (sh1 l) (0 :: (sh1 l).map fun a => -a))

/-- bound for `L(t)/(2t)` on `[0,1]` if `L(0) = 0` -/
def cr (L : List ℤ) : ℚ := av (shh L.tail) 1 / 2 ^ (L.tail.length + 1)

/-- `x²/(1+x)` -/
def wQ (x : ℚ) : ℚ := x * (x / (1 + x))

/-- `∑_{i ≤ k < i+n} t^(2k+1)/(2k+1)`, where `q = t^(2i+1)`, `r = t²` -/
def ath : ℕ → ℚ → ℚ → ℕ → ℚ
  | 0, _, _, _ => 0
  | n + 1, r, q, i => q / (2 * i + 1) + ath n r (q * r) (i + 1)

/-- lower and upper bound for `log (1+x)` -/
def lgLU (x : ℚ) : ℚ × ℚ :=
  let k := Nat.log2 ((1 + x).num.toNat / (1 + x).den)
  let z := (1 + x) / 2 ^ k
  let t := (z - 1) / (z + 1)
  let r := t * t
  let s := 2 * ath 10 r t 0
  let e := 2 * (|t| * r ^ 10 / (1 - r))
  (k * (6931471803 / 10000000000) + (s - e), k * (6931471808 / 10000000000) + (s + e))

/-- lower bound for `c p ρ(x)` -/
def rhQ (c : ℚ) (p : ℤ) (x : ℚ) : ℚ :=
  if p = 0 then 0 else
  if 0 ≤ c * p then c * p * (wQ x - 3 / 2 * (x - (lgLU x).1))
    else c * p * (wQ x - 3 / 2 * (x - (lgLU x).2))

/-- the `j`-th derivative without the `ρ` term -/
def At.v (x : At) (j : ℕ) (m : ℚ) : ℚ :=
  x.c * (x.a * m * pvQ (x.L.getD j []) (x.a * m / (1 + x.a * m)) / 2)

/-- lower bound for the function -/
def At.lo (x : At) (m : ℚ) : ℚ := rhQ x.c x.p (x.a * m) + x.v 0 m

/-- bound for the `N`-th derivative on `[0, r]`, `C` is a bound for `cr` -/
def At.r (x : At) (C r : ℚ) : ℚ := |x.c| * (C * wQ (x.a * r))

/-- `f_j(m)/j!` -/
def cf (X : List At) (m : ℚ) (j : ℕ) : ℚ := (X.map fun x => x.v j m).sum / j.factorial

/-- `|g j| + d |g (j+1)| + …`, `n` terms -/
def hsm (g : ℕ → ℚ) (d : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, j => |g j| + d * hsm g d n (j + 1)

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

/-- the summand of the lower end: `c a² (1-t) L₁(t)/t ≥ lowA` for `t ≤ a r` -/
def At.lowA (x : At) (r : ℚ) : ℚ :=
  let l := (x.L.getD 1 []).tail
  let D := ad l (0 :: l.map fun a => -a)
  x.c * x.a ^ 2 * (D.headD 0 : ℤ) - |x.c| * x.a ^ 2 * (x.a * r * av D.tail (x.a * r))

/-- the derivative is nonnegative on `(0, r]` -/
def lowE (X : List At) (r : ℚ) : Bool :=
  decide (0 < r) && X.all (fun x => (x.L.getD 1 []).headD 0 == 0) &&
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

theorem pvQ_cast (l : List ℤ) (t : ℚ) : ((pvQ l t : ℚ) : ℝ) = pv l t := by
  induction l with
  | nil => simp [pvQ, pv]
  | cons a l ih => simp only [pvQ, pv]; push_cast; rw [ih]

theorem av_nonneg (l : List ℤ) {t : ℚ} (ht : 0 ≤ t) : 0 ≤ av l t := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (abs_nonneg _) (mul_nonneg ht ih)

theorem av_le (l : List ℤ) {t : ℝ} {r : ℚ} (h : |t| ≤ r) : |pv l t| ≤ av l r := by
  have hr : (0 : ℝ) ≤ r := (abs_nonneg t).trans h
  induction l with
  | nil => simp [pv, av]
  | cons a l ih =>
    simp only [pv, av]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul h ih (abs_nonneg _) hr

theorem pv_shh (l : List ℤ) (v : ℝ) : pv (shh l) v = 2 ^ l.length * pv l ((1 + v) / 2) := by
  induction l with
  | nil => simp [shh, pv]
  | cons a l ih =>
    simp only [shh, pv_ad, pv, ih, List.length_cons]
    push_cast
    ring

theorem pv_sh1 (l : List ℤ) (v : ℝ) : pv (sh1 l) v = pv l (1 - v) := by
  induction l with
  | nil => simp [sh1, pv]
  | cons a l ih =>
    simp only [sh1, pv_ad, pv, pv_neg, ih]
    push_cast
    ring

theorem pv_head (l : List ℤ) (t : ℝ) : pv l t = ((l.headD 0 : ℤ) : ℝ) + t * pv l.tail t := by
  cases l <;> simp [pv]

theorem cr_le {L : List ℤ} (h0 : L.headD 0 = 0) {x : ℝ} (hx : 0 ≤ x) : |gF 0 L x| ≤ cr L * wt x := by
  have h1 : 0 < 1 + x := by linarith
  set t := x / (1 + x) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one h1).mpr (by linarith)
  have h2 : |pv L.tail t| * 2 ^ L.tail.length ≤ av (shh L.tail) 1 := by
    have h3 := av_le (shh L.tail) (t := 2 * t - 1) (r := 1) (by
      rw [abs_le]; push_cast; constructor <;> linarith)
    rw [pv_shh, show (1 + (2 * t - 1)) / 2 = t by ring, abs_mul, abs_of_pos (by positivity)] at h3
    linarith
  have h3 : gF 0 L x = wt x * (pv L.tail t / 2) := by
    rw [gF, ← ht, pv_head, h0, wt, ht]
    push_cast
    field_simp
    ring
  have h4 := wt_nonneg hx
  rw [h3, abs_mul, abs_of_nonneg h4, mul_comm, cr]
  refine mul_le_mul_of_nonneg_right ?_ h4
  push_cast
  rw [abs_div, abs_two, pow_succ, div_le_div_iff₀ two_pos (by positivity)]
  nlinarith

theorem wQ_cast (x : ℚ) : ((wQ x : ℚ) : ℝ) = wt x := by
  unfold wQ wt; push_cast; ring

theorem ath_eq (t : ℚ) (n i : ℕ) : ((ath n (t * t) (t ^ (2 * i + 1)) i : ℚ) : ℝ)
    = ∑ k ∈ Finset.range n, (t : ℝ) ^ (2 * (i + k) + 1) / (2 * ((i + k : ℕ) : ℝ) + 1) := by
  induction n generalizing i with
  | zero => simp [ath]
  | succ n ih =>
    rw [Finset.sum_range_succ', ath, show t ^ (2 * i + 1) * (t * t) = t ^ (2 * (i + 1) + 1) by ring]
    push_cast
    rw [ih (i + 1)]
    push_cast
    rw [add_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (by simp)
    rw [show i + 1 + k = i + (k + 1) by ring, show (i : ℝ) + 1 + k = i + (k + 1) by ring]

theorem lgLU_sound {x : ℚ} (hx : 0 ≤ x) :
    ((lgLU x).1 : ℝ) ≤ log (1 + x) ∧ log (1 + x) ≤ (lgLU x).2 := by
  simp only [lgLU]
  set k := Nat.log2 ((1 + x).num.toNat / (1 + x).den)
  set z := (1 + x) / 2 ^ k with hz
  set t := (z - 1) / (z + 1) with ht
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hz0 : (0 : ℝ) < z := by rw [hz]; push_cast; positivity
  have ht' : (t : ℝ) = (z - 1) / (z + 1) := by rw [ht]; push_cast; rfl
  have h1 : |(t : ℝ)| < 1 := by
    rw [ht', abs_div, div_lt_one (abs_pos.mpr (by linarith)), abs_of_pos (show (0 : ℝ) < z + 1 by linarith),
      abs_lt]
    constructor <;> linarith
  have h2 := sum_range_sub_log_div_le h1 10
  have h3 : (1 + (t : ℝ)) / (1 - t) = z := by
    rw [ht']; field_simp; ring
  have h4 : log (1 + (x : ℝ)) = k * log 2 + log z := by
    have : (1 + (x : ℝ)) = 2 ^ k * z := by rw [hz]; push_cast; field_simp
    rw [this, log_mul (by positivity) hz0.ne', log_pow]
  have h5 := ath_eq t 10 0
  simp only [mul_zero, zero_add, pow_one] at h5
  have h6 : |(t : ℝ)| ^ (2 * 10 + 1) / (1 - (t : ℝ) ^ 2) = |(t : ℝ)| * (t * t) ^ 10 / (1 - t * t) := by
    rw [← pow_two, pow_succ, pow_mul, sq_abs]; ring
  rw [h3, h6, abs_le] at h2
  have h7 := log_two_gt_d9
  have h8 := log_two_lt_d9
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h9 := mul_le_mul_of_nonneg_left h7.le hk
  have h10 := mul_le_mul_of_nonneg_left h8.le hk
  rw [h4]
  push_cast
  rw [h5]
  norm_num at h9 h10 ⊢
  constructor <;> linarith [h2.1, h2.2]

theorem rhQ_le (c : ℚ) (p : ℤ) {x : ℚ} (hx : 0 ≤ x) : ((rhQ c p x : ℚ) : ℝ) ≤ c * (p * rho x) := by
  obtain ⟨h1, h2⟩ := lgLU_sound hx
  unfold rhQ
  split_ifs with h3 h4
  · simp [h3]
  · have h5 : (0 : ℝ) ≤ c * p := by exact_mod_cast h4
    rw [← mul_assoc]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ h5
    rw [wQ_cast, rho]
    linarith
  · have h5 : (c : ℝ) * p ≤ 0 := by exact_mod_cast (not_le.mp h4).le
    rw [← mul_assoc]
    push_cast
    refine mul_le_mul_of_nonpos_left ?_ h5
    rw [wQ_cast, rho]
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
  x.1.ok N && ((x.1.L.getD N []).headD 0 == 0) && decide (cr (x.1.L.getD N []) ≤ x.2)

theorem At.r_le {N : ℕ} {x : At × ℚ} (hx : okC N x = true) (hN : N ≠ 0) {μ : ℝ} {r : ℚ} (hμ : 0 ≤ μ)
    (hr : μ ≤ r) : |x.1.f N μ| ≤ x.1.r x.2 r := by
  simp only [okC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have ha := At.ok_pos h1
  have h4 := cr_le h2 (mul_nonneg ha.le hμ)
  have h5 : wt (x.1.a * μ) ≤ wt (x.1.a * r) :=
    wt_mono (mul_nonneg ha.le hμ) (mul_le_mul_of_nonneg_left hr ha.le)
  have h6 : (0 : ℝ) ≤ cr (x.1.L.getD N []) := by
    have : 0 ≤ cr (x.1.L.getD N []) := div_nonneg (av_nonneg _ zero_le_one) (by positivity)
    exact_mod_cast this
  rw [At.f, ite_eq_right hN, At.r, abs_mul]
  push_cast
  rw [wQ_cast]
  push_cast
  refine mul_le_mul_of_nonneg_left (h4.trans ?_) (abs_nonneg _)
  exact mul_le_mul (by exact_mod_cast h3) h5 (wt_nonneg (mul_nonneg ha.le hμ))
    (h6.trans (by exact_mod_cast h3))

theorem sum_cast {β : Type*} (l : List β) (f : β → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map fun x => ((f x : ℚ) : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [Rat.cast_add, ih]

theorem hsm_le (g : ℕ → ℚ) {d : ℚ} {s : ℝ} (hs : |s| ≤ d) (n j : ℕ) :
    |∑ i ∈ Finset.range n, (g (j + i) : ℝ) * s ^ i| ≤ hsm g d n j := by
  induction n generalizing j with
  | zero => simp [hsm]
  | succ n ih =>
    rw [Finset.sum_range_succ', hsm]
    have h1 : ∑ i ∈ Finset.range n, (g (j + (i + 1)) : ℝ) * s ^ (i + 1)
        = s * ∑ i ∈ Finset.range n, (g (j + 1 + i) : ℝ) * s ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + (i + 1) = j + 1 + i by ring]; ring
    rw [h1, add_comm]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [abs_mul]
    exact mul_le_mul hs (ih (j + 1)) (abs_nonneg _) ((abs_nonneg s).trans hs)

end

end BeatLieb.V2
