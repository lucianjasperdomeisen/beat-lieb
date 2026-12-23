module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Positive semidefinite integer matrices

`Z` is given by the rows of its upper triangle. `chol ds Z` runs the Cholesky algorithm with integer
pivots `ds` and rounding. If it succeeds, then `∑ Z_ab β(v_a, v_b) ≥ 0` for every nonnegative form.
-/

@[expose] public section

namespace BeatLieb.V2

/-! ### The algorithm -/

/-- `row - a l`, missing entries are zero -/
def sbr (a : ℤ) (l : List ℤ) (row : List ℤ) : List ℤ :=
  List.rec (motive := fun _ => List ℤ → List ℤ) (fun row => row)
    (fun b _ ih row => List.rec (motive := fun _ => List ℤ) (Int.neg (Int.mul a b) :: ih [])
      (fun x row _ => Int.sub x (Int.mul a b) :: ih row) row) l row

/-- `Z - l lᵀ - diag r` -/
def upd (l : List ℤ) (r : List ℤ) (Z : List (List ℤ)) : List (List ℤ) :=
  List.rec (motive := fun _ => List ℤ → List (List ℤ) → List (List ℤ)) (fun _ Z => Z)
    (fun a l ih r Z => (Int.sub (Int.sub ((Z.headD []).headD 0) (Int.mul a a)) (r.headD 0)
      :: sbr a l (Z.headD []).tail) :: ih r.tail Z.tail) l r Z

/-- sum of a list -/
def smZ (l : List ℤ) : ℤ := List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun a _ ih => Int.add a ih) l

/-- Cholesky with integer pivots -/
def chol (ds : List ℕ) (Z : List (List ℤ)) : Bool :=
  List.rec (motive := fun _ => List (List ℤ) → Bool) (fun Z => Z.isEmpty)
    (fun d _ ih Z => List.rec (motive := fun _ => Bool) true (fun z Zs _ =>
      Nat.ble 1 d && (decide (Int.add (Int.mul (Int.ofNat d) (Int.ofNat d))
        (smZ (z.tail.map fun x => Int.emod x (Int.ofNat d))) ≤ z.headD 0) &&
        ih (upd (z.tail.map fun x => Int.ediv x (Int.ofNat d))
          (z.tail.map fun x => Int.emod x (Int.ofNat d)) Zs))) Z) ds Z

/-! ### Forms -/

noncomputable section

variable {V : Type}

/-- `∑ z_i f(v_i)` -/
def linR (f : V → ℝ) : List ℤ → List V → ℝ
  | a :: z, v :: vs => a * f v + linR f z vs
  | [], _ => 0
  | _ :: _, [] => 0

/-- `∑_ab Z_ab β(v_a, v_b)` for a symmetric matrix given by its upper triangle -/
def qR (β : V → V → ℝ) : List (List ℤ) → List V → ℝ
  | z :: Z, v :: vs => ((z.headD 0 : ℤ) : ℝ) * β v v + 2 * linR (β v) z.tail vs + qR β Z vs
  | [], _ => 0
  | _ :: _, [] => 0

/-- `∑_ab y_a y_b β(v_a, v_b)` -/
def qd (β : V → V → ℝ) : List ℤ → List V → ℝ
  | a :: y, v :: vs => a * a * β v v + 2 * a * linR (β v) y vs + qd β y vs
  | [], _ => 0
  | _ :: _, [] => 0

@[simp] theorem linR_nil (f : V → ℝ) (vs : List V) : linR f [] vs = 0 := by cases vs <;> rfl
@[simp] theorem linR_nil' (f : V → ℝ) (z : List ℤ) : linR f z [] = 0 := by cases z <;> rfl
@[simp] theorem qR_nil' (β : V → V → ℝ) (Z : List (List ℤ)) : qR β Z [] = 0 := by cases Z <;> rfl
@[simp] theorem qd_nil (β : V → V → ℝ) (vs : List V) : qd β [] vs = 0 := by cases vs <;> rfl
@[simp] theorem qd_nil' (β : V → V → ℝ) (y : List ℤ) : qd β y [] = 0 := by cases y <;> rfl

theorem linR_headtail (f : V → ℝ) (z : List ℤ) (v : V) (vs : List V) :
    linR f z (v :: vs) = ((z.headD 0 : ℤ) : ℝ) * f v + linR f z.tail vs := by
  cases z <;> simp [linR]

theorem linR_sbr (f : V → ℝ) (a : ℤ) (l row : List ℤ) (vs : List V) :
    linR f (sbr a l row) vs = linR f row vs - a * linR f l vs := by
  induction l generalizing row vs with
  | nil => simp [sbr]
  | cons b l ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      have e1 : sbr a (b :: l) row = (row.headD 0 - a * b) :: sbr a l row.tail := by
        cases row with
        | nil => rw [List.headD_nil, zero_sub]; rfl
        | cons x row => rfl
      rw [e1, linR, ih, linR_headtail f row, linR]
      push_cast
      ring

theorem qR_headtail (β : V → V → ℝ) (Z : List (List ℤ)) (v : V) (vs : List V) :
    qR β Z (v :: vs) = (((Z.headD []).headD 0 : ℤ) : ℝ) * β v v
      + 2 * linR (β v) (Z.headD []).tail vs + qR β Z.tail vs := by
  cases Z with
  | nil => simp [qR]
  | cons z Z => rfl

theorem qR_upd (β : V → V → ℝ) (l r : List ℤ) (hr : r.length = l.length) (Z : List (List ℤ))
    (vs : List V) : qR β (upd l r Z) vs = qR β Z vs - qd β l vs - linR (fun w => β w w) r vs := by
  induction l generalizing r Z vs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hr
    simp [upd]
  | cons a l ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      have e1 : upd (a :: l) r Z = (((Z.headD []).headD 0 - a * a - r.headD 0 : ℤ)
        :: sbr a l (Z.headD []).tail) :: upd l r.tail Z.tail := rfl
      rw [e1, qR, ih r.tail (by simp [hr]), qR_headtail β Z, qd, linR_headtail _ r]
      simp only [List.headD_cons, List.tail_cons, linR_sbr]
      push_cast
      ring

/-- the point evaluations are values of integer vectors -/
theorem unit_vec (β : V → V → ℝ) {vs : List V} {w : V} (hw : w ∈ vs) :
    ∃ y : List ℤ, (∀ f : V → ℝ, linR f y vs = f w) ∧ qd β y vs = β w w := by
  induction vs with
  | nil => simp at hw
  | cons v vs ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨[1], fun f => by simp [linR], by simp [qd]⟩
    · obtain ⟨y, h1, h2⟩ := ih hw
      exact ⟨0 :: y, fun f => by simp [linR, h1], by simp [qd, h2]⟩

theorem linR_rem {b : ℝ} (hb : 0 ≤ b) {f g : V → ℝ} {r : List ℤ} (hr : ∀ x ∈ r, 0 ≤ x) {vs : List V}
    (h : ∀ w ∈ vs, 0 ≤ b + 2 * f w + g w) :
    0 ≤ ((r.sum : ℤ) : ℝ) * b + 2 * linR f r vs + linR g r vs := by
  induction r generalizing vs with
  | nil => simp
  | cons a r ih =>
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast hr a (by simp)
    have hr' : ∀ x ∈ r, 0 ≤ x := fun x hx => hr x (by simp [hx])
    cases vs with
    | nil =>
      have h1 : (0 : ℝ) ≤ ((a :: r).sum : ℤ) := by exact_mod_cast List.sum_nonneg hr
      simpa using mul_nonneg h1 hb
    | cons v vs =>
      have h1 := ih hr' (vs := vs) fun w hw => h w (List.mem_cons_of_mem _ hw)
      have h2 := mul_nonneg ha (h v (by simp))
      simp only [linR, List.sum_cons]
      push_cast
      linarith

theorem linR_div (f : V → ℝ) (d : ℤ) (z : List ℤ) (vs : List V) : linR f z vs
    = d * linR f (z.map fun x => x / d) vs + linR f (z.map fun x => x % d) vs := by
  induction z generalizing vs with
  | nil => simp
  | cons a z ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      have h1 : (a : ℝ) = d * ((a / d : ℤ) : ℝ) + ((a % d : ℤ) : ℝ) := by
        exact_mod_cast (Int.mul_ediv_add_emod a d).symm
      simp only [List.map_cons, linR]
      rw [ih]
      nth_rewrite 1 [h1]
      ring

theorem smZ_eq (l : List ℤ) : smZ l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.sum_cons, ← ih]; rfl

/-- **soundness of the test** -/
theorem chol_sound (β : V → V → ℝ) (ds : List ℕ) (Z : List (List ℤ)) (vs : List V)
    (h : chol ds Z = true) (hβ : ∀ y : List ℤ, 0 ≤ qd β y vs) : 0 ≤ qR β Z vs := by
  induction ds generalizing Z vs with
  | nil =>
    have : Z = [] := List.isEmpty_iff.mp h
    rw [this]
    exact le_of_eq (by cases vs <;> rfl)
  | cons d ds ih =>
    cases Z with
    | nil => exact le_of_eq (by cases vs <;> rfl)
    | cons z Zs =>
      cases vs with
      | nil => simp
      | cons v vs =>
        set l := z.tail.map fun x => x / (d : ℤ) with hl
        set r := z.tail.map fun x => x % (d : ℤ) with hr
        have h1 : (Nat.ble 1 d && (decide ((d : ℤ) * d + smZ r ≤ z.headD 0)
          && chol ds (upd l r Zs))) = true := h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, smZ_eq] at h1
        obtain ⟨hd, h2, h3⟩ := h1
        have hv : ∀ y : List ℤ, 0 ≤ qd β y vs := fun y => by
          have := hβ (0 :: y)
          simpa [qd] using this
        have h4 := ih _ vs h3 hv
        rw [qR_upd β l r (by simp [hl, hr])] at h4
        have hvv : 0 ≤ β v v := by
          have := hβ [1]
          simpa [qd] using this
        have h5 := hβ ((d : ℤ) :: l)
        rw [qd] at h5
        have h6 := linR_div (β v) d z.tail vs
        rw [← hl, ← hr] at h6
        have h7 : ∀ w ∈ vs, 0 ≤ β v v + 2 * β v w + β w w := fun w hw => by
          obtain ⟨y, e1, e2⟩ := unit_vec β hw
          have := hβ (1 :: y)
          rw [qd, e1, e2] at this
          push_cast at this
          linarith
        have h8 := linR_rem hvv (f := β v) (g := fun w => β w w) (r := r) (fun x hx => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
          exact Int.emod_nonneg _ (by omega)) h7
        have h9 : ((d : ℝ) * d + (r.sum : ℤ)) * β v v ≤ ((z.headD 0 : ℤ) : ℝ) * β v v :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hvv
        rw [qR, h6]
        push_cast at h5 h6 ⊢
        nlinarith

end

end BeatLieb.V2
