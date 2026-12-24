module

public import BeatLieb.V2.Sqz
public import BeatLieb.D4.Rpk

/-!
# Packed evaluation of the squares in four dimensions

`grz` evaluates `gr` at the packed class values, `btr` the form on two rows of a block. `Rp.bt` links it
with the real value, and `block_nonneg` says that a block with a positive matrix is nonnegative.
-/

@[expose] public section

namespace BeatLieb.D4

open BeatLieb.V2 (ix cod key N0 look dcp trw vkb chn cht ix_eq dcp_eq cod_nil cod_cons cod_append s16
  cod_s16 perm_of_code nrm key_inj look_lf look_nd cht_nd look_spec)
open BeatLieb.V2 (W TB sm1 Rp)
open BeatLieb.V2 (ixm cdm cdr gtn cds lpc linZ qZ nsm cdm_eq cdr_eq gtn_eq cds_eq qR_split
  chol chol_sound linR qR qd linR_nil linR_nil' qR_nil' qd_nil qd_nil')

/-- `(-1)^n` -/
def sgn : Kd → ℤ
  | .k0 => 1 | .k1 => -1 | .S2 => 1 | .A2 => 1

/-- sum over the terms of the tensor kernel -/
noncomputable def grt (t : V2.Tr) (k : Kd) (m b : ℕ) (s : List ℕ) : ℤ :=
  sm1 (fun y => Int.mul y.1 (TB t (key m (Nat.add b (cds m s y.2))))) k.ker

/-- packed value of `gr` -/
noncomputable def grz (t : V2.Tr) (k : Kd) (F : Fm) (μ ν : Mo) : ℤ :=
  Int.mul (sgn k) (sm1 (fun x => Int.mul x.1
    (grt t k (Nat.add (Nat.add (Nat.add μ.t x.2.1) ν.t) F.l)
      (Nat.add (cdm (Nat.add (Nat.add (Nat.add μ.t x.2.1) ν.t) F.l) μ.e)
        (Nat.add (cdr (Nat.add (Nat.add (Nat.add μ.t x.2.1) ν.t) F.l) (Nat.add μ.t x.2.1) ν.t ν.e)
          (lpc (Nat.add (Nat.add (Nat.add μ.t x.2.1) ν.t) F.l) μ.t x.2.2)))
      (μ.f ++ ν.f.map fun g => Nat.add (Nat.add μ.t x.2.1) (Nat.sub ν.t g)))) F.mid)

/-- packed value of the form on two rows -/
noncomputable def btr (t : V2.Tr) (k : Kd) (F : Fm) (X Y : List (ℤ × Mo)) : ℤ :=
  sm1 (fun x => sm1 (fun y => Int.mul (Int.mul x.1 y.1) (grz t k F x.2 y.2)) Y) X

/-- number of factors `G` in the middle, at most -/
def Fm.q : Fm → ℕ
  | .u r _ => r
  | .V => 2

/-- test of a monomial -/
def mob (k : Kd) (F : Fm) (μ : Mo) : Bool :=
  decide (μ.f.length = k.n) && (μ.f.all (fun g => Nat.ble g μ.t) &&
    (μ.e.all (fun p => Nat.ble p.1 μ.t && Nat.ble p.2 μ.t) &&
      (decide (((k.n + 2 * μ.e.length : ℕ) : ℤ) - 2 * μ.t ≤ F.s) &&
        Nat.ble (2 * μ.t + F.q + F.l) 8)))

/-- types whose kernels vanish on symmetric tensors -/
def Kd.as : Kd → Bool
  | .A2 => true | _ => false

/-- the coefficients of a row add up to zero, and all its monomials have the same shape -/
def balb (X : List (ℤ × Mo)) : Bool :=
  X.all (fun x => X.all fun y => Nat.beq x.2.t y.2.t && Nat.beq x.2.e.length y.2.e.length) &&
    decide ((X.map Prod.fst).sum = 0)

/-- test of a row, `s` bounds the sum of the absolute values -/
def rob (k : Kd) (F : Fm) (s : ℕ) (X : List (ℤ × Mo)) : Bool :=
  X.all (fun x => mob k F x.2) && (Nat.ble (X.map fun x => x.1.natAbs).sum s && (k.as || balb X))

theorem lpc_eq (m t : ℕ) (b : Bool) :
    cod ((lpP t b).map fun p => (p.1 % m, p.2 % m)) = lpc m t b := by
  cases b <;> rfl

theorem cod_gwp (μ ν : Mo) (q m : ℕ) (lp : Bool) (p : List (ℕ × ℕ)) :
    cod ((gwp μ ν q lp p).map fun p => (p.1 % m, p.2 % m))
      = cdm m μ.e + (cdr m (μ.t + q) ν.t ν.e + lpc m μ.t lp)
        + cds m (μ.f ++ ν.f.map fun g => μ.t + q + (ν.t - g)) p := by
  rw [gwp, List.map_append, List.map_append, List.map_append, cod_append, cod_append, cod_append,
    cdm_eq, cdr_eq, cds_eq, lpc_eq]
  ring

/-! ### Linking -/

theorem mob_ok {k : Kd} {F : Fm} {μ : Mo} (h : mob k F μ = true) :
    μ.ok k F ∧ 2 * μ.t + F.q + F.l ≤ 8 := by
  simp only [mob, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

theorem mid_q {F : Fm} : ∀ x ∈ F.mid, x.2.1 ≤ F.q := by
  cases F with
  | u r l => simp [Fm.mid, Fm.q]
  | V => decide

theorem sgn_eq (k : Kd) : ((sgn k : ℤ) : ℝ) = (-1) ^ k.n := by
  cases k <;> simp [sgn, Kd.n]

/-- a bound for the number of words, with multiplicity -/
def kap' (k : Kd) (F : Fm) : ℕ :=
  (F.mid.map fun x => x.1.natAbs * (k.ker.map fun y => y.1.natAbs * 1).sum).sum

variable {rp t : V2.Tr} {T : ℕ → List (ℕ × ℕ) → ℝ}

theorem Rp.gr (h : cht rp t = true) (hT : TF T) {k : Kd} {F : Fm} {μ ν : Mo} (hμ : mob k F μ = true)
    (hν : mob k F ν = true) : Rp (tv T t) (kap' k F) (gr T k F μ ν) (grz t k F μ ν) := by
  obtain ⟨h1, h2⟩ := mob_ok hμ
  obtain ⟨h3, h4⟩ := mob_ok hν
  have key : ∀ x ∈ F.mid, ∀ y ∈ k.ker, Rp (tv T t) 1
      (T (μ.t + x.2.1 + ν.t + F.l) ((gwp μ ν x.2.1 x.2.2 y.2).map fun p =>
        (p.1 % (μ.t + x.2.1 + ν.t + F.l), p.2 % (μ.t + x.2.1 + ν.t + F.l))))
      (TB t (V2.key (μ.t + x.2.1 + ν.t + F.l)
        (cdm (μ.t + x.2.1 + ν.t + F.l) μ.e + (cdr (μ.t + x.2.1 + ν.t + F.l) (μ.t + x.2.1) ν.t ν.e
          + lpc (μ.t + x.2.1 + ν.t + F.l) μ.t x.2.2)
        + cds (μ.t + x.2.1 + ν.t + F.l) (μ.f ++ ν.f.map fun g => μ.t + x.2.1 + (ν.t - g)) y.2))) := by
    intro x hx y hy
    have h5 := bp_len h1 h3 hx
    have h6 := mid_q x hx
    have h7 : (gwp μ ν x.2.1 x.2.2 y.2).length = (bp μ ν x.2.1 x.2.2).length + k.n := by
      rw [gwp_eq, List.length_append, List.length_map, ker_length k y hy]
    rw [← cod_gwp]
    refine Rp.word h hT ⟨⟨by rw [List.length_map]; omega, fun p hp => ?_⟩, by omega⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  have h8 := (Rp.lsum (τ := tv T t) (l := F.mid) fun x hx =>
    ((Rp.lsum (l := k.ker) fun y hy => (key x hx y hy).smul y.1)).smul x.1).smul (sgn k)
  rw [sgn_eq] at h8
  refine Rp.mono (z := grz t k F μ ν) (r := D4.gr T k F μ ν) h8 (le_of_eq ?_)
  have h9 : (sgn k).natAbs = 1 := by cases k <;> rfl
  rw [h9, one_mul]
  rfl

/-- the form on two rows -/
noncomputable def btR (T : ℕ → List (ℕ × ℕ) → ℝ) (k : Kd) (F : Fm) (X Y : List (ℤ × Mo)) : ℝ :=
  (X.map fun x => (Y.map fun y => ((x.1 * y.1 : ℤ) : ℝ) * gr T k F x.2 y.2).sum).sum

theorem Rp.bt (h : cht rp t = true) (hT : TF T) {k : Kd} {F : Fm} {s : ℕ} {X Y : List (ℤ × Mo)}
    (hX : rob k F s X = true) (hY : rob k F s Y = true) :
    Rp (tv T t) (s * s * kap' k F) (btR T k F X Y) (btr t k F X Y) := by
  simp only [rob, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hX hY
  have h1 := Rp.lsum (τ := tv T t) (l := X) fun x hx => Rp.lsum (l := Y) fun y hy =>
    (Rp.gr h hT (hX.1 x hx) (hY.1 y hy)).smul (x.1 * y.1)
  refine Rp.mono (z := btr t k F X Y) (r := btR T k F X Y) h1 ?_
  have h2 : ∀ x : ℤ × Mo, (Y.map fun y => (x.1 * y.1).natAbs * kap' k F).sum
      = x.1.natAbs * ((Y.map fun y => y.1.natAbs).sum * kap' k F) := fun x => by
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun y _ => by rw [Int.natAbs_mul]; ring)
  simp only [h2]
  rw [List.sum_map_mul_right, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hX.2.1 hY.2.1)

/-! ### Squares are nonnegative -/

section
variable (T) (k : Kd) (F : Fm)

/-- the form on real combinations of monomials -/
noncomputable def bl (P Q : List (ℝ × Mo)) : ℝ :=
  (P.map fun p => (Q.map fun q => p.1 * q.1 * gr T k F p.2 q.2).sum).sum

/-- a row as a real combination, with a factor -/
def rcm (a : ℤ) (X : List (ℤ × Mo)) : List (ℝ × Mo) := X.map fun x => (((a * x.1 : ℤ) : ℝ), x.2)

/-- `∑ y_a X_a` -/
def cmb : List ℤ → List (List (ℤ × Mo)) → List (ℝ × Mo)
  | a :: y, X :: Xs => rcm a X ++ cmb y Xs
  | [], _ => []
  | _ :: _, [] => []

theorem bl_append_left (P P' Q : List (ℝ × Mo)) : bl T k F (P ++ P') Q = bl T k F P Q + bl T k F P' Q := by
  simp [bl]

theorem bl_append_right (P Q Q' : List (ℝ × Mo)) :
    bl T k F P (Q ++ Q') = bl T k F P Q + bl T k F P Q' := by
  induction P with
  | nil => simp [bl]
  | cons p P ih =>
    simp only [bl, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]; ring

theorem bl_rcm (a b : ℤ) (X Y : List (ℤ × Mo)) :
    bl T k F (rcm a X) (rcm b Y) = a * b * btR T k F X Y := by
  simp only [bl, rcm, btR, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  push_cast
  ring

theorem bl_cmb (a : ℤ) (X : List (ℤ × Mo)) (y : List ℤ) (Xs : List (List (ℤ × Mo))) :
    bl T k F (rcm a X) (cmb y Xs) = a * linR (btR T k F X) y Xs := by
  induction y generalizing Xs with
  | nil => simp [cmb, bl]
  | cons b y ih =>
    cases Xs with
    | nil => simp [cmb, bl]
    | cons Y Xs => rw [cmb, bl_append_right, ih, bl_rcm, linR]; ring

variable {T k F}

theorem bl_symm (hT : TF T) {P Q : List (ℝ × Mo)} (hP : ∀ p ∈ P, p.2.ok k F) (hQ : ∀ q ∈ Q, q.2.ok k F) :
    bl T k F P Q = bl T k F Q P := by
  have h1 : ∀ (P Q : List (ℝ × Mo)) (f : ℝ × Mo → ℝ × Mo → ℝ),
      (P.map fun p => (Q.map fun q => f p q).sum).sum = (Q.map fun q => (P.map fun p => f p q).sum).sum := by
    intro P Q f
    induction P with
    | nil => simp
    | cons p P ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]
  rw [bl, h1, bl]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [hT.sym k F _ _ (hP p hp) (hQ q hq)]
  ring

theorem rcm_ok {a : ℤ} {X : List (ℤ × Mo)} (hX : ∀ x ∈ X, x.2.ok k F) :
    ∀ p ∈ rcm a X, p.2.ok k F := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact hX x hx

theorem cmb_ok {y : List ℤ} {Xs : List (List (ℤ × Mo))} (hX : ∀ X ∈ Xs, ∀ x ∈ X, x.2.ok k F) :
    ∀ p ∈ cmb y Xs, p.2.ok k F := by
  induction y generalizing Xs with
  | nil => simp [cmb]
  | cons a y ih =>
    cases Xs with
    | nil => simp [cmb]
    | cons X Xs =>
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact rcm_ok (hX X (by simp)) p hp
      · exact ih (fun Y hY => hX Y (by simp [hY])) p hp

theorem qd_eq (hT : TF T) {y : List ℤ} {Xs : List (List (ℤ × Mo))} (hX : ∀ X ∈ Xs, ∀ x ∈ X, x.2.ok k F) :
    qd (btR T k F) y Xs = bl T k F (cmb y Xs) (cmb y Xs) := by
  induction y generalizing Xs with
  | nil => simp [cmb, bl]
  | cons a y ih =>
    cases Xs with
    | nil => simp [cmb, bl]
    | cons X Xs =>
      have h1 := rcm_ok (a := a) (hX X (by simp))
      have h2 : ∀ p ∈ cmb y Xs, p.2.ok k F := cmb_ok fun Y hY => hX Y (by simp [hY])
      rw [cmb, bl_append_left, bl_append_right, bl_append_right, bl_symm hT h2 h1, bl_cmb, bl_rcm, qd,
        ih fun Y hY => hX Y (by simp [hY])]
      ring

theorem bal_rcm {a : ℤ} {X : List (ℤ × Mo)} (h : balb X = true) (θ : ℕ → ℕ → ℂ) :
    ((rcm a X).map fun p => (p.1 : ℂ) * θ p.2.t p.2.e.length).sum = 0 := by
  simp only [balb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  cases X with
  | nil => simp [rcm]
  | cons x X =>
    have h3 : ((rcm a (x :: X)).map fun p => (p.1 : ℂ) * θ p.2.t p.2.e.length).sum
        = ((a * ((x :: X).map Prod.fst).sum : ℤ) : ℂ) * θ x.2.t x.2.e.length := by
      rw [← List.sum_map_mul_left, rcm, List.map_map]
      have h4 : ∀ Y : List (ℤ × Mo), (∀ y ∈ Y, y ∈ x :: X) →
          (Y.map ((fun p : ℝ × Mo => (p.1 : ℂ) * θ p.2.t p.2.e.length)
            ∘ fun x => (((a * x.1 : ℤ) : ℝ), x.2))).sum
          = (((Y.map fun y => a * y.1).sum : ℤ) : ℂ) * θ x.2.t x.2.e.length := by
        intro Y hY
        induction Y with
        | nil => simp
        | cons y Y ih =>
          have h5 := h1 x (by simp) y (hY y (by simp))
          have h6 := Nat.eq_of_beq_eq_true h5.1
          have h7 := Nat.eq_of_beq_eq_true h5.2
          rw [List.map_cons, List.sum_cons, ih fun z hz => hY z (by simp [hz]), List.map_cons,
            List.sum_cons]
          simp only [Function.comp_apply, h6, h7]
          push_cast
          ring
      exact h4 _ fun y hy => hy
    rw [h3, h2]
    simp

theorem bal_cmb {y : List ℤ} {Xs : List (List (ℤ × Mo))} (h : ∀ X ∈ Xs, balb X = true)
    (θ : ℕ → ℕ → ℂ) : ((cmb y Xs).map fun p => (p.1 : ℂ) * θ p.2.t p.2.e.length).sum = 0 := by
  induction y generalizing Xs with
  | nil => simp [cmb]
  | cons a y ih =>
    cases Xs with
    | nil => simp [cmb]
    | cons X Xs =>
      rw [cmb, List.map_append, List.sum_append, bal_rcm (h X (by simp)),
        ih fun Y hY => h Y (by simp [hY]), add_zero]

/-- **a block with a positive matrix is nonnegative** -/
theorem block_nonneg (hT : TF T) (hF : F.ok = true) {s : ℕ} {R : List (List (ℤ × Mo))}
    (hR : ∀ X ∈ R, rob k F s X = true) {ds : List ℕ} {Z : List (List ℤ)} (hZ : chol ds Z = true) :
    0 ≤ qR (btR T k F) Z R := by
  have h1 : ∀ X ∈ R, ∀ x ∈ X, x.2.ok k F := fun X hX x hx => by
    have := hR X hX
    simp only [rob, Bool.and_eq_true, List.all_eq_true] at this
    exact (mob_ok (this.1 x hx)).1
  refine chol_sound _ ds Z R hZ fun y => ?_
  rw [qd_eq hT h1]
  refine hT.sq k F hF _ (cmb_ok h1) ?_
  cases hk : k.as with
  | true => left; cases k <;> simp [Kd.as] at hk ⊢
  | false =>
    right
    refine bal_cmb fun X hX => ?_
    have := hR X hX
    simp only [rob, Bool.and_eq_true, Bool.or_eq_true, hk] at this
    simpa using this.2.2

end

end BeatLieb.D4
