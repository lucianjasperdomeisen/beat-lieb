module

public import BeatLieb.D4.Nd.WeakR

/-!
# Words in `G` and `V`

Traces of words in the resolvent `G = (-Δ + aV + E)⁻¹` and the potential `V`, and their derivatives in
the coupling `a` and in the energy `E`. A word with one `V` is a pure kernel, a word with two `V` has no
first order part.
-/

@[expose] public section

namespace BeatLieb.D4.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E4 → ℂ} (h : RT φ)

/-! ### Words -/

/-- letters at one parameter: `false` is the resolvent, `true` the potential -/
def rv (a E : ℝ) : Bool → RKm ν
  | false => Par.rg h a E
  | true => KOp.at (Vr h w1) ()

/-- words at one parameter -/
def rvw (a E : ℝ) : List Bool → RKm ν
  | [] => RKm.one
  | b :: F => (rv h a E b).mul (rvw a E F)

/-- the renormalised trace of a word -/
def vt (a E : ℝ) (F : List Bool) : ℂ := RKm.tr (rvw h a E F)

/-- number of resolvents -/
def ng (F : List Bool) : ℤ := (F.count false : ℤ)
/-- number of potentials -/
def nv (F : List Bool) : ℕ := F.count true

theorem ng_append (F F' : List Bool) : ng (F ++ F') = ng F + ng F' := by simp [ng]
theorem nv_append (F F' : List Bool) : nv (F ++ F') = nv F + nv F' := by simp [nv]

namespace Par
variable {J : Type} {w : Wt J} {α e : J → ℝ} (P : Par w α e)

/-- a letter as a family -/
def vl : Bool → KOp ν w
  | false => P.Gr h
  | true => Vr h w

/-- a word as a family -/
def vw (F : List Bool) : KOp ν w := (F.map (P.vl h)).prod

@[simp] theorem vw_nil : P.vw h [] = 1 := rfl
@[simp] theorem vw_cons (a : Bool) (F : List Bool) : P.vw h (a :: F) = P.vl h a * P.vw h F := by
  simp [vw]
theorem vw_append (F F' : List Bool) : P.vw h (F ++ F') = P.vw h F * P.vw h F' := by simp [vw]

theorem vl_a (b : Bool) (i : J) : KOp.at (P.vl h b) i = rv h (α i) (e i) b := by cases b <;> rfl

theorem vw_a (F : List Bool) (i : J) : KOp.at (P.vw h F) i = rvw h (α i) (e i) F := by
  induction F with
  | nil => exact KOp.one_a i
  | cons a F ih => rw [vw_cons, KOp.mul_a, vl_a, ih]; rfl

theorem tr_vw (F : List Bool) (i : J) : KOp.tr (P.vw h F) i = vt h (α i) (e i) F := by
  rw [KOp.tr_a, vw_a]; rfl

/-- the classes of a word -/
theorem vw_cls (F : List Bool) : KOp.W (-2 * ng F + 2 * nv F) (P.vw h F) ∧
    (1 ≤ nv F → KOp.Kn (-2 * ng F) (P.vw h F)) ∧ (2 ≤ nv F → KOp.Pn (-2 * ng F) (P.vw h F)) := by
  induction F with
  | nil => exact ⟨KOp.W.one, by simp [nv], by simp [nv]⟩
  | cons b F ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases b with
    | false =>
      have e1 : ng (false :: F) = ng F + 1 := by simp [ng]
      have e2 : nv (false :: F) = nv F := by simp [nv]
      rw [e1, e2, vw_cons]
      exact ⟨((P.W_Gr h).mul h1).mono (by omega), fun h' => ((P.W_Gr h).mul_Kn (h2 h')).mono (by omega),
        fun h' => ((P.W_Gr h).mul_Pn (h3 h')).mono (by omega)⟩
    | true =>
      have e1 : ng (true :: F) = ng F := by simp [ng]
      have e2 : nv (true :: F) = nv F + 1 := by simp [nv]
      rw [e1, e2, vw_cons]
      refine ⟨((W_Vr h).mul h1).mono (by push_cast; omega), fun _ => ?_, fun h' => ?_⟩
      · rcases Nat.eq_zero_or_pos (nv F) with h0 | h0
        · rw [h0] at h1
          exact ((kn_Vr h).mul_W h1).mono (by push_cast; omega)
        · exact ((kn_Vr h).mul (h2 h0)).kn.mono (by omega)
      · exact ((kn_Vr h).mul (h2 (by omega))).mono (by omega)

/-- words with a trace -/
theorem tc_vw {F : List Bool} (hF : (3 ≤ ng F ∧ 2 ≤ nv F) ∨ (nv F : ℤ) < ng F) :
    KOp.Tc (P.vw h F) := by
  obtain ⟨h1, -, h3⟩ := P.vw_cls h F
  rcases hF with ⟨h4, h5⟩ | h4
  · exact (h3 h5).tc (by omega)
  · exact h1.tc (by omega)

end Par

section
variable {a E : ℝ} (ha : 0 ≤ a) (hE : 0 < E)
include ha hE

/-- cyclicity -/
theorem vt_cyc (F F' : List Bool) (h1 : 2 ≤ nv F + nv F') (h2 : 3 ≤ ng F + ng F') :
    vt h a E (F ++ F') = vt h a E (F' ++ F) := by
  have P := pt ha hE
  have h3 := P.vw_cls h F
  have h4 := P.vw_cls h F'
  rw [← P.tr_vw h (F ++ F') (), ← P.tr_vw h (F' ++ F) (), P.vw_append, P.vw_append]
  rcases Nat.eq_zero_or_pos (nv F) with h5 | h5
  · have h6 := h3.1
    rw [h5] at h6
    exact ((h4.2.2 (by omega)).tr_comm h6 (by push_cast; omega) ()).symm
  rcases Nat.eq_zero_or_pos (nv F') with h7 | h7
  · have h6 := h4.1
    rw [h7] at h6
    exact (h3.2.2 (by omega)).tr_comm h6 (by push_cast; omega) ()
  · exact (h3.2.1 h5).tr_comm (h4.2.1 h7) (by omega) ()

theorem vt_rev (F : List Bool) : vt h a E F.reverse = conj (vt h a E F) := by
  have P := pt ha hE
  have h1 : ∀ F, star (P.vw h F) = P.vw h F.reverse := fun F => by
    induction F with
    | nil => simp
    | cons b F ih =>
      rw [P.vw_cons, star_mul, ih, List.reverse_cons, P.vw_append]
      cases b <;> simp [Par.vl, star_Vr, P.star_Gr]
  rw [← P.tr_vw h F.reverse (), ← h1, KOp.tr_star, P.tr_vw]

end

/-! ### The traces that are used -/

/-- `tr G` -/
def tA (a E : ℝ) : ℝ := (vt h a E [false]).re
/-- `tr G²` -/
def tG (a E : ℝ) : ℝ := (vt h a E [false, false]).re
/-- `tr GVG` -/
def tB (a E : ℝ) : ℝ := (vt h a E [false, true, false]).re
/-- `tr GVGVG` -/
def tU (a E : ℝ) : ℝ := (vt h a E [false, true, false, true, false]).re
/-- `tr GVGVGVG` -/
def tX (a E : ℝ) : ℝ := (vt h a E [false, true, false, true, false, true, false]).re
/-- `tr (GV)³` -/
def tW (a E : ℝ) : ℝ := (vt h a E [false, true, false, true, false, true]).re

/-! ### Expansions in the coupling and in the energy -/

/-- `A = A₀ + x A₁ + x² R` with all terms in one class -/
def Jt (p : KOp ν wx → Prop) (A A₀ A₁ : KOp ν wx) : Prop :=
  p A₀ ∧ p A₁ ∧ ∃ R, p R ∧ A = A₀ + X * A₁ + X * (X * R)

theorem Jt.mul {p q r : KOp ν wx → Prop} (hpq : ∀ {A B}, p A → q B → r (A * B))
    (ha : ∀ {A B}, r A → r B → r (A + B)) (hX : ∀ {A}, r A → r (X * A)) {A A₀ A₁ B B₀ B₁ : KOp ν wx}
    (hA : Jt p A A₀ A₁) (hB : Jt q B B₀ B₁) : Jt r (A * B) (A₀ * B₀) (A₁ * B₀ + A₀ * B₁) := by
  obtain ⟨a0, a1, R, r1, rfl⟩ := hA
  obtain ⟨b0, b1, S, r2, rfl⟩ := hB
  refine ⟨hpq a0 b0, ha (hpq a1 b0) (hpq a0 b1),
    A₀ * S + A₁ * B₁ + R * B₀ + X * (A₁ * S + R * B₁) + X * (X * (R * S)), ?_, ?_⟩
  · exact ha (ha (ha (ha (hpq a0 r2) (hpq a1 b1)) (hpq r1 b0)) (hX (ha (hpq a1 r2) (hpq r1 b1))))
      (hX (hX (hpq r1 r2)))
  · simp only [mul_add, add_mul, mul_assoc, X_left]
    abel

theorem Jt.imp {p q : KOp ν wx → Prop} (hpq : ∀ {A}, p A → q A) {A A₀ A₁ : KOp ν wx}
    (hA : Jt p A A₀ A₁) : Jt q A A₀ A₁ := by
  obtain ⟨a0, a1, R, r1, h⟩ := hA
  exact ⟨hpq a0, hpq a1, R, hpq r1, h⟩

theorem Jt.jet {s : ℤ} {A A₀ A₁ : KOp ν wx} (hA : Jt (KOp.W s) A A₀ A₁) : IsJet s 0 A A₀ A₁ := by
  obtain ⟨a0, a1, R, r1, h⟩ := hA
  exact ⟨a0, by rwa [sub_zero], R, by rwa [sub_zero], h⟩

theorem IsJet.jt {s : ℤ} {A A₀ A₁ : KOp ν wx} (hA : IsJet s 0 A A₀ A₁) : Jt (KOp.W s) A A₀ A₁ := by
  obtain ⟨a0, a1, R, r1, h⟩ := hA
  rw [sub_zero] at a1 r1
  exact ⟨a0, a1, R, r1, h⟩

/-- the expansion of `GVGVGV` as an operator of trace class -/
theorem jet_W {G' G D : KOp ν wx} (hG : IsJet (-2) 0 G' G D) :
    IsJet (-2) 0 (G' * Vr h wx * (G' * Vr h wx) * (G' * Vr h wx))
      (G * Vr h wx * (G * Vr h wx) * (G * Vr h wx))
      ((D * Vr h wx * (G * Vr h wx) + G * Vr h wx * (D * Vr h wx)) * (G * Vr h wx)
        + G * Vr h wx * (G * Vr h wx) * (D * Vr h wx)) := by
  have hV : Jt (KOp.Kn 0) (Vr h wx) (Vr h wx) 0 :=
    ⟨kn_Vr h, KOp.Kn.zero 0, 0, KOp.Kn.zero 0, by simp⟩
  have h1 : Jt (KOp.Kn (-2)) (G' * Vr h wx) (G * Vr h wx) (D * Vr h wx) := by
    have := hG.jt.mul (r := KOp.Kn (-2)) (fun hA hB => (hA.mul_Kn hB).mono (by norm_num))
      (fun hA hB => hA.add hB) (fun hA => (W_X.mul_Kn hA).mono (by norm_num)) hV
    rwa [mul_zero, add_zero] at this
  have h2 := h1.mul (r := KOp.Pn (-4)) (fun hA hB => (hA.mul hB).mono (by norm_num))
    (fun hA hB => hA.add hB) (fun hA => (W_X.mul_Pn hA).mono (by norm_num)) h1
  have h3 := h2.mul (r := KOp.Pn (-6)) (fun hA hB => (hA.kn.mul hB).mono (by norm_num))
    (fun hA hB => hA.add hB) (fun hA => (W_X.mul_Pn hA).mono (by norm_num)) h1
  exact (h3.imp fun hA => hA.toW.mono (by norm_num)).jet

/-- change of variables from `x` to `a = (1+x)α` -/
theorem deriv_ray {f : ℝ → ℂ} {c : ℂ} {α : ℝ} (hα : α ≠ 0)
    (h : HasDerivAt (fun x => f ((1 + x) * α)) (α * c) 0) : HasDerivAt (fun a => (f a).re) c.re α := by
  have h1 : HasDerivAt (fun a : ℝ => a / α - 1) (1 / α) α := ((hasDerivAt_id α).div_const α).sub_const 1
  have h2 : (fun a : ℝ => a / α - 1) α = 0 := by simp [hα]
  have h3 : HasDerivAt (fun x => f ((1 + x) * α)) (α * c) ((fun a : ℝ => a / α - 1) α) := by rwa [h2]
  have h4 := h3.scomp α h1
  have h5 : ((fun x => f ((1 + x) * α)) ∘ fun a : ℝ => a / α - 1) = f := by
    funext a; simp only [Function.comp_apply]; congr 1; field_simp; ring
  rw [h5] at h4
  have h6 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt α h4
  refine h6.congr_deriv ?_
  have h7 : (1 / α) • ((α : ℂ) * c) = c := by
    rw [Complex.real_smul]; push_cast; field_simp
  rw [h7]; rfl

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e)
include hα he

/-- the coupling `(1+x)α` -/
theorem pa : Par wx (fun x => (1 + x.1) * α) (fun _ => e) := ⟨D4.pa hα he⟩

theorem cst_vl (b : Bool) : Cst ((p0 hα he).vl h b) := by
  cases b with
  | false => exact fun _ _ => fun _ _ => rfl
  | true => exact fun _ _ => fun _ _ => rfl

theorem cst_vw (F : List Bool) : Cst ((p0 hα he).vw h F) := by
  induction F with
  | nil => exact Cst.one
  | cons b F ih => rw [Par.vw_cons]; exact (cst_vl h hα he b).mul ih

/-- `∂G = -α GVG` for the coupling `(1+x)α` -/
theorem jet_a : IsJet (-2) 0 ((pa hα he).Gr h) ((p0 hα he).Gr h)
    ((-α : ℂ) • ((p0 hα he).Gr h * Vr h wx * (p0 hα he).Gr h)) := by
  have hca : (p0 hα he).ca ν = (α : ℂ) • (1 : KOp ν wx) := by
    have h0 : (D4.p0 hα he).ca = (α : ℂ) • (1 : D4.KOp wx) :=
      D4.KOp.ext' (fun i p => by rw [D4.KOp.smul_D]; simp [D4.Par.ca, D4.KOp.cc])
        (fun i p q => by rw [D4.KOp.smul_k]; simp [D4.Par.ca, D4.KOp.cc])
        fun i p q => by rw [D4.KOp.smul_k1]; simp [D4.Par.ca, D4.KOp.cc]
    have h0' := congrArg (KOp.di (ν := ν)) h0
    rwa [← KOp.di_smul, KOp.di_one] at h0'
  have h1 : (pa hα he).ca ν = (p0 hα he).ca ν + X * (p0 hα he).ca ν := by
    have h0 : (D4.pa hα he).ca = (D4.p0 hα he).ca + D4.X * (D4.p0 hα he).ca :=
      D4.KOp.ext' (fun i p => by simp [D4.Par.ca, D4.KOp.cc, D4.X]; ring)
        (fun i p q => by simp [D4.Par.ca, D4.KOp.cc, D4.X, D4.KOp.mul_k])
        fun i p q => by simp [D4.Par.ca, D4.KOp.cc, D4.X, D4.KOp.mul_k1]
    have h0' := congrArg (KOp.di (ν := ν)) h0
    rwa [← KOp.di_add, ← KOp.di_mul] at h0'
  have hH : (pa hα he).Hr h = (p0 hα he).Hr h + X * ((p0 hα he).ca ν * Vr h wx) + X * (X * 0) := by
    have h2 : (pa hα he).ce ν = (p0 hα he).ce ν := rfl
    rw [Par.Hr, Par.Hr, h1, h2]
    simp only [add_mul, mul_assoc, mul_zero]
    abel
  have h3 := IsJet.inv le_rfl ((p0 hα he).Hr_mul_Gr h) ((pa hα he).Gr_mul_Hr h)
    ((p0 hα he).W_Gr h) ((pa hα he).W_Gr h) hH
    (by simpa using (((p0 hα he).W_ca.mul (W_Vr h)).mono (t := 2) (by norm_num))) (KOp.W.zero _)
  have h4 : -((p0 hα he).Gr h * ((p0 hα he).ca ν * Vr h wx) * (p0 hα he).Gr h)
      = (-α : ℂ) • ((p0 hα he).Gr h * Vr h wx * (p0 hα he).Gr h) := by
    rw [hca]; simp
  rwa [h4] at h3

/-- `∂G = -e G²` for the energy `(1+x)e` -/
theorem jet_e : IsJet (-2) 0 ((pe hα he).Gr h) ((p0 hα he).Gr h)
    ((-e : ℂ) • ((p0 hα he).Gr h * (p0 hα he).Gr h)) := by
  have h1 := jet_en h hα he none
  have h2 : (-e : ℂ) • dI ((p0 hα he).lt h) (loop []) none
      = (-e : ℂ) • ((p0 hα he).Gr h * (p0 hα he).Gr h) := by simp [dI, loop, Par.lt]
  rw [h2] at h1
  exact h1

end

end

end BeatLieb.D4.Nd
