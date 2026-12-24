module

public import BeatLieb.V2.Crt
public import BeatLieb.Nd.Gram

/-!
# The functional has the properties that the certificate uses
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {ν : ℕ} {φ : Fin ν → Fin ν → E3 → ℂ} (h : RT φ)

section
variable {α e : ℝ} (hα : 0 ≤ α) (he : 0 < e) (E : ℝ)

theorem Ph_symm {s : ℤ} {M N : List Lt} (hs : 2 * s + od M + od N ≤ -2)
    (hM : star ((pt hα he).wd h M) = (pt hα he).wd h M)
    (hN : star ((pt hα he).wd h N) = (pt hα he).wd h N) (A B : Ws ν s) :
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

theorem V_symm (A B : Ws ν 0) : Fm.ph h hα he E .V A B = Fm.ph h hα he E .V B A := by
  have h1 := Ph_symm h hα he (s := 0) (M := [none]) (N := []) (by decide) (star_rep h hα he 1)
    (star_rep h hα he 0) A B
  have h2 := Ph_symm h hα he (s := 0) (M := [none, none]) (N := []) (by decide) (star_rep h hα he 2)
    (star_rep h hα he 0) A B
  have h3 := Finset.sum_congr rfl fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    Ph_symm h hα he (od_loop a) (star_loop h hα he a) (star_rep h hα he 0) A B
  rw [V_ph h hα he E A B, V_ph h hα he E B A, h1, h2, h3]

theorem Fm.ph_symm (F : Fm) (A B : Ws ν F.s) : Fm.ph h hα he E F A B = Fm.ph h hα he E F B A := by
  cases F with
  | u r l =>
    exact congrArg (E ^ (r + l) * ·) (Ph_symm h hα he _ (star_rep h hα he r) (star_rep h hα he l) A B)
  | V => exact V_symm h hα he E A B

include hα he in
theorem gr_symm (hE : 0 < E) {F : Fm} {k : Kd} {μ ρ : Mo} (hμ : μ.ok k F) (hρ : ρ.ok k F) :
    gr (Tw h α E e) k F μ ρ = gr (Tw h α E e) k F ρ μ := by
  rw [gr_eq h hα he E hE hμ hρ, gr_eq h hα he E hE hρ hμ, sI_comm]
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
  sym _ _ _ _ hμ hρ := gr_symm h hα he E hE hμ hρ
  sq _ _ hF ms hms h0 := gr_pos h hα he E hE hEe hF ms hms h0

end

theorem TT_TF {δ : ℝ} (hδ : 0 ≤ δ) (s σ : ℝ) : TF (TT h δ s σ) := by
  have h1 : 0 < Real.exp s * (Real.exp σ + δ) := by positivity
  refine Tw_TF h (Real.exp_pos s).le h1 _ (Real.exp_pos _) ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos s).le

end

end BeatLieb.V2.Nd
