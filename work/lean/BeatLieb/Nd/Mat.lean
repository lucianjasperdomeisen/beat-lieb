module

public import BeatLieb.Upper
public import BeatLieb.Birman
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matrices of operators

`HK ν K = K^ν` with the Hilbert norm. `mat A` is the operator with the matrix `A` of operators on `K`,
`dia X` is `X` on every component.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate ENNReal

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

set_option linter.unusedSectionVars false

variable {ν : ℕ}

/-- `K^ν` as a Hilbert space -/
def HK (ν : ℕ) (K : Type*) := PiLp 2 fun _ : Fin ν => K

section gen
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

instance : NormedAddCommGroup (HK ν K) := inferInstanceAs (NormedAddCommGroup (PiLp 2 fun _ : Fin ν => K))
instance : InnerProductSpace ℂ (HK ν K) :=
  inferInstanceAs (InnerProductSpace ℂ (PiLp 2 fun _ : Fin ν => K))
instance [CompleteSpace K] : CompleteSpace (HK ν K) :=
  inferInstanceAs (CompleteSpace (PiLp 2 fun _ : Fin ν => K))
instance [SecondCountableTopology K] : SecondCountableTopology (HK ν K) :=
  inferInstanceAs (SecondCountableTopology (PiLp 2 fun _ : Fin ν => K))

/-- the components of a vector -/
def HK.co (u : HK ν K) (a : Fin ν) : K := WithLp.ofLp (p := 2) (V := Fin ν → K) u a

instance : CoeFun (HK ν K) fun _ => Fin ν → K := ⟨HK.co⟩

/-- the vector with the components `f` -/
def hv (f : Fin ν → K) : HK ν K := WithLp.toLp 2 f

theorem hv_apply (f : Fin ν → K) (a : Fin ν) : hv f a = f a := rfl
theorem hk_ext {u v : HK ν K} (h : ∀ a, u a = v a) : u = v := PiLp.ext h
theorem add_co (u v : HK ν K) (a : Fin ν) : (u + v) a = u a + v a := rfl
theorem sub_co (u v : HK ν K) (a : Fin ν) : (u - v) a = u a - v a := rfl
theorem neg_co (u : HK ν K) (a : Fin ν) : (-u) a = -(u a) := rfl
theorem zero_co (a : Fin ν) : (0 : HK ν K) a = 0 := rfl
theorem smul_co (c : ℂ) (u : HK ν K) (a : Fin ν) : (c • u) a = c • u a := rfl

theorem inner_co (u v : HK ν K) : ⟪u, v⟫ = ∑ a, ⟪u a, v a⟫ :=
  PiLp.inner_apply (𝕜 := ℂ) (f := fun _ : Fin ν => K) u v

theorem norm_sq_co (u : HK ν K) : ‖u‖ ^ 2 = ∑ a, ‖u a‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin ν => K) u

theorem norm_co_le (u : HK ν K) (a : Fin ν) : ‖u a‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_co]
  exact Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun b _ => by positivity) (Finset.mem_univ a)

/-- the component `a` -/
def pr (a : Fin ν) : HK ν K →L[ℂ] K :=
  LinearMap.mkContinuous { toFun := fun u => u a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun u => by rw [one_mul]; exact norm_co_le u a

theorem pr_apply (a : Fin ν) (u : HK ν K) : pr a u = u a := rfl

theorem sum_co {ι : Type*} (s : Finset ι) (u : ι → HK ν K) (a : Fin ν) :
    (∑ i ∈ s, u i) a = ∑ i ∈ s, u i a := map_sum (pr a) u s

theorem norm_le_sum (u : HK ν K) : ‖u‖ ≤ ∑ a, ‖u a‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun a _ => norm_nonneg _)
  rw [norm_sq_co]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg _

/-- the vector with `x` in the component `b` -/
def so (b : Fin ν) : K →L[ℂ] HK ν K :=
  LinearMap.mkContinuous
    { toFun := fun x => hv fun a => if a = b then x else 0
      map_add' := fun x y => hk_ext fun a => by
        rw [add_co, hv_apply, hv_apply, hv_apply]; split_ifs <;> simp
      map_smul' := fun c x => hk_ext fun a => by
        rw [smul_co, hv_apply, hv_apply, RingHom.id_apply]; split_ifs <;> simp }
    1 fun x => by
      rw [one_mul]
      refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg _)
      rw [norm_sq_co, Finset.sum_eq_single b]
      · change ‖(if b = b then x else 0)‖ ^ 2 = _
        rw [ite_eq_left rfl]
      · intro a _ ha
        change ‖(if a = b then x else 0)‖ ^ 2 = _
        rw [ite_eq_right ha]; simp
      · intro h; exact absurd (Finset.mem_univ b) h

theorem so_apply (b : Fin ν) (x : K) (a : Fin ν) : so b x a = if a = b then x else 0 := rfl

theorem norm_so (b : Fin ν) (x : K) : ‖so b x‖ = ‖x‖ := by
  have h : ‖so b x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_co, Finset.sum_eq_single b]
    · rw [so_apply, ite_eq_left rfl]
    · intro a _ ha; rw [so_apply, ite_eq_right ha]; simp
    · intro h; exact absurd (Finset.mem_univ b) h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem inner_so (b : Fin ν) (x : K) (u : HK ν K) : ⟪so b x, u⟫ = ⟪x, u b⟫ := by
  rw [inner_co, Finset.sum_eq_single b]
  · rw [so_apply, ite_eq_left rfl]
  · intro a _ ha; rw [so_apply, ite_eq_right ha, inner_zero_left]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem sum_so (u : HK ν K) : ∑ b, so b (u b) = u := by
  refine hk_ext fun a => ?_
  rw [sum_co]
  simp only [so_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem op_ext {A B : HK ν K →L[ℂ] HK ν K} (h : ∀ u a, A u a = B u a) : A = B :=
  ContinuousLinearMap.ext fun u => hk_ext (h u)

/-- `(u_b)_b ↦ (∑_b A_ab u_b)_a` -/
def mat (A : Fin ν → Fin ν → K →L[ℂ] K) : HK ν K →L[ℂ] HK ν K :=
  ∑ a, ∑ b, so a ∘L A a b ∘L pr b

theorem mat_apply (A : Fin ν → Fin ν → K →L[ℂ] K) (u : HK ν K) (a : Fin ν) :
    mat A u a = ∑ b, A a b (u b) := by
  have h : mat A u = ∑ c, ∑ b, so c (A c b (u b)) := by
    simp only [mat, _root_.sum_apply]; rfl
  rw [h, sum_co, Finset.sum_eq_single a]
  · rw [sum_co]; simp only [so_apply, ite_true]
  · intro c _ hc
    rw [sum_co]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [so_apply, ite_eq_right (Ne.symm hc)]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `X` on every component -/
def dia (X : K →L[ℂ] K) : HK ν K →L[ℂ] HK ν K := mat fun a b => if a = b then X else 0

theorem dia_apply (X : K →L[ℂ] K) (u : HK ν K) (a : Fin ν) : dia X u a = X (u a) := by
  rw [dia, mat_apply, Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]; rfl
  · intro h; exact absurd (Finset.mem_univ a) h

theorem mat_mul (A B : Fin ν → Fin ν → K →L[ℂ] K) :
    mat A * mat B = mat fun a c => ∑ b, A a b * B b c := by
  refine op_ext fun u a => ?_
  change mat A (mat B u) a = _
  simp only [mat_apply, map_sum, _root_.sum_apply]
  rw [Finset.sum_comm]
  rfl

theorem dia_mul_mat (X : K →L[ℂ] K) (A : Fin ν → Fin ν → K →L[ℂ] K) :
    dia X * mat A = mat fun a b => X * A a b := by
  refine op_ext fun u a => ?_
  change dia X (mat A u) a = _
  rw [dia_apply, mat_apply, mat_apply, map_sum]; rfl

theorem mat_mul_dia (X : K →L[ℂ] K) (A : Fin ν → Fin ν → K →L[ℂ] K) :
    mat A * dia X = mat fun a b => A a b * X := by
  refine op_ext fun u a => ?_
  change mat A (dia X u) a = _
  rw [mat_apply, mat_apply]
  simp only [dia_apply]; rfl

theorem mat_add (A B : Fin ν → Fin ν → K →L[ℂ] K) :
    mat A + mat B = mat fun a b => A a b + B a b := by
  refine op_ext fun u a => ?_
  change (mat A u + mat B u) a = _
  rw [add_co, mat_apply, mat_apply, mat_apply, ← Finset.sum_add_distrib]; rfl

theorem mat_sub (A B : Fin ν → Fin ν → K →L[ℂ] K) :
    mat A - mat B = mat fun a b => A a b - B a b := by
  refine op_ext fun u a => ?_
  change (mat A u - mat B u) a = _
  rw [sub_co, mat_apply, mat_apply, mat_apply, ← Finset.sum_sub_distrib]; rfl

theorem dia_mul (X Y : K →L[ℂ] K) : (dia X * dia Y : HK ν K →L[ℂ] HK ν K) = dia (X * Y) := by
  refine op_ext fun u a => ?_
  change dia X (dia Y u) a = _
  simp only [dia_apply]; rfl

theorem dia_add (X Y : K →L[ℂ] K) : (dia X + dia Y : HK ν K →L[ℂ] HK ν K) = dia (X + Y) := by
  refine op_ext fun u a => ?_
  change (dia X u + dia Y u) a = _
  rw [add_co]; simp only [dia_apply]; rfl

theorem dia_sub (X Y : K →L[ℂ] K) : (dia X - dia Y : HK ν K →L[ℂ] HK ν K) = dia (X - Y) := by
  refine op_ext fun u a => ?_
  change (dia X u - dia Y u) a = _
  rw [sub_co]; simp only [dia_apply]; rfl

theorem dia_neg (X : K →L[ℂ] K) : (-dia X : HK ν K →L[ℂ] HK ν K) = dia (-X) := by
  refine op_ext fun u a => ?_
  change (-dia X u) a = _
  rw [neg_co]; simp only [dia_apply]; rfl

theorem dia_smul (c : ℂ) (X : K →L[ℂ] K) : (c • dia X : HK ν K →L[ℂ] HK ν K) = dia (c • X) := by
  refine op_ext fun u a => ?_
  change (c • dia X u) a = _
  rw [smul_co]; simp only [dia_apply]; rfl

theorem dia_one : (dia 1 : HK ν K →L[ℂ] HK ν K) = 1 := by
  refine op_ext fun u a => ?_
  rw [dia_apply]; rfl

theorem dia_zero : (dia 0 : HK ν K →L[ℂ] HK ν K) = 0 := by
  refine op_ext fun u a => ?_
  rw [dia_apply]; rfl

theorem dia_sum {ι : Type*} (s : Finset ι) (X : ι → K →L[ℂ] K) :
    (∑ i ∈ s, dia (X i) : HK ν K →L[ℂ] HK ν K) = dia (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dia_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, dia_add]

theorem norm_dia_le (X : K →L[ℂ] K) : ‖(dia X : HK ν K →L[ℂ] HK ν K)‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_co, norm_sq_co, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [dia_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2

theorem hasDerivAt_dia {F : ℝ → K →L[ℂ] K} {F' : K →L[ℂ] K} {t : ℝ} (h : HasDerivAt F F' t) :
    HasDerivAt (fun s => (dia (F s) : HK ν K →L[ℂ] HK ν K)) (dia F') t := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)).trans_isLittleO h
  rw [one_mul, op_real_smul, op_real_smul, dia_smul, dia_sub, dia_sub]
  exact norm_dia_le _

theorem dia_so (X : K →L[ℂ] K) (b : Fin ν) (x : K) : dia X (so b x) = so b (X x) := by
  refine hk_ext fun a => ?_
  rw [dia_apply, so_apply, so_apply]; split_ifs <;> simp

variable [CompleteSpace K]

theorem star_mat (A : Fin ν → Fin ν → K →L[ℂ] K) : star (mat A) = mat fun a b => star (A b a) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [inner_co, inner_co]
  simp only [mat_apply, sum_inner, inner_sum, inner_star_left]
  exact Finset.sum_comm

theorem star_dia (X : K →L[ℂ] K) : star (dia X : HK ν K →L[ℂ] HK ν K) = dia (star X) := by
  rw [dia, star_mat, dia]
  congr 1; funext a b
  rcases eq_or_ne a b with rfl | h
  · rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right h.symm, star_zero]

end gen

end

end BeatLieb.V2.Nd
