module

public import BeatLieb.Nd.Lift
public import BeatLieb.Nd.Stat
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Algebra.Order.Star.Real

/-!
# The bound for all dimensions, matrix-valued potentials

The inequality `LaptevWeidl k` is brought into the form that is used in `Lift.lean`: the matrix of
`Δ + U` on an orthonormal family is diagonalised.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Set Real
open scoped ContDiff ENNReal Gradient InnerProductSpace

noncomputable section

variable {k ν n N : ℕ}

/-- the inner product of two gradients -/
theorem inner_grad {f g : Eu k → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Eu k) :
    ⟪∇ f z, ∇ g z⟫_ℝ = ∑ s, pdv s f z * pdv s g z := by
  have h1 : ∀ {f : Eu k → ℝ}, Differentiable ℝ f → ∀ s, (∇ f z) s = pdv s f z := fun {f} hf s => by
    have h2 : ⟪∇ f z, eb s⟫_ℝ = fderiv ℝ f z (eb s) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [pdv, ← h2, eb, EuclideanSpace.inner_single_right]
    simp
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h1 hf, h1 hg]
  simp [mul_comm]

/-- `∫⟨S f, S g⟩ = ∫⟨f, S² g⟩` -/
theorem PP_sq {S : Eu k → Mt ν} (hS : ∀ a b, TF fun z => S z a b) (hs : ∀ z, (S z).IsHermitian)
    {φ : Fin n → Fin ν → Eu k → ℝ} (hφ : ∀ i a, TF (φ i a)) (i j : Fin n) :
    PP S φ i j = ∑ a, ∑ b, ∫ z, φ i a z * (S z * S z) a b * φ j b z := by
  have hsy : ∀ z a b, S z a b = S z b a := fun z a b => by
    have := (hs z).apply a b; rwa [star_trivial, eq_comm] at this
  have hU : ∀ a b, TF fun z => (S z * S z) a b := fun a b => by
    simp only [Matrix.mul_apply]
    exact TF.sum Finset.univ fun c _ => (hS a c).mul (hS c b)
  have h1 : ∀ a b, Integrable (fun z => φ i a z * (S z * S z) a b * φ j b z) volume := fun a b =>
    (((hφ i a).mul (hU a b)).mul (hφ j b)).int
  have h2 : ∀ a, Integrable (fun z => ap S (φ i) a z * ap S (φ j) a z) volume := fun a =>
    ((TF.ap hS (hφ i) a).mul (TF.ap hS (hφ j) a)).int
  rw [PP, ← integral_finsetSum _ fun a _ => h2 a]
  rw [Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => h1 a b).symm,
    ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h1 a b]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  calc ∑ c, ap S (φ i) c z * ap S (φ j) c z
      = ∑ c, ∑ a, ∑ b, S z c a * φ i a z * (S z c b * φ j b z) := by
        simp only [ap, Finset.sum_mul_sum]
    _ = ∑ a, ∑ c, ∑ b, S z c a * φ i a z * (S z c b * φ j b z) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, S z c a * φ i a z * (S z c b * φ j b z) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, φ i a z * (S z * S z) a b * φ j b z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by rw [hsy z a c]; ring

/-- bilinearity of the two forms in the family -/
theorem DD_combo {φ : Fin N → Fin ν → Eu k → ℝ} (hφ : ∀ l a, TF (φ l a)) (v : Fin n → Fin N → ℝ)
    (i j : Fin n) : DD (fun i a z => ∑ l, v i l * φ l a z) i j
      = ∑ l, ∑ l', v i l * v j l' * DD φ l l' := by
  have h1 : ∀ i a s z, pdv s (fun z => ∑ l, v i l * φ l a z) z = ∑ l, v i l * pdv s (φ l a) z :=
    fun i a s z => by
      rw [pdv_sum _ fun l _ => (hφ l a).const_mul (v i l)]
      exact Finset.sum_congr rfl fun l _ => pdv_const_mul (hφ l a) _ _ _
  have h2 : ∀ a s, ∫ z, (∑ l, v i l * pdv s (φ l a) z) * (∑ l, v j l * pdv s (φ l a) z)
      = ∑ l, ∑ l', v i l * v j l' * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z := fun a s =>
    int_bil (fun l => ((hφ l a).pdv s).memLp 2) (fun l => ((hφ l a).pdv s).memLp 2) _ _
  simp only [DD, h1, h2]
  simp only [Finset.mul_sum]
  calc _ = ∑ a, ∑ l, ∑ s, ∑ l', v i l * v j l' * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ l, ∑ a, ∑ s, ∑ l', v i l * v j l' * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z :=
        Finset.sum_comm
    _ = ∑ l, ∑ a, ∑ l', ∑ s, v i l * v j l' * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm

theorem PP_combo {S : Eu k → Mt ν} (hS : ∀ a b, TF fun z => S z a b)
    {φ : Fin N → Fin ν → Eu k → ℝ} (hφ : ∀ l a, TF (φ l a)) (v : Fin n → Fin N → ℝ) (i j : Fin n) :
    PP S (fun i a z => ∑ l, v i l * φ l a z) i j = ∑ l, ∑ l', v i l * v j l' * PP S φ l l' := by
  have h1 : ∀ i a z, ap S (fun a z => ∑ l, v i l * φ l a z) a z = ∑ l, v i l * ap S (φ l) a z :=
    fun i a z => by
      simp only [ap, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ a, ∫ z, (∑ l, v i l * ap S (φ l) a z) * (∑ l, v j l * ap S (φ l) a z)
      = ∑ l, ∑ l', v i l * v j l' * ∫ z, ap S (φ l) a z * ap S (φ l') a z := fun a =>
    int_bil (fun l => (TF.ap hS (hφ l) a).memLp 2) (fun l => (TF.ap hS (hφ l) a).memLp 2) _ _
  simp only [PP, h1, h2]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

theorem PosSemidef_sq {M : Mt ν} (hM : M.IsHermitian) : (M * M).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self M
  rwa [hM.eq] at h

/-- **The inequality of Laptev and Weidl in the form used in `Lift.lean`.** -/
theorem lwi (h : LaptevWeidl k) : LWi k (Lcl (3 / 2) k) := by
  intro ν N S hS hs φ hφ ho
  -- the eigenvectors with positive eigenvalues
  set A := AA S φ with hA
  have hAh : A.IsHermitian := AA_herm S φ
  let s : Finset (Fin N) := Finset.univ.filter fun c => 0 < ev A c
  let σ : Fin s.card ≃ s := s.equivFin.symm
  let v : Fin s.card → Fin N → ℝ := fun i => vc A (σ i)
  let f : Fin s.card → Fin ν → Eu k → ℝ := fun i a z => ∑ l, v i l * φ l a z
  let e : Fin s.card → ℝ := fun i => ev A (σ i)
  have hf : ∀ i a, TF (f i a) := fun i a => TF.sum Finset.univ fun l _ => (hφ l a).const_mul _
  have hσ : ∀ i j, ((σ i : Fin N) = σ j) = (i = j) := fun i j => by
    rw [Subtype.coe_inj, σ.apply_eq_iff_eq]
  have he : ∀ i, 0 ≤ e i := fun i => (Finset.mem_filter.mp (σ i).2).2.le
  have hU : ∀ z, (S z * S z).PosSemidef := fun z => PosSemidef_sq (hs z)
  have hUT : ∀ a b, TF fun z => (S z * S z) a b := fun a b => by
    simp only [Matrix.mul_apply]
    exact TF.sum Finset.univ fun c _ => (hS a c).mul (hS c b)
  have h1 := h ν s.card (fun z => S z * S z) f e hU (fun a b => ⟨(hUT a b).sm, (hUT a b).cs⟩)
    (fun i a => ⟨(hf i a).sm, (hf i a).cs⟩) (fun i j => ?_) (fun i j => ?_) he
  · -- the conclusion
    have h2 : trF (fun t => max t 0 ^ (3 / 2 : ℝ)) A = ∑ i, e i ^ (3 / 2 : ℝ) := by
      have h3 : ∑ i, e i ^ (3 / 2 : ℝ) = ∑ c ∈ s, ev A c ^ (3 / 2 : ℝ) := by
        rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp σ]
      rw [h3, trF, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun c => 0 < ev A c]
      have h4 : ∑ c ∈ Finset.univ.filter (fun c => ¬ 0 < ev A c), max (ev A c) 0 ^ (3 / 2 : ℝ)
          = 0 := Finset.sum_eq_zero fun c hc => by
        rw [max_eq_right (not_lt.mp (Finset.mem_filter.mp hc).2), zero_rpow (by norm_num)]
      rw [h4, add_zero]
      exact Finset.sum_congr rfl fun c hc => by rw [max_eq_left (Finset.mem_filter.mp hc).2.le]
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h3 : S z * S z = fc (fun t => t * t) (S z) := by rw [← fc_mul, fc_id (hs z)]
    have h4 : ∑ c, (hU z).isHermitian.eigenvalues c ^ ((3 + k) / 2 : ℝ)
        = trF (fun t => t ^ ((3 + k) / 2 : ℝ)) (S z * S z) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      beta_reduce
      rw [ev, dite_eq_left (hU z).isHermitian]
    beta_reduce
    rw [h4, h3, trF_fc]
    refine Finset.sum_congr rfl fun c _ => ?_
    beta_reduce
    rw [← abs_mul_abs_self, ← sq, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]
    congr 1
    push_cast; ring
  · -- orthonormality
    have h2 : ∀ a, ∫ z, f i a z * f j a z = ∑ l, ∑ l', v i l * v j l' * ∫ z, φ l a z * φ l' a z :=
      fun a => int_bil (fun l => (hφ l a).memLp 2) (fun l => (hφ l a).memLp 2) _ _
    calc _ = ∑ l, ∑ a, ∑ l', v i l * v j l' * ∫ z, φ l a z * φ l' a z := by
          simp only [h2]; exact Finset.sum_comm
      _ = ∑ l, ∑ l', v i l * v j l' * ∑ a, ∫ z, φ l a z * φ l' a z := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l' _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ l, v i l * v j l := by
          simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = _ := by
          rw [(on_vc A).row]
          simp only [hσ]
  · -- the form is diagonal
    have h2 : ∑ a, ∫ z, ⟪∇ (f i a) z, ∇ (f j a) z⟫_ℝ = DD f i j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [inner_grad (hf i a).diff (hf j a).diff]
      exact integral_finsetSum _ fun s _ => (((hf i a).pdv s).mul ((hf j a).pdv s)).int
    rw [h2, ← PP_sq hS hs hf, DD_combo hφ, PP_combo hS hφ]
    have h3 : ∑ l, ∑ l', v i l * v j l' * DD φ l l' - ∑ l, ∑ l', v i l * v j l' * PP S φ l l'
        = - qf A (v i) (v j) := by
      simp only [qf, hA, AA, Matrix.of_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
    rw [h3, qf_ev hAh]
    simp only [hσ]
    split_ifs with h4
    · rfl
    · exact neg_zero

end

end BeatLieb.V2.Nd
