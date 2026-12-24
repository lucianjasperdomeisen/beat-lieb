module

public import BeatLieb.Nd.LW
public import BeatLieb.D4.Nd.LiftG
public import BeatLieb.D4.Nd.StatG

/-!
# The inequality of Laptev and Weidl with exponent `m/2` in the form used for the lifting

(Made from `Nd/LW.lean` by `tools/d4/lwg.py`.)
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Set Real
open scoped ContDiff ENNReal Gradient InnerProductSpace

noncomputable section

variable {k : ℕ}

/-- **The inequality of Laptev and Weidl in the form used in `LiftG.lean`.** -/
theorem lwg {m : ℕ} (hm : 0 < m) (h : LaptevWeidlAt (m / 2) k) : LWg m k (Lcl (m / 2) k) := by
  intro ν N S hS hs φ hφ ho
  have hm2 : (0 : ℝ) < m / 2 := by positivity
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
    have h2 : trF (fun t => max t 0 ^ (m / 2 : ℝ)) A = ∑ i, e i ^ (m / 2 : ℝ) := by
      have h3 : ∑ i, e i ^ (m / 2 : ℝ) = ∑ c ∈ s, ev A c ^ (m / 2 : ℝ) := by
        rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp σ]
      rw [h3, trF, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun c => 0 < ev A c]
      have h4 : ∑ c ∈ Finset.univ.filter (fun c => ¬ 0 < ev A c), max (ev A c) 0 ^ (m / 2 : ℝ)
          = 0 := Finset.sum_eq_zero fun c hc => by
        rw [max_eq_right (not_lt.mp (Finset.mem_filter.mp hc).2), zero_rpow hm2.ne']
      rw [h4, add_zero]
      exact Finset.sum_congr rfl fun c hc => by rw [max_eq_left (Finset.mem_filter.mp hc).2.le]
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h3 : S z * S z = fc (fun t => t * t) (S z) := by rw [← fc_mul, fc_id (hs z)]
    have h4 : ∑ c, (hU z).isHermitian.eigenvalues c ^ (m / 2 + k / 2 : ℝ)
        = trF (fun t => t ^ (m / 2 + k / 2 : ℝ)) (S z * S z) := by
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
