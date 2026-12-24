module

public import BeatLieb.Nd.BdAll

/-!
# From matrix-valued to scalar potentials with `V₊ ∈ L^(d/2)`, `V₋ ∈ L¹_loc`
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Real Filter Topology
open scoped ContDiff Gradient ENNReal InnerProductSpace

noncomputable section

/-- a bound for all linearly independent families is a bound for the dimension -/
theorem rank_bound {X : Type*} [AddCommGroup X] [Module ℝ X] (M : Submodule ℝ X) {c : ℝ}
    (h : ∀ (n : ℕ) (u : Fin n → X), (∀ i, u i ∈ M) → LinearIndependent ℝ u →
      (n : ℝ) ≤ c) : Cardinal.toENat (Module.rank ℝ M) ≤ ((⌊c⌋₊ : ℕ) : ℕ∞) := by
  have h1 : Module.rank ℝ M ≤ (⌊c⌋₊ : ℕ) := rank_le fun s hs => by
    let e := s.equivFin.symm
    have h2 : LinearIndependent ℝ fun i => ((e i : M) : X) :=
      (hs.comp e e.injective).map' M.subtype (Submodule.ker_subtype M)
    exact Nat.le_floor (h s.card _ (fun i => (e i : M).2) h2)
  have h2 : FiniteDimensional ℝ M :=
    Module.rank_lt_aleph0_iff.mp (h1.trans_lt Cardinal.natCast_lt_aleph0)
  have h3 := Module.finrank_le_of_rank_le h1
  rw [← Module.finrank_eq_rank ℝ M, Cardinal.toENat_nat]
  exact_mod_cast h3

theorem cast_floor {c : ℝ} (hc : 0 ≤ c) {a : ℕ∞} (h : a ≤ ((⌊c⌋₊ : ℕ) : ℕ∞)) :
    (a : ℝ≥0∞) ≤ ENNReal.ofReal c := by
  calc (a : ℝ≥0∞) ≤ (((⌊c⌋₊ : ℕ) : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h
    _ = ENNReal.ofReal (⌊c⌋₊ : ℝ) := by rw [ENNReal.ofReal_natCast]; rfl
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (Nat.floor_le hc)

/-- a `1 × 1` matrix -/
theorem tp_one (p r : ℝ) : tp p (Matrix.of fun _ _ : Fin 1 => r) = |r| ^ p := by
  have h1 : ON fun _ _ : Fin 1 => (1 : ℝ) := ⟨fun a b => by simp [Subsingleton.elim a b],
    fun a b => by simp [Subsingleton.elim a b]⟩
  have h2 : (Matrix.of fun _ _ : Fin 1 => r) = dgm (fun _ => r) fun _ _ => 1 := by
    ext a b; simp [dgm_apply]
  rw [tp, h2, trF_dgm h1]
  simp

theorem sum_quad_comm {ι : Type*} [Fintype ι] {n : ℕ} (c : Fin n → ℝ) (X : ι → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * ∑ s, X s i j = ∑ s, ∑ i, ∑ j, c i * c j * X s i j := by
  simp only [Finset.mul_sum]
  calc _ = ∑ i, ∑ s, ∑ j, c i * c j * X s i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

variable {d : ℕ}

/-- **Part (a).** -/
theorem scalar_of_bdG (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (hB : BdG d κ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hplus : MemLp (fun x => max (V x) 0) (d / 2) volume)
    (hminus : LocallyIntegrable (fun x => max (-V x) 0) volume) :
    (N V : ℝ≥0∞) ≤ ENNReal.ofReal (κ * ∫ x, max (V x) 0 ^ (d / 2 : ℝ)) := by
  have hint : 0 ≤ ∫ x, max (V x) 0 ^ (d / 2 : ℝ) :=
    integral_nonneg fun _ => rpow_nonneg (le_max_right _ _) _
  refine cast_floor (mul_nonneg hκ hint) (iSup₂_le fun M hM => rank_bound M fun n u hu hli => ?_)
  -- `S = √V₊`
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let S : Eu d → Mt 1 := fun x => Matrix.of fun _ _ => √(max (V x) 0)
  have hS0 : ∀ x, 0 ≤ √(max (V x) 0) := fun x => sqrt_nonneg _
  have hS2 : ∀ x, √(max (V x) 0) ^ 2 = max (V x) 0 := fun x => sq_sqrt (le_max_right _ _)
  have hSm : MemLp (fun x => √(max (V x) 0)) d (volume : Measure (Eu d)) := by
    have h1 : AEStronglyMeasurable (fun x => √(max (V x) 0)) (volume : Measure (Eu d)) :=
      continuous_sqrt.comp_aestronglyMeasurable hplus.aestronglyMeasurable
    rw [← memLp_norm_rpow_iff h1 (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    refine hplus.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hS0 x)]
    rw [rpow_ofNat, hS2]
  have hSh : ∀ x, (S x).IsHermitian := fun x => by ext a b; simp [S]
  let U : Fin n → Fin 1 → Eu d → ℝ := fun i _ => u i
  have hU : ∀ i a, TF (U i a) := fun i _ => ⟨(hM.1 _ (hu i)).1, (hM.1 _ (hu i)).2⟩
  refine (hB 1 n S (fun _ _ => hSm) hSh U hU fun c hc => ?_).trans (le_of_eq ?_)
  · -- a combination of the functions
    let w : Eu d → ℝ := ∑ i, c i • u i
    have hwM : w ∈ M := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
    have hw0 : w ≠ 0 := fun h0 => hc (funext fun i => Fintype.linearIndependent_iff.mp hli c h0 i)
    have hwT : TF w := ⟨(hM.1 w hwM).1, (hM.1 w hwM).2⟩
    have hwx : ∀ x, w x = ∑ i, c i * u i x := fun x => by simp [w, Finset.sum_apply]
    have hwf : w = fun x => ∑ i, c i * u i x := funext hwx
    have hwp : ∀ s x, pdv s w x = ∑ i, c i * pdv s (u i) x := fun s x => by
      rw [hwf, pdv_sum _ fun i _ => (hU i 0).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ => pdv_const_mul (hU i 0) _ _ _
    have h1 : ∑ i, ∑ j, c i * c j * DD U i j = ∫ x, ‖∇ w x‖ ^ 2 := by
      have e1 : ∀ x, ‖∇ w x‖ ^ 2 = ∑ s, pdv s w x ^ 2 := fun x => by
        rw [← real_inner_self_eq_norm_sq, inner_grad hwT.diff hwT.diff]
        exact Finset.sum_congr rfl fun s _ => (sq _).symm
      simp only [e1]
      rw [integral_finsetSum _ fun s _ => ((hwT.pdv s).memLp 2).integrable_sq]
      have e2 : ∀ i j, DD U i j = ∑ s, ∫ x, pdv s (u i) x * pdv s (u j) x := fun i j => by
        rw [DD, Fin.sum_univ_one]
      simp only [e2, sum_quad_comm, hwp]
      exact Finset.sum_congr rfl fun s _ => sum_sq_co (fun i => ((hU i 0).pdv s).memLp 2) c
    -- the potential
    let q : ℝ≥0∞ := (2⁻¹ - (d : ℝ≥0∞)⁻¹)⁻¹
    have hd2 : (2 : ℝ≥0∞) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hq : ENNReal.HolderTriple d q 2 :=
      ⟨by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_inv.mpr hd2)]⟩
    have hap : ∀ i, MemLp (ap S (U i) 0) 2 volume := fun i =>
      memLp_ap (q := q) (fun _ _ => hSm) (hU i) 0
    have hsx : ∀ x, (∑ i, c i * ap S (U i) 0 x) ^ 2 = max (V x) 0 * w x ^ 2 := fun x => by
      have e1 : ∑ i, c i * ap S (U i) 0 x = √(max (V x) 0) * w x := by
        simp only [ap, Fin.sum_univ_one, hwx, Finset.mul_sum, S, U, Matrix.of_apply]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, mul_pow, hS2]
    have h2 : ∑ i, ∑ j, c i * c j * PP S U i j = ∫ x, max (V x) 0 * w x ^ 2 := by
      have e2 : ∀ i j, PP S U i j = ∫ x, ap S (U i) 0 x * ap S (U j) 0 x := fun i j => by
        rw [PP, Fin.sum_univ_one]
      simp only [e2, sum_sq_co hap, hsx]
    have hI : Integrable (fun x => max (V x) 0 * w x ^ 2) (volume : Measure (Eu d)) := by
      have e1 : MemLp (fun x => ∑ i, c i * ap S (U i) 0 x) 2 volume :=
        memLp_finsetSum _ fun i _ => (hap i).const_mul (c i)
      exact e1.integrable_sq.congr (Eventually.of_forall hsx)
    have hI' : Integrable (fun x => max (-V x) 0 * w x ^ 2) (volume : Measure (Eu d)) := by
      refine hminus.integrable_smul_right_of_hasCompactSupport (hwT.cont.pow 2) ?_
      exact hwT.cs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    have h3 : ∫ x, V x * w x ^ 2 ≤ ∫ x, max (V x) 0 * w x ^ 2 := by
      have e1 : ∀ x, V x * w x ^ 2 = max (V x) 0 * w x ^ 2 - max (-V x) 0 * w x ^ 2 := fun x => by
        rcases le_total (V x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      simp only [e1]
      refine integral_mono (hI.sub hI') hI fun x => ?_
      exact sub_le_self _ (mul_nonneg (le_max_right _ _) (sq_nonneg _))
    have h4 := hM.2 w hwM hw0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2]
    linarith
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change tp d (Matrix.of fun _ _ : Fin 1 => √(max (V x) 0)) = _
    rw [tp_one, abs_of_nonneg (hS0 x), sqrt_eq_rpow, ← rpow_mul (le_max_right _ _)]
    beta_reduce
    congr 1; ring

end

end BeatLieb.V2.Nd
