module

public import BeatLieb.Nd.Lift

/-!
# Lifting from `ℝ^m` to `ℝ^(m+k)`

The argument of `Nd/Lift.lean` for every base dimension `m ≥ 1` instead of `3`. The Lieb–Thirring inequality in
the variable `z ∈ ℝ^k` is needed for the exponent `m/2`. (Made from `Nd/Lift.lean` by `tools/d4/liftg.py`.)
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

noncomputable section

variable {m k ν n N : ℕ}

/-- the Lieb–Thirring inequality with exponent `m/2` for finite families, `L` is the constant -/
def LWg (m k : ℕ) (L : ℝ) : Prop :=
  ∀ (ν N : ℕ) (S : Eu k → Mt ν), (∀ a b, TF fun z => S z a b) → (∀ z, (S z).IsHermitian) →
    ∀ φ : Fin N → Fin ν → Eu k → ℝ, (∀ l a, TF (φ l a)) →
    (∀ l l', ∑ a, ∫ z, φ l a z * φ l' a z = if l = l' then 1 else 0) →
    trF (fun t => max t 0 ^ (m / 2 : ℝ)) (AA S φ) ≤ L * ∫ z, tp ((m + k : ℕ) : ℝ) (S z)

/-- **The lifting for a family of sums of products.** -/
theorem lift_famg {κ L : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) (h3 : BdG m κ) (hL : LWg m k L)
    {S : Eu (m + k) → Mt ν} (hS : ∀ a b, TF fun x => S x a b) (hs : ∀ x, (S x).IsHermitian)
    {C : Fin n → Fin N → Eu m → ℝ} {φ : Fin N → Fin ν → Eu k → ℝ}
    {v : Fin n → Fin ν → Eu (m + k) → ℝ}
    (hC : ∀ i l, TF (C i l)) (hφ : ∀ l a, TF (φ l a))
    (ho : ∀ l l', ∑ a, ∫ z, φ l a z * φ l' a z = if l = l' then 1 else 0)
    (hv : ∀ i a, v i a = fun x => ∑ l, tn (C i l) (φ l a) x)
    (hneg : NegD fun i j => DD v i j - PP S v i j) :
    (n : ℝ) ≤ κ * L * ∫ x, tp ((m + k : ℕ) : ℝ) (S x) := by
  let A : Eu m → Mt N := fun y => AA (fun z => S (jn y z)) φ
  have hA : ∀ y, (A y).IsHermitian := fun y => AA_herm _ _
  have hAc : ∀ l l', Continuous fun y => A y l l' := fun l l' =>
    (PP_cont hS hφ l l').1.sub continuous_const
  let R : Eu m → Mt N := fun y => rt (A y)
  have hRc : ∀ a b, Continuous fun y => R y a b := fun a b =>
    continuous_fc hA Real.continuous_sqrt hAc a b
  -- `A(y) ≤ 0` outside a compact set
  have hRs : ∀ a b, HasCompactSupport fun y => R y a b := fun a b => by
    let K : Set (Eu m) := ⋃ a : Fin ν, ⋃ b : Fin ν, p1 '' tsupport fun x => S x a b
    have hK : IsCompact K := isCompact_iUnion fun a => isCompact_iUnion fun b =>
      (hS a b).cs.isCompact.image cont_p1
    refine HasCompactSupport.intro hK fun y hy => ?_
    have h1 : ∀ z a b, S (jn y z) a b = 0 := fun z a b => by
      by_contra h
      exact hy (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, jn y z, subset_tsupport _ h, p1_jn y z⟩⟩)
    have h2 : R y = 0 := by
      refine rt_eq_zero (hA y) fun t => ?_
      have h3 : ∀ l l', A y l l' = - DD φ l l' := fun l l' => by
        simp only [A, AA, Matrix.of_apply, PP, ap, h1, zero_mul, Finset.sum_const_zero,
          integral_zero, zero_sub]
      have h4 : qf (A y) t t = - ∑ a, ∑ s, ∫ z, (∑ l, t l * pdv s (φ l a) z) ^ 2 := by
        simp only [qf, h3, ← sum_sq_co (fun l => ((hφ l _).pdv _).memLp 2), DD]
        simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum, Finset.sum_mul]
        calc _ = ∑ l, ∑ a, ∑ l', ∑ s, t l * (∫ z, pdv s (φ l a) z * pdv s (φ l' a) z) * t l' :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = ∑ a, ∑ l, ∑ l', ∑ s, t l * (∫ z, pdv s (φ l a) z * pdv s (φ l' a) z) * t l' :=
              Finset.sum_comm
          _ = ∑ a, ∑ l, ∑ s, ∑ l', t l * (∫ z, pdv s (φ l a) z * pdv s (φ l' a) z) * t l' :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = ∑ a, ∑ s, ∑ l, ∑ l', t l * (∫ z, pdv s (φ l a) z * pdv s (φ l' a) z) * t l' :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
      rw [h4, neg_nonpos]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun s _ =>
        integral_nonneg fun z => sq_nonneg _
    rw [h2]; rfl
  have hRm : ∀ p a b, MemLp (fun y => R y a b) p volume := fun p a b =>
    (hRc a b).memLp_of_hasCompactSupport (hRs a b)
  have hRh : ∀ y, (R y).IsHermitian := fun y => rt_herm _
  -- the coefficients have a negative form
  have hneg' : NegD fun i j => DD C i j - PP R C i j := by
    refine hneg.mono fun c => ?_
    have h1 : ∀ i a, Continuous (ap R (C i) a) ∧ HasCompactSupport (ap R (C i) a) := fun i a =>
      ⟨continuous_finsetSum _ fun b _ => (hRc a b).mul (hC i b).cont,
        hcs_sum _ fun b => (hRs a b).mul_right⟩
    have h2 : ∑ i, ∑ j, c i * c j * PP R C i j
        = ∫ y, ∑ a, (∑ b, R y a b * ∑ i, c i * C i b y) ^ 2 := by
      have e1 : ∀ a, MemLp (fun y => ∑ i, c i * ap R (C i) a y) 2 volume := fun a =>
        memLp_finsetSum _ fun i _ =>
          ((h1 i a).1.memLp_of_hasCompactSupport (h1 i a).2).const_mul (c i)
      have e2 : ∀ a y, ∑ b, R y a b * ∑ i, c i * C i b y = ∑ i, c i * ap R (C i) a y :=
        fun a y => by
          simp only [ap, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
      simp only [e2]
      rw [integral_finsetSum _ fun a _ => (e1 a).integrable_sq]
      simp only [← sum_sq_co (fun i => (h1 i _).1.memLp_of_hasCompactSupport (h1 i _).2), PP,
        Finset.mul_sum]
      calc _ = ∑ i, ∑ a, ∑ j, c i * c j * ∫ y, ap R (C i) a y * ap R (C j) a y :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have h4 : ∀ i j, Integrable (fun y => qf (A y) (fun l => C i l y) fun l => C j l y) volume :=
      fun i j => integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
        (((hC i l).cont.mul (hAc l l')).mul (hC j l').cont).integrable_of_hasCompactSupport
          (hC i l).cs.mul_right.mul_right
    have h5 : ∑ i, ∑ j, c i * c j * ∫ y, qf (A y) (fun l => C i l y) (fun l => C j l y)
        = ∫ y, qf (A y) (fun l => ∑ i, c i * C i l y) fun l => ∑ i, c i * C i l y := by
      simp only [← qf_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h4 i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (h4 i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    have h6 : ∫ y, qf (A y) (fun l => ∑ i, c i * C i l y) (fun l => ∑ i, c i * C i l y)
        ≤ ∫ y, ∑ a, (∑ b, R y a b * ∑ i, c i * C i b y) ^ 2 := by
      have hCc : ∀ l, Continuous fun y => ∑ i, c i * C i l y := fun l =>
        continuous_finsetSum _ fun i _ => continuous_const.mul (hC i l).cont
      have hCs : ∀ l, HasCompactSupport fun y => ∑ i, c i * C i l y := fun l =>
        (TF.sum Finset.univ fun i _ => (hC i l).const_mul (c i)).cs
      refine integral_mono (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
        (((hCc l).mul (hAc l l')).mul (hCc l')).integrable_of_hasCompactSupport
          (hCs l).mul_right.mul_right)
        (integrable_finsetSum _ fun a _ => MemLp.integrable_sq
          (memLp_finsetSum _ fun b _ => ?_)) fun y => qf_le_rt (hA y) _
      exact ((hRc a b).mul (hCc b)).memLp_of_hasCompactSupport (hRs a b).mul_right
    simp only [QQ_lift hS hC hφ ho hv, mul_sub, Finset.sum_sub_distrib]
    rw [h2, h5]
    exact sub_le_sub_left h6 _
  -- the bound in `m` dimensions and the Lieb–Thirring inequality for each `y`
  refine (h3 _ _ _ (hRm _) hRh _ hC hneg').trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have hSi : Integrable (fun x => tp ((m + k : ℕ) : ℝ) (S x)) volume :=
    integrable_tp (by positivity) (fun a b => (hS a b).memLp _) hs
  rw [int_jn hSi, ← integral_const_mul]
  refine integral_mono (integrable_tp (by positivity) (fun a b => hRm _ a b) hRh)
    ((integrable_jn hSi).const_mul L) fun y => ?_
  have h1 : tp (m : ℝ) (R y) = trF (fun t => max t 0 ^ (m / 2 : ℝ)) (A y) := by
    rw [tp_rt]
  beta_reduce
  rw [h1]
  exact hL _ _ _ (fun a b => (hS a b).sl_r y) (fun z => hs _) _ hφ ho

/-- **The lifting.** The bound with constant `κ` in `m` dimensions and the Lieb–Thirring inequality
with constant `L` in `k` dimensions give the bound with constant `κ L` in `m + k` dimensions. -/
theorem liftg {κ L : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) (h3 : BdG m κ) (hL : LWg m k L) : BdS (m + k) (κ * L) := by
  classical
  intro ν n S hS hs u hu hneg
  choose f hf1 hf2 using fun i a => dense_tn (hu i a)
  -- sums of products that are close to `u`
  have hfT : ∀ i a j, TF (f i a j : Eu (m + k) → ℝ) := fun i a j => (f i a j).2
  have h1 : ∀ i a, Tendsto (fun j => eLpNorm (ap S (fun b => (f i b j : Eu (m + k) → ℝ)) a
      - ap S (u i) a) 2 volume) atTop (𝓝 0) := fun i a => by
    have h2 : Tendsto (fun j => ∑ b, eLpNorm (fun x => S x a b) ⊤ volume
        * eLpNorm ((f i b j : Eu (m + k) → ℝ) - u i b) 2 volume) atTop (𝓝 0) := by
      have h3 : Tendsto (fun j => ∑ b, eLpNorm (fun x => S x a b) ⊤ volume
          * eLpNorm ((f i b j : Eu (m + k) → ℝ) - u i b) 2 volume) atTop
          (𝓝 (∑ b, eLpNorm (fun x => S x a b) ⊤ volume * 0)) :=
        tendsto_finsetSum _ fun b _ => ENNReal.Tendsto.const_mul (hf2 i b none)
          (Or.inr ((hS a b).memLp ⊤).eLpNorm_ne_top)
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun j => ?_
    have h3 : ap S (fun b => (f i b j : Eu (m + k) → ℝ)) a - ap S (u i) a
        = ∑ b, (fun x => S x a b) • ((f i b j : Eu (m + k) → ℝ) - u i b) := by
      funext x
      simp only [ap, Pi.sub_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => (mul_sub _ _ _).symm
    beta_reduce
    rw [h3]
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun b _ => ?_)
    exact eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (hS a b).cont.aestronglyMeasurable
      ((hfT i b j).cont.sub (hu i b).cont).aestronglyMeasurable
  have h2 : ∀ᶠ j in atTop, NegD fun i i' => DD (fun i a => (f i a j : Eu (m + k) → ℝ)) i i'
      - PP S (fun i a => (f i a j : Eu (m + k) → ℝ)) i i' := by
    refine hneg.ev fun i i' => Tendsto.sub ?_ ?_
    · exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun s _ =>
        tendsto_int_mul (fun j => ((hfT i a j).pdv s).memLp 2) (((hu i a).pdv s).memLp 2)
          (fun j => ((hfT i' a j).pdv s).memLp 2) (((hu i' a).pdv s).memLp 2)
          (hf2 i a (some s)) (hf2 i' a (some s))
    · exact tendsto_finsetSum _ fun a _ =>
        tendsto_int_mul (fun j => (TF.ap hS (fun b => hfT i b j) a).memLp 2)
          ((TF.ap hS (hu i) a).memLp 2) (fun j => (TF.ap hS (fun b => hfT i' b j) a).memLp 2)
          ((TF.ap hS (hu i') a).memLp 2) (h1 i a) (h1 i' a)
  obtain ⟨j, hj⟩ := h2.exists
  -- all functions are combinations of the same products
  choose c hc using fun i a => Finsupp.mem_span_range_iff_exists_finsupp.mp (hf1 i a j)
  let P : Finset (TS m × TS k) :=
    Finset.univ.biUnion fun i => Finset.univ.biUnion fun a => (c i a).support
  have hP : ∀ i a, (c i a).support ⊆ P := fun i a p hp =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hp⟩⟩
  have h3' : ∀ i a x, (f i a j : Eu (m + k) → ℝ) x
      = ∑ p : P, c i a p * tn (p.1.1 : Eu m → ℝ) (p.1.2 : Eu k → ℝ) x := fun i a x => by
    let T : TS m × TS k → TS (m + k) := fun p =>
      ⟨tn (p.1 : Eu m → ℝ) (p.2 : Eu k → ℝ), TF.tn p.1.2 p.2.2⟩
    have e1 : (c i a).sum (fun p r => r • T p) = ∑ p ∈ P, c i a p • T p :=
      Finsupp.sum_of_support_subset _ (hP i a) _ fun p _ => zero_smul _ _
    have e2 : f i a j = ∑ p : P, c i a p • T p :=
      (hc i a).symm.trans (e1.trans (Finset.sum_coe_sort P fun p => c i a p • T p).symm)
    rw [e2, Submodule.coe_sum, Finset.sum_apply]
    rfl
  let g : P × Fin ν → Fin ν → Eu k → ℝ := fun q a z => if a = q.2 then (q.1.1.2 : Eu k → ℝ) z else 0
  have hg : ∀ q a, TF (g q a) := fun q a => by
    by_cases h : a = q.2
    · simp only [g, h, ite_true]; exact q.1.1.2.2
    · simp only [g, h, ite_false]; exact TF.zero
  obtain ⟨N, φ, α, hφ, ho, hα⟩ := exists_onb hg
  let C : Fin n → Fin N → Eu m → ℝ := fun i l y =>
    ∑ q : P × Fin ν, c i q.2 q.1 * α q l * (q.1.1.1 : Eu m → ℝ) y
  have hC : ∀ i l, TF (C i l) := fun i l =>
    TF.sum Finset.univ fun q _ => TF.const_mul q.1.1.1.2 _
  refine lift_famg hm hκ h3 hL hS hs hC hφ ho (v := fun i a => (f i a j : Eu (m + k) → ℝ))
    (fun i a => funext fun x => ?_) hj
  have h4 : ∀ q : P × Fin ν, (if a = q.2 then (q.1.1.2 : Eu k → ℝ) (p2 x) else 0)
      = ∑ l, α q l * φ l a (p2 x) := fun q => hα q a (p2 x)
  calc (f i a j : Eu (m + k) → ℝ) x
      = ∑ q : P × Fin ν, c i q.2 q.1 * (q.1.1.1 : Eu m → ℝ) (p1 x)
          * (if a = q.2 then (q.1.1.2 : Eu k → ℝ) (p2 x) else 0) := by
        rw [h3', Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tn, mul_assoc]
    _ = ∑ q : P × Fin ν, ∑ l, c i q.2 q.1 * α q l * (q.1.1.1 : Eu m → ℝ) (p1 x) * φ l a (p2 x) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [h4, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l, tn (C i l) (φ l a) x := by
        rw [Finset.sum_comm]
        simp only [tn, C, Finset.sum_mul]

end

end BeatLieb.V2.Nd
