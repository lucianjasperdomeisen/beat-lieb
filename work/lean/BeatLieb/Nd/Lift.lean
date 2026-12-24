module

public import BeatLieb.Nd.GenV
public import BeatLieb.Nd.Tens
public import BeatLieb.Nd.Onb

/-!
# Lifting from `ℝ³` to `ℝ^(3+k)`

Laptev and Weidl's argument for finite families of test functions. A family `uᵢ` on `ℝ^(3+k)` with
negative form is approximated by `∑ₗ Cᵢₗ(y) φₗ(z)` with orthonormal `φₗ`. Then `C` is a family on `ℝ³`
with values in `ℝ^N`, and the matrix potential is the positive part of
`A(y) = (∫⟨φₗ, V(y,·) φₗ'⟩ - ∫⟨∇φₗ, ∇φₗ'⟩)`. The bound in three dimensions and the Lieb–Thirring
inequality in the variable `z` give the bound in `3+k` dimensions.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

noncomputable section

/-! ### Integrals of products of sums -/

theorem int_bil {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ} {g h : Fin N → X → ℝ}
    (hg : ∀ l, MemLp (g l) 2 μ) (hh : ∀ l, MemLp (h l) 2 μ) (p q : Fin N → ℝ) :
    ∫ x, (∑ l, p l * g l x) * (∑ l, q l * h l x) ∂μ
      = ∑ l, ∑ l', p l * q l' * ∫ x, g l x * h l' x ∂μ := by
  have h1 : ∀ l l', Integrable (fun x => p l * q l' * (g l x * h l' x)) μ := fun l l' =>
    ((hg l).integrable_mul (hh l')).const_mul _
  have h2 : ∀ x, (∑ l, p l * g l x) * (∑ l, q l * h l x)
      = ∑ l, ∑ l', p l * q l' * (g l x * h l' x) := fun x => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem hcs_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {F : ι → X → ℝ}
    (h : ∀ i, HasCompactSupport (F i)) : HasCompactSupport fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (fun x : X => ∑ i ∈ (∅ : Finset ι), F i x) = 0 := by
      funext x; rw [Finset.sum_empty]; rfl
    rw [h1]; exact HasCompactSupport.zero
  | insert b s hb ih => simp only [Finset.sum_insert hb]; exact (h b).add ih

variable {m k ν n N : ℕ}

theorem int_tn_mul {ρ ρ' : Eu m → ℝ} {ψ ψ' : Eu k → ℝ} (h1 : TF ρ) (h2 : TF ψ) (h3 : TF ρ')
    (h4 : TF ψ') : ∫ x, tn ρ ψ x * tn ρ' ψ' x = (∫ y, ρ y * ρ' y) * ∫ z, ψ z * ψ' z := by
  rw [int_jn ((h1.tn h2).mul (h3.tn h4)).int, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [tn_jn]; ring

theorem int_tn_sum {ρ ρ' : Fin N → Eu m → ℝ} {ψ ψ' : Fin N → Eu k → ℝ} (h1 : ∀ l, TF (ρ l))
    (h2 : ∀ l, TF (ψ l)) (h3 : ∀ l, TF (ρ' l)) (h4 : ∀ l, TF (ψ' l)) :
    ∫ x, (∑ l, tn (ρ l) (ψ l) x) * (∑ l, tn (ρ' l) (ψ' l) x)
      = ∑ l, ∑ l', (∫ y, ρ l y * ρ' l' y) * ∫ z, ψ l z * ψ' l' z := by
  have h5 := int_bil (μ := (volume : Measure (Eu (m + k)))) (g := fun l => tn (ρ l) (ψ l))
    (h := fun l => tn (ρ' l) (ψ' l)) (fun l => ((h1 l).tn (h2 l)).memLp 2)
    (fun l => ((h3 l).tn (h4 l)).memLp 2) (fun _ => 1) fun _ => 1
  simp only [one_mul] at h5
  rw [h5]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ =>
    int_tn_mul (h1 l) (h2 l) (h3 l') (h4 l')

/-! ### Integrals over the last variables -/

theorem int_last {F : Eu (m + k) → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Continuous (fun y => ∫ z, F (jn y z)) ∧ HasCompactSupport fun y => ∫ z, F (jn y z) := by
  constructor
  · have hK : IsCompact (p2 '' tsupport F) := hc.isCompact.image cont_p2
    have h1 : ∀ y, ∫ z, F (jn y z) = ∫ z in p2 '' tsupport F, F (jn y z) := fun y => by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      by_contra h
      exact hz ⟨jn y z, subset_tsupport _ h, p2_jn y z⟩
    simp only [h1]
    exact continuous_parametric_integral_of_continuous (f := fun y z => F (jn y z))
      (hF.comp (by fun_prop)) hK
  · refine HasCompactSupport.intro (hc.isCompact.image cont_p1) fun y hy => ?_
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_contra h
    exact hy ⟨jn y z, subset_tsupport _ h, p1_jn y z⟩

theorem integrable_jn {f : Eu (m + k) → ℝ} (hf : Integrable f volume) :
    Integrable (fun y => ∫ z, f (jn y z)) (volume : Measure (Eu m)) := by
  have he : MeasurableEmbedding (spl : Eu (m + k) → Eu m × Eu k) :=
    spl.toHomeomorph.measurableEmbedding
  have h2 : Integrable (fun p : Eu m × Eu k => f (jn p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← mp_spl.integrable_comp_emb he]
    refine hf.congr (Eventually.of_forall fun x => ?_)
    change f x = f (jn (p1 x) (p2 x)); rw [jn_p]
  exact h2.integral_prod_left

/-! ### The matrix of the lifted problem -/

/-- `(∫⟨S φₗ, S φₗ'⟩ - ∫⟨∇φₗ, ∇φₗ'⟩)` -/
def AA (S : Eu k → Mt ν) (φ : Fin N → Fin ν → Eu k → ℝ) : Mt N :=
  Matrix.of fun l l' => PP S φ l l' - DD φ l l'

theorem DD_symm (φ : Fin N → Fin ν → Eu k → ℝ) (l l' : Fin N) : DD φ l l' = DD φ l' l := by
  simp only [DD, mul_comm]

theorem PP_symm (S : Eu k → Mt ν) (φ : Fin N → Fin ν → Eu k → ℝ) (l l' : Fin N) :
    PP S φ l l' = PP S φ l' l := by
  simp only [PP, mul_comm]

theorem AA_herm (S : Eu k → Mt ν) (φ : Fin N → Fin ν → Eu k → ℝ) : (AA S φ).IsHermitian := by
  ext l l'
  rw [Matrix.conjTranspose_apply, star_trivial, AA, Matrix.of_apply, Matrix.of_apply, DD_symm,
    PP_symm]

/-- the Lieb–Thirring inequality for finite families, `L` is the constant -/
def LWi (k : ℕ) (L : ℝ) : Prop :=
  ∀ (ν N : ℕ) (S : Eu k → Mt ν), (∀ a b, TF fun z => S z a b) → (∀ z, (S z).IsHermitian) →
    ∀ φ : Fin N → Fin ν → Eu k → ℝ, (∀ l a, TF (φ l a)) →
    (∀ l l', ∑ a, ∫ z, φ l a z * φ l' a z = if l = l' then 1 else 0) →
    trF (fun t => max t 0 ^ (3 / 2 : ℝ)) (AA S φ) ≤ L * ∫ z, tp ((3 + k : ℕ) : ℝ) (S z)

/-! ### Linear algebra -/

theorem qf_sum (A : Mt N) (c : Fin n → ℝ) (x : Fin n → Fin N → ℝ) :
    ∑ i, ∑ j, c i * c j * qf A (x i) (x j)
      = qf A (fun l => ∑ i, c i * x i l) fun l => ∑ i, c i * x i l := by
  simp only [qf, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ i, ∑ l, ∑ j, ∑ l', c i * c j * (x i l * A l l' * x j l') :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, ∑ l', c i * c j * (x i l * A l l' * x j l') := Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ l', ∑ j, c i * c j * (x i l * A l l' * x j l') :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ l', ∑ i, ∑ j, c i * c j * (x i l * A l l' * x j l') :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem qf_sq {M : Mt N} (hM : M.IsHermitian) (t : Fin N → ℝ) :
    qf (M * M) t t = ∑ a, (∑ b, M a b * t b) ^ 2 := by
  have hs : ∀ a b, M a b = M b a := fun a b => by
    have := hM.apply a b; rwa [star_trivial, eq_comm] at this
  simp only [qf, Matrix.mul_apply, sq, Finset.sum_mul_sum]
  calc _ = ∑ a, ∑ b, ∑ e, t a * (M a e * M e b) * t b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑ e, ∑ b, t a * (M a e * M e b) * t b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, t a * (M a e * M e b) * t b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by rw [hs a e]; ring

/-- `⟨t, A t⟩ ≤ |√A₊ t|²` -/
theorem qf_le_rt {A : Mt N} (hA : A.IsHermitian) (t : Fin N → ℝ) :
    qf A t t ≤ ∑ a, (∑ b, rt A a b * t b) ^ 2 := by
  rw [← qf_sq (rt_herm A), rt, fc_mul, fc, qf_dgm]
  have h1 : qf A t t = qf (dgm (ev A) (vc A)) t t := by rw [← spec hA]
  rw [h1, qf_dgm]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
  rcases le_total (ev A c) 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero]; exact h
  · rw [Real.mul_self_sqrt h]

/-- `√A₊ = 0` if `A ≤ 0` -/
theorem rt_eq_zero {A : Mt N} (hA : A.IsHermitian) (h : ∀ t, qf A t t ≤ 0) : rt A = 0 := by
  have h1 : ∀ c, ev A c ≤ 0 := fun c => by
    have := h (vc A c)
    rwa [qf_ev hA, ite_eq_left rfl] at this
  ext a b
  rw [rt, fc, dgm_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Real.sqrt_eq_zero_of_nonpos (h1 c), zero_mul]

/-! ### The forms of a family of sums of products -/

section fam
variable {C : Fin n → Fin N → Eu m → ℝ} {φ : Fin N → Fin ν → Eu k → ℝ}
  {v : Fin n → Fin ν → Eu (m + k) → ℝ}

theorem DD_lift (hC : ∀ i l, TF (C i l)) (hφ : ∀ l a, TF (φ l a))
    (ho : ∀ l l', ∑ a, ∫ z, φ l a z * φ l' a z = if l = l' then 1 else 0)
    (hv : ∀ i a, v i a = fun x => ∑ l, tn (C i l) (φ l a) x) (i j : Fin n) :
    DD v i j = DD C i j + ∑ l, ∑ l', (∫ y, C i l y * C j l' y) * DD φ l l' := by
  have h1 : ∀ i a (s : Fin m) x, pdv (Fin.castAdd k s) (v i a) x
      = ∑ l, tn (pdv s (C i l)) (φ l a) x := fun i a s x => by
    rw [hv, pdv_sum _ fun l _ => (hC i l).tn (hφ l a)]
    exact Finset.sum_congr rfl fun l _ => pdv_tn_l (hC i l) (hφ l a) s x
  have h2 : ∀ i a (s : Fin k) x, pdv (Fin.natAdd m s) (v i a) x
      = ∑ l, tn (C i l) (pdv s (φ l a)) x := fun i a s x => by
    rw [hv, pdv_sum _ fun l _ => (hC i l).tn (hφ l a)]
    exact Finset.sum_congr rfl fun l _ => pdv_tn_r (hC i l) (hφ l a) s x
  have h3 : ∀ a (s : Fin m), ∫ x, pdv (Fin.castAdd k s) (v i a) x * pdv (Fin.castAdd k s) (v j a) x
      = ∑ l, ∑ l', (∫ y, pdv s (C i l) y * pdv s (C j l') y) * ∫ z, φ l a z * φ l' a z :=
    fun a s => by
      simp only [h1]
      exact int_tn_sum (fun l => (hC i l).pdv s) (fun l => hφ l a) (fun l => (hC j l).pdv s)
        fun l => hφ l a
  have h4 : ∀ a (s : Fin k), ∫ x, pdv (Fin.natAdd m s) (v i a) x * pdv (Fin.natAdd m s) (v j a) x
      = ∑ l, ∑ l', (∫ y, C i l y * C j l' y) * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z :=
    fun a s => by
      simp only [h2]
      exact int_tn_sum (hC i) (fun l => (hφ l a).pdv s) (hC j) fun l => (hφ l a).pdv s
  rw [DD]
  simp only [Fin.sum_univ_add, h3, h4, Finset.sum_add_distrib]
  congr 1
  · calc _ = ∑ s : Fin m, ∑ a, ∑ l, ∑ l', (∫ y, pdv s (C i l) y * pdv s (C j l') y)
          * ∫ z, φ l a z * φ l' a z := Finset.sum_comm
      _ = ∑ s : Fin m, ∑ l, ∑ l', (∫ y, pdv s (C i l) y * pdv s (C j l') y)
          * ∑ a, ∫ z, φ l a z * φ l' a z := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l' _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ s : Fin m, ∑ l, ∫ y, pdv s (C i l) y * pdv s (C j l) y := by
        simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = _ := Finset.sum_comm
  · calc _ = ∑ a, ∑ l, ∑ s : Fin k, ∑ l', (∫ y, C i l y * C j l' y)
          * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ l, ∑ a, ∑ s : Fin k, ∑ l', (∫ y, C i l y * C j l' y)
          * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z := Finset.sum_comm
      _ = ∑ l, ∑ a, ∑ l', ∑ s : Fin k, (∫ y, C i l y * C j l' y)
          * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ l, ∑ l', ∑ a, ∑ s : Fin k, (∫ y, C i l y * C j l' y)
          * ∫ z, pdv s (φ l a) z * pdv s (φ l' a) z :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = _ := by simp only [DD, Finset.mul_sum]

theorem ap_lift {S : Eu (m + k) → Mt ν}
    (hv : ∀ i a, v i a = fun x => ∑ l, tn (C i l) (φ l a) x) (i : Fin n) (a : Fin ν) (y : Eu m)
    (z : Eu k) : ap S (v i) a (jn y z) = ∑ l, C i l y * ap (fun z => S (jn y z)) (φ l) a z := by
  simp only [ap, hv, tn_jn, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring

theorem TF.ap {d : ℕ} {S : Eu d → Mt ν} (hS : ∀ a b, TF fun x => S x a b) {u : Fin ν → Eu d → ℝ}
    (hu : ∀ a, TF (u a)) (a : Fin ν) : TF (ap S u a) :=
  TF.sum Finset.univ fun b _ => (hS a b).mul (hu b)

theorem PP_lift {S : Eu (m + k) → Mt ν} (hS : ∀ a b, TF fun x => S x a b)
    (hC : ∀ i l, TF (C i l)) (hφ : ∀ l a, TF (φ l a))
    (hv : ∀ i a, v i a = fun x => ∑ l, tn (C i l) (φ l a) x) (i j : Fin n) :
    PP S v i j = ∫ y, ∑ l, ∑ l', C i l y * C j l' y * PP (fun z => S (jn y z)) φ l l' := by
  have hvT : ∀ i a, TF (v i a) := fun i a => by
    rw [hv]; exact TF.sum Finset.univ fun l _ => (hC i l).tn (hφ l a)
  have hI : ∀ a, TF fun x => ap S (v i) a x * ap S (v j) a x := fun a =>
    (TF.ap hS (hvT i) a).mul (TF.ap hS (hvT j) a)
  have hSy : ∀ y a b, TF fun z => S (jn y z) a b := fun y a b => (hS a b).sl_r y
  rw [PP, Finset.sum_congr rfl fun a _ => int_jn (hI a).int,
    ← integral_finsetSum _ fun a _ => integrable_jn (hI a).int]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  have h1 : ∀ a, ∫ z, ap S (v i) a (jn y z) * ap S (v j) a (jn y z)
      = ∑ l, ∑ l', C i l y * C j l' y * ∫ z, ap (fun z => S (jn y z)) (φ l) a z
        * ap (fun z => S (jn y z)) (φ l') a z := fun a => by
    simp only [ap_lift hv]
    exact int_bil (fun l => (TF.ap (hSy y) (hφ l) a).memLp 2)
      (fun l => (TF.ap (hSy y) (hφ l) a).memLp 2) _ _
  simp only [h1, PP, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

theorem PP_cont {S : Eu (m + k) → Mt ν} (hS : ∀ a b, TF fun x => S x a b)
    (hφ : ∀ l a, TF (φ l a)) (l l' : Fin N) :
    Continuous (fun y => PP (fun z => S (jn y z)) φ l l') ∧
      HasCompactSupport fun y => PP (fun z => S (jn y z)) φ l l' := by
  let g : Fin N → Fin ν → Eu (m + k) → ℝ := fun l a x => ∑ b, S x a b * φ l b (p2 x)
  have hg : ∀ l a, Continuous (g l a) ∧ HasCompactSupport (g l a) := fun l a => by
    have h1 : ∀ b, Continuous (fun x => S x a b * φ l b (p2 x)) ∧
        HasCompactSupport fun x : Eu (m + k) => S x a b * φ l b (p2 x) := fun b =>
      ⟨(hS a b).cont.mul ((hφ l b).cont.comp cont_p2), (hS a b).cs.mul_right⟩
    exact ⟨continuous_finsetSum _ fun b _ => (h1 b).1, hcs_sum _ fun b => (h1 b).2⟩
  have h3 : ∀ a y z, ap (fun z => S (jn y z)) (φ l) a z * ap (fun z => S (jn y z)) (φ l') a z
      = (fun x => g l a x * g l' a x) (jn y z) := fun a y z => by simp only [ap, g, p2_jn]
  have h4 : ∀ a, Continuous (fun y => ∫ z, (fun x => g l a x * g l' a x) (jn y z)) ∧
      HasCompactSupport fun y => ∫ z, (fun x => g l a x * g l' a x) (jn y z) := fun a =>
    int_last ((hg l a).1.mul (hg l' a).1) (hg l a).2.mul_right
  simp only [PP, h3]
  exact ⟨continuous_finsetSum _ fun a _ => (h4 a).1, hcs_sum _ fun a => (h4 a).2⟩

/-- the form of the family is the form of the coefficients with the potential `A(y)` -/
theorem QQ_lift {S : Eu (m + k) → Mt ν} (hS : ∀ a b, TF fun x => S x a b)
    (hC : ∀ i l, TF (C i l)) (hφ : ∀ l a, TF (φ l a))
    (ho : ∀ l l', ∑ a, ∫ z, φ l a z * φ l' a z = if l = l' then 1 else 0)
    (hv : ∀ i a, v i a = fun x => ∑ l, tn (C i l) (φ l a) x) (i j : Fin n) :
    DD v i j - PP S v i j = DD C i j
      - ∫ y, qf (AA (fun z => S (jn y z)) φ) (fun l => C i l y) fun l => C j l y := by
  have h1 : ∀ l l', Integrable (fun y => C i l y * C j l' y * PP (fun z => S (jn y z)) φ l l')
      volume := fun l l' =>
    (((hC i l).cont.mul (hC j l').cont).mul (PP_cont hS hφ l l').1).integrable_of_hasCompactSupport
      ((hC i l).cs.mul_right.mul_right)
  have h2 : ∀ l l', Integrable (fun y => C i l y * C j l' y * DD φ l l') volume := fun l l' =>
    ((hC i l).mul (hC j l')).int.mul_const _
  have h3 : ∀ y, qf (AA (fun z => S (jn y z)) φ) (fun l => C i l y) (fun l => C j l y)
      = ∑ l, ∑ l', C i l y * C j l' y * PP (fun z => S (jn y z)) φ l l'
        - ∑ l, ∑ l', C i l y * C j l' y * DD φ l l' := fun y => by
    simp only [qf, AA, Matrix.of_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
  simp only [h3]
  rw [integral_sub (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => h1 l l')
    (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => h2 l l'),
    DD_lift hC hφ ho hv, PP_lift hS hC hφ hv,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => h2 l l',
    Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun l' _ => h2 l l']
  simp only [integral_mul_const]
  ring

/-- **The lifting for a family of sums of products.** -/
theorem lift_fam {κ L : ℝ} (hκ : 0 ≤ κ) (h3 : BdG 3 κ) (hL : LWi k L)
    {S : Eu (3 + k) → Mt ν} (hS : ∀ a b, TF fun x => S x a b) (hs : ∀ x, (S x).IsHermitian)
    {C : Fin n → Fin N → Eu 3 → ℝ} {φ : Fin N → Fin ν → Eu k → ℝ}
    {v : Fin n → Fin ν → Eu (3 + k) → ℝ}
    (hC : ∀ i l, TF (C i l)) (hφ : ∀ l a, TF (φ l a))
    (ho : ∀ l l', ∑ a, ∫ z, φ l a z * φ l' a z = if l = l' then 1 else 0)
    (hv : ∀ i a, v i a = fun x => ∑ l, tn (C i l) (φ l a) x)
    (hneg : NegD fun i j => DD v i j - PP S v i j) :
    (n : ℝ) ≤ κ * L * ∫ x, tp ((3 + k : ℕ) : ℝ) (S x) := by
  let A : Eu 3 → Mt N := fun y => AA (fun z => S (jn y z)) φ
  have hA : ∀ y, (A y).IsHermitian := fun y => AA_herm _ _
  have hAc : ∀ l l', Continuous fun y => A y l l' := fun l l' =>
    (PP_cont hS hφ l l').1.sub continuous_const
  let R : Eu 3 → Mt N := fun y => rt (A y)
  have hRc : ∀ a b, Continuous fun y => R y a b := fun a b =>
    continuous_fc hA Real.continuous_sqrt hAc a b
  -- `A(y) ≤ 0` outside a compact set
  have hRs : ∀ a b, HasCompactSupport fun y => R y a b := fun a b => by
    let K : Set (Eu 3) := ⋃ a : Fin ν, ⋃ b : Fin ν, p1 '' tsupport fun x => S x a b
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
  -- the bound in three dimensions and the Lieb–Thirring inequality for each `y`
  refine (h3 _ _ _ (hRm _) hRh _ hC hneg').trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have hSi : Integrable (fun x => tp ((3 + k : ℕ) : ℝ) (S x)) volume :=
    integrable_tp (by positivity) (fun a b => (hS a b).memLp _) hs
  rw [int_jn hSi, ← integral_const_mul]
  refine integral_mono (integrable_tp (by positivity) (fun a b => hRm _ a b) hRh)
    ((integrable_jn hSi).const_mul L) fun y => ?_
  have h1 : tp ((3 : ℕ) : ℝ) (R y) = trF (fun t => max t 0 ^ (3 / 2 : ℝ)) (A y) := by
    rw [tp_rt]; norm_num
  beta_reduce
  rw [h1]
  exact hL _ _ _ (fun a b => (hS a b).sl_r y) (fun z => hs _) _ hφ ho

end fam

/-- **The lifting.** The bound with constant `κ` in three dimensions and the Lieb–Thirring inequality
with constant `L` in `k` dimensions give the bound with constant `κ L` in `3 + k` dimensions. -/
theorem lift {κ L : ℝ} (hκ : 0 ≤ κ) (h3 : BdG 3 κ) (hL : LWi k L) : BdS (3 + k) (κ * L) := by
  classical
  intro ν n S hS hs u hu hneg
  choose f hf1 hf2 using fun i a => dense_tn (hu i a)
  -- sums of products that are close to `u`
  have hfT : ∀ i a j, TF (f i a j : Eu (3 + k) → ℝ) := fun i a j => (f i a j).2
  have h1 : ∀ i a, Tendsto (fun j => eLpNorm (ap S (fun b => (f i b j : Eu (3 + k) → ℝ)) a
      - ap S (u i) a) 2 volume) atTop (𝓝 0) := fun i a => by
    have h2 : Tendsto (fun j => ∑ b, eLpNorm (fun x => S x a b) ⊤ volume
        * eLpNorm ((f i b j : Eu (3 + k) → ℝ) - u i b) 2 volume) atTop (𝓝 0) := by
      have h3 : Tendsto (fun j => ∑ b, eLpNorm (fun x => S x a b) ⊤ volume
          * eLpNorm ((f i b j : Eu (3 + k) → ℝ) - u i b) 2 volume) atTop
          (𝓝 (∑ b, eLpNorm (fun x => S x a b) ⊤ volume * 0)) :=
        tendsto_finsetSum _ fun b _ => ENNReal.Tendsto.const_mul (hf2 i b none)
          (Or.inr ((hS a b).memLp ⊤).eLpNorm_ne_top)
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun j => ?_
    have h3 : ap S (fun b => (f i b j : Eu (3 + k) → ℝ)) a - ap S (u i) a
        = ∑ b, (fun x => S x a b) • ((f i b j : Eu (3 + k) → ℝ) - u i b) := by
      funext x
      simp only [ap, Pi.sub_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => (mul_sub _ _ _).symm
    beta_reduce
    rw [h3]
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun b _ => ?_)
    exact eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (hS a b).cont.aestronglyMeasurable
      ((hfT i b j).cont.sub (hu i b).cont).aestronglyMeasurable
  have h2 : ∀ᶠ j in atTop, NegD fun i i' => DD (fun i a => (f i a j : Eu (3 + k) → ℝ)) i i'
      - PP S (fun i a => (f i a j : Eu (3 + k) → ℝ)) i i' := by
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
  let P : Finset (TS 3 × TS k) :=
    Finset.univ.biUnion fun i => Finset.univ.biUnion fun a => (c i a).support
  have hP : ∀ i a, (c i a).support ⊆ P := fun i a p hp =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hp⟩⟩
  have h3' : ∀ i a x, (f i a j : Eu (3 + k) → ℝ) x
      = ∑ p : P, c i a p * tn (p.1.1 : Eu 3 → ℝ) (p.1.2 : Eu k → ℝ) x := fun i a x => by
    let T : TS 3 × TS k → TS (3 + k) := fun p =>
      ⟨tn (p.1 : Eu 3 → ℝ) (p.2 : Eu k → ℝ), TF.tn p.1.2 p.2.2⟩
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
  let C : Fin n → Fin N → Eu 3 → ℝ := fun i l y =>
    ∑ q : P × Fin ν, c i q.2 q.1 * α q l * (q.1.1.1 : Eu 3 → ℝ) y
  have hC : ∀ i l, TF (C i l) := fun i l =>
    TF.sum Finset.univ fun q _ => TF.const_mul q.1.1.1.2 _
  refine lift_fam hκ h3 hL hS hs hC hφ ho (v := fun i a => (f i a j : Eu (3 + k) → ℝ))
    (fun i a => funext fun x => ?_) hj
  have h4 : ∀ q : P × Fin ν, (if a = q.2 then (q.1.1.2 : Eu k → ℝ) (p2 x) else 0)
      = ∑ l, α q l * φ l a (p2 x) := fun q => hα q a (p2 x)
  calc (f i a j : Eu (3 + k) → ℝ) x
      = ∑ q : P × Fin ν, c i q.2 q.1 * (q.1.1.1 : Eu 3 → ℝ) (p1 x)
          * (if a = q.2 then (q.1.1.2 : Eu k → ℝ) (p2 x) else 0) := by
        rw [h3', Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tn, mul_assoc]
    _ = ∑ q : P × Fin ν, ∑ l, c i q.2 q.1 * α q l * (q.1.1.1 : Eu 3 → ℝ) (p1 x) * φ l a (p2 x) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [h4, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l, tn (C i l) (φ l a) x := by
        rw [Finset.sum_comm]
        simp only [tn, C, Finset.sum_mul]

end

end BeatLieb.V2.Nd
