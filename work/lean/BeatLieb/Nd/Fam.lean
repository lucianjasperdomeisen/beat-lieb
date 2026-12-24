module

public import BeatLieb.Nd.Sch
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Families of test functions on `ℝ^d` with values in `ℝ^ν` and their quadratic forms

For a family `u₁, …, uₙ` the matrices `DD u i j = ∫⟨∇uᵢ, ∇uⱼ⟩` and `PP S u i j = ∫⟨S uᵢ, S uⱼ⟩` contain
all that is needed. `BdS d κ` is the bound `n ≤ κ ∫ tr |S|^d` for smooth `S`, `BdG d κ` for `S ∈ L^d`.
-/

@[expose] public section

namespace BeatLieb.V2.Nd

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

noncomputable section

/-- `ℝ^d` -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d ν n : ℕ}

/-- the standard basis vectors -/
def eb (s : Fin d) : Eu d := EuclideanSpace.single s 1

/-- real test functions on `ℝ^d` -/
structure TF (f : Eu d → ℝ) : Prop where
  sm : ContDiff ℝ ∞ f
  cs : HasCompactSupport f

/-- the partial derivative `∂ₛf` -/
def pdv (s : Fin d) (f : Eu d → ℝ) (x : Eu d) : ℝ := fderiv ℝ f x (eb s)

namespace TF
variable {f g : Eu d → ℝ}

theorem cont (hf : TF f) : Continuous f := hf.sm.continuous

theorem diff (hf : TF f) : Differentiable ℝ f := hf.sm.differentiable (by simp)

theorem memLp (hf : TF f) (p : ℝ≥0∞) : MemLp f p volume :=
  hf.cont.memLp_of_hasCompactSupport hf.cs

theorem int (hf : TF f) : Integrable f volume := hf.cont.integrable_of_hasCompactSupport hf.cs

theorem pdv (hf : TF f) (s : Fin d) : TF (pdv s f) := by
  refine ⟨?_, ?_⟩
  · have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.sm.fderiv_right (by simp)
    exact h.clm_apply contDiff_const
  · exact hf.cs.fderiv_apply (𝕜 := ℝ) (eb s)

theorem zero : TF fun _ : Eu d => (0 : ℝ) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem add (hf : TF f) (hg : TF g) : TF fun x => f x + g x := ⟨hf.sm.add hg.sm, hf.cs.add hg.cs⟩

theorem mul (hf : TF f) (hg : TF g) : TF fun x => f x * g x := ⟨hf.sm.mul hg.sm, hf.cs.mul_right⟩

theorem const_mul (hf : TF f) (c : ℝ) : TF fun x => c * f x :=
  ⟨contDiff_const.mul hf.sm, hf.cs.mul_left⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Eu d → ℝ} (hF : ∀ i ∈ s, TF (F i)) :
    TF fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem exists_bound (hf : TF f) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf.cs.exists_bound_of_continuous hf.cont
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

end TF

theorem pdv_add {f g : Eu d → ℝ} (hf : TF f) (hg : TF g) (s : Fin d) (x : Eu d) :
    pdv s (fun x => f x + g x) x = pdv s f x + pdv s g x := by
  simp only [pdv]
  rw [fderiv_fun_add (hf.diff x) (hg.diff x)]; rfl

theorem pdv_const_mul {f : Eu d → ℝ} (hf : TF f) (c : ℝ) (s : Fin d) (x : Eu d) :
    pdv s (fun x => c * f x) x = c * pdv s f x := by
  simp only [pdv]
  rw [fderiv_const_mul (hf.diff x)]; rfl

theorem pdv_sum {ι : Type*} (t : Finset ι) {F : ι → Eu d → ℝ} (hF : ∀ i ∈ t, TF (F i))
    (s : Fin d) (x : Eu d) : pdv s (fun x => ∑ i ∈ t, F i x) x = ∑ i ∈ t, pdv s (F i) x := by
  simp only [pdv]
  rw [fderiv_fun_sum fun i hi => (hF i hi).diff x, _root_.sum_apply]

/-! ### Convergence of integrals of products -/

theorem tendsto_int_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : ℕ → X → ℝ}
    {f₀ g₀ : X → ℝ} (hf : ∀ m, MemLp (f m) 2 μ) (hf₀ : MemLp f₀ 2 μ) (hg : ∀ m, MemLp (g m) 2 μ)
    (hg₀ : MemLp g₀ 2 μ) (h1 : Tendsto (fun m => eLpNorm (f m - f₀) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun m => eLpNorm (g m - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, f m x * g m x ∂μ) atTop (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  have h3 : ∀ {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := fun {f g} hf hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  have h4 : ∀ {f : ℕ → X → ℝ} {f₀ : X → ℝ} (hf : ∀ m, MemLp (f m) 2 μ) (hf₀ : MemLp f₀ 2 μ),
      Tendsto (fun m => eLpNorm (f m - f₀) 2 μ) atTop (𝓝 0) →
      Tendsto (fun m => (hf m).toLp (f m)) atTop (𝓝 (hf₀.toLp f₀)) := fun {f f₀} hf hf₀ h => by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    exact h
  simp only [h3 (hf _) (hg _), h3 hf₀ hg₀]
  exact (h4 hf hf₀ h1).inner (h4 hg hg₀ h2)

/-! ### Negative definite matrices -/

/-- `Q` is negative definite -/
def NegD (Q : Fin n → Fin n → ℝ) : Prop :=
  ∀ c : Fin n → ℝ, c ≠ 0 → ∑ i, ∑ j, c i * c j * Q i j < 0

theorem NegD.mono {Q Q' : Fin n → Fin n → ℝ} (hQ : NegD Q)
    (h : ∀ c : Fin n → ℝ, ∑ i, ∑ j, c i * c j * Q' i j ≤ ∑ i, ∑ j, c i * c j * Q i j) : NegD Q' :=
  fun c hc => (h c).trans_lt (hQ c hc)

/-- being negative definite is an open condition -/
theorem NegD.ev {ι : Type*} {l : Filter ι} {Q : Fin n → Fin n → ℝ} (hQ : NegD Q)
    {Qm : ι → Fin n → Fin n → ℝ} (h : ∀ i j, Tendsto (fun m => Qm m i j) l (𝓝 (Q i j))) :
    ∀ᶠ m in l, NegD (Qm m) := by
  have h1 : Tendsto Qm l (𝓝 Q) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have h2 : ∀ᶠ q : Fin n → Fin n → ℝ in 𝓝 Q, ∀ c ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      ∑ i, ∑ j, c i * c j * q i j < 0 := by
    refine (isCompact_sphere (0 : Fin n → ℝ) 1).eventually_forall_of_forall_eventually
      (P := fun (q : Fin n → Fin n → ℝ) c => ∑ i, ∑ j, c i * c j * q i j < 0) fun c hc => ?_
    have h3 : Continuous fun z : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i, ∑ j, z.2 i * z.2 j * z.1 i j := by fun_prop
    refine h3.continuousAt.eventually_lt continuousAt_const (hQ c fun h0 => ?_)
    rw [h0] at hc
    simp at hc
  filter_upwards [h1.eventually h2] with m hm c hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h4 := hm (‖c‖⁻¹ • c) (by simp [norm_smul, hc0.ne'])
  have h5 : ∑ i, ∑ j, (‖c‖⁻¹ • c) i * (‖c‖⁻¹ • c) j * Qm m i j
      = (‖c‖⁻¹ * ‖c‖⁻¹) * ∑ i, ∑ j, c i * c j * Qm m i j := by
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h5] at h4
  by_contra h6
  have h7 : 0 ≤ (‖c‖⁻¹ * ‖c‖⁻¹) * ∑ i, ∑ j, c i * c j * Qm m i j :=
    mul_nonneg (by positivity) (not_lt.mp h6)
  linarith

/-! ### The two forms and the bounds -/

/-- `∫⟨∇uᵢ, ∇uⱼ⟩` -/
def DD (u : Fin n → Fin ν → Eu d → ℝ) (i j : Fin n) : ℝ :=
  ∑ a, ∑ s, ∫ x, pdv s (u i a) x * pdv s (u j a) x

/-- `(S u)_a` -/
def ap (S : Eu d → Mt ν) (u : Fin ν → Eu d → ℝ) (a : Fin ν) (x : Eu d) : ℝ :=
  ∑ b, S x a b * u b x

/-- `∫⟨S uᵢ, S uⱼ⟩` -/
def PP (S : Eu d → Mt ν) (u : Fin n → Fin ν → Eu d → ℝ) (i j : Fin n) : ℝ :=
  ∑ a, ∫ x, ap S (u i) a x * ap S (u j) a x

/-- the bound `n ≤ κ ∫ tr |S|^d` for smooth compactly supported `S` -/
def BdS (d : ℕ) (κ : ℝ) : Prop :=
  ∀ (ν n : ℕ) (S : Eu d → Mt ν) (_ : ∀ a b, TF fun x => S x a b) (_ : ∀ x, (S x).IsHermitian)
    (u : Fin n → Fin ν → Eu d → ℝ) (_ : ∀ i a, TF (u i a)),
    NegD (fun i j => DD u i j - PP S u i j) → (n : ℝ) ≤ κ * ∫ x, tp d (S x)

/-- the bound `n ≤ κ ∫ tr |S|^d` for `S ∈ L^d` -/
def BdG (d : ℕ) (κ : ℝ) : Prop :=
  ∀ (ν n : ℕ) (S : Eu d → Mt ν) (_ : ∀ a b, MemLp (fun x => S x a b) d volume)
    (_ : ∀ x, (S x).IsHermitian) (u : Fin n → Fin ν → Eu d → ℝ) (_ : ∀ i a, TF (u i a)),
    NegD (fun i j => DD u i j - PP S u i j) → (n : ℝ) ≤ κ * ∫ x, tp d (S x)

/-- a quadratic form in the coefficients -/
theorem sum_sq_co {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : Fin n → X → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * ∫ x, f i x * f j x ∂μ = ∫ x, (∑ i, c i * f i x) ^ 2 ∂μ := by
  have h1 : ∀ i j, Integrable (fun x => c i * c j * (f i x * f j x)) μ := fun i j =>
    ((hf i).integrable_mul (hf j)).const_mul _
  have h2 : ∀ x, (∑ i, c i * f i x) ^ 2 = ∑ i, ∑ j, c i * c j * (f i x * f j x) := fun x => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

end

end BeatLieb.V2.Nd
