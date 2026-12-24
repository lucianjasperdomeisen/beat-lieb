module

public import BeatLieb.D4.OneS

/-!
# The two ends of the half line
-/

@[expose] public section

namespace BeatLieb.D4.One

open Real Filter Topology Set
open BeatLieb.V2 (pv ad dv nx pv_ad pv_neg pv_dv pv_nx trm pv_trm tay_deriv tay pvQ av shh sh1 ath lgLU
  hsm pvQ_cast av_nonneg av_le pv_shh pv_sh1 pv_head lgLU_sound sum_cast hsm_le sum_abs_le sum_le'
  quad_nonneg)
open BeatLieb.D4 (gg gk gg_deriv gg_zero gk_deriv)

noncomputable section

variable {Y : List At} {N : ℕ}

theorem pv_m1 (l : List ℤ) (t : ℝ) : pv (m1 l) t = (1 - t) * pv l t := by
  rw [m1, pv_ad, pv, pv_neg]; push_cast; ring

theorem At.lowA_le {x : At} (hx : x.ok N = true) (h0 : zz (x.L.getD 1 []) = true) {r : ℚ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hr : μ ≤ r) : μ ^ 3 * x.lowA r ≤ x.f 1 μ := by
  have ha := At.ok_pos hx
  set l := (x.L.getD 1 []).tail.tail with hl
  set D := m1 (m1 l) with hD
  have hy : 0 ≤ x.a * μ := mul_nonneg ha.le hμ
  have h1 : 0 < 1 + x.a * μ := by linarith
  set t := x.a * μ / (1 + x.a * μ) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ x.a * r := (div_le_self hy (by linarith)).trans (mul_le_mul_of_nonneg_left hr ha.le)
  have h2 : x.f 1 μ = μ ^ 3 * (x.c * x.a ^ 3 * pv D t) := by
    have h3 : pv D t = (1 - t) * ((1 - t) * pv l t) := by rw [hD, pv_m1, pv_m1]
    rw [At.f, ite_eq_right one_ne_zero, gF, ← ht, zz_iff h0, ← hl, h3]
    have h4 : 1 - t = 1 / (1 + x.a * μ) := by rw [ht]; field_simp; ring
    have h5 : t = x.a * μ * (1 / (1 + x.a * μ)) := by rw [ht]; ring
    rw [h4]
    nth_rewrite 1 [h5]
    push_cast
    ring
  have h6 := av_le D.tail (t := t) (r := x.a * r) (by rw [abs_of_nonneg ht0]; push_cast; exact ht1)
  have h7 : |(x.c : ℝ) * x.a ^ 3 * (t * pv D.tail t)|
      ≤ |(x.c : ℝ)| * x.a ^ 3 * (x.a * r * av D.tail (x.a * r)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x.a ^ 3)]
    have h9 := ht0.trans ht1
    gcongr
  have h8 := (abs_le.mp h7).1
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pv_head D, At.lowA]
  push_cast at h8 ⊢
  rw [mul_add]
  linarith

theorem At.uppA_le {x : At} (hx : x.ok N = true) {r : ℚ} (hr0 : 0 < r) {μ : ℝ} (hr : (r : ℝ) ≤ μ) :
    μ * x.uppA r ≤ x.f 1 μ := by
  have ha := At.ok_pos hx
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hμ : 0 < μ := hr0'.trans_le hr
  set D := sh1 (x.L.getD 1 []) with hD
  have hy : 0 ≤ x.a * μ := mul_nonneg ha.le hμ.le
  have h1 : 0 < 1 + x.a * μ := by linarith
  set v := 1 / (1 + x.a * μ) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 / (1 + x.a * r) := by
    rw [hv]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h2 : x.f 1 μ = μ * (x.c * x.a * pv D v) := by
    have h4 : 1 - v = x.a * μ / (1 + x.a * μ) := by rw [hv]; field_simp; ring
    rw [At.f, ite_eq_right one_ne_zero, gF, hD, pv_sh1, h4]
    push_cast
    ring
  have h6 := av_le D.tail (t := v) (r := 1 / (1 + x.a * r)) (by
    rw [abs_of_nonneg hv0]; push_cast; exact hv1)
  have h9 : (0 : ℝ) ≤ 1 / (1 + x.a * r) := by positivity
  have h7 : |(x.c : ℝ) * x.a * (v * pv D.tail v)|
      ≤ |(x.c : ℝ)| * x.a * (1 / (1 + x.a * r) * av D.tail (1 / (1 + x.a * r))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_pos ha]
    gcongr
  have h8 := (abs_le.mp h7).1
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pv_head D, At.uppA]
  push_cast at h8 ⊢
  rw [mul_add]
  linarith

theorem lowE_sound (hY : ∀ x ∈ Y, x.ok N = true) {r : ℚ} (h : lowE Y r = true) {μ : ℝ} (hμ : 0 ≤ μ)
    (hr : μ ≤ r) : 0 ≤ Hj Y 1 μ := by
  simp only [lowE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  have h3 : (0 : ℝ) ≤ ((Y.map fun x => x.lowA r).sum : ℚ) := by exact_mod_cast h2
  rw [sum_cast] at h3
  have h4 : μ ^ 3 * (Y.map fun x => ((x.lowA r : ℚ) : ℝ)).sum ≤ Hj Y 1 μ := by
    rw [← List.sum_map_mul_left]
    exact sum_le' fun x hx => At.lowA_le (hY x hx) (h1 x hx) hμ hr
  exact (mul_nonneg (by positivity) h3).trans h4

theorem uppE_sound (hY : ∀ x ∈ Y, x.ok N = true) {r : ℚ} (h : uppE Y r = true) {μ : ℝ}
    (hr : (r : ℝ) ≤ μ) : 0 ≤ Hj Y 1 μ := by
  simp only [uppE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (0 : ℝ) < r := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ ((Y.map fun x => x.uppA r).sum : ℚ) := by exact_mod_cast h2
  rw [sum_cast] at h3
  have h4 : μ * (Y.map fun x => ((x.uppA r : ℚ) : ℝ)).sum ≤ Hj Y 1 μ := by
    rw [← List.sum_map_mul_left]
    exact sum_le' fun x hx => At.uppA_le (hY x hx) h1 hr
  exact (mul_nonneg (h1'.le.trans hr) h3).trans h4

theorem mono_log (hN : 0 < N) (hY : ∀ x ∈ Y, x.ok N = true) {μ ν : ℝ} (hμ : 0 < μ) (hμν : μ ≤ ν)
    (h : ∀ x, μ ≤ x → x ≤ ν → 0 ≤ Hj Y 1 x) : Hj Y 0 μ ≤ Hj Y 0 ν := by
  have hν := hμ.trans_le hμν
  have h1 : ∀ s, HasDerivAt (fun s => Hj Y 0 (μ * exp s)) (Hj Y 1 (μ * exp s)) s :=
    fun s => Hj_deriv hY hμ.le hN s
  have hl : 0 ≤ log (ν / μ) := log_nonneg ((one_le_div hμ).mpr hμν)
  have h2 : MonotoneOn (fun s => Hj Y 0 (μ * exp s)) (Icc 0 (log (ν / μ))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (h1 s).continuousAt.continuousWithinAt)
      (fun s _ => (h1 s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(h1 s).deriv]
    refine h _ ?_ ?_
    · have := one_le_exp hs.1.le
      nlinarith
    · have h3 := (exp_le_exp.mpr hs.2.le).trans_eq (exp_log (by positivity))
      calc μ * exp s ≤ μ * (ν / μ) := by gcongr
        _ = ν := by field_simp
  have h3 := h2 ⟨le_rfl, hl⟩ ⟨hl, le_rfl⟩ hl
  simp only [exp_zero, mul_one, exp_log (div_pos hν hμ)] at h3
  rwa [mul_div_cancel₀ _ hμ.ne'] at h3

theorem Hj_tendsto (Y : List At) : Tendsto (Hj Y 0) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ p L, ContinuousAt (gF p L) 0 := fun p L => by
    have h2 : ∀ l, Continuous (pv l) := fun l =>
      continuous_iff_continuousAt.mpr fun t => (pv_dv l t).continuousAt
    have h3 : ContinuousAt (fun x : ℝ => x / (1 + x)) 0 :=
      continuousAt_id.div (by fun_prop) (by norm_num)
    have h4 : ContinuousAt gg 0 := (gg_deriv le_rfl).continuousAt
    exact (h4.const_mul _).add (continuousAt_id.mul
      (ContinuousAt.comp (f := fun x : ℝ => x / (1 + x)) (h2 L).continuousAt h3))
  have h2 : ∀ p L, gF p L 0 = 0 := fun p L => by simp [gF, gg_zero]
  have h3 : ∀ x : At, Tendsto (x.f 0) (𝓝 0) (𝓝 0) := fun x => by
    have h4 : ContinuousAt (fun μ : ℝ => (x.a : ℝ) * μ) 0 := by fun_prop
    have h5 := (ContinuousAt.comp (f := fun μ : ℝ => (x.a : ℝ) * μ) (g := gF x.p (x.L.getD 0 []))
      (x := 0) (by rw [mul_zero]; exact h1 _ _) h4).tendsto.const_mul (x.c : ℝ)
    simp only [Function.comp_apply, mul_zero, h2] at h5
    exact h5
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  induction Y with
  | nil => exact tendsto_const_nhds
  | cons x Y ih =>
    have := (h3 x).add ih
    rwa [add_zero] at this

/-- **the inequality of one variable** from the four tests -/
theorem one_var (hN : 0 < N) (hY : ∀ x ∈ Y, x.ok N = true) {r₀ r₁ : ℚ} (h0 : lowE Y r₀ = true)
    (h1 : ∀ μ : ℝ, r₀ < μ → μ ≤ 1 → 0 ≤ Hj Y 0 μ) (h2 : ∀ μ : ℝ, 1 < μ → μ ≤ r₁ → 1 ≤ Hj Y 0 μ)
    (hr : 1 < r₁) (h3 : uppE Y r₁ = true) (μ : ℝ) (hμ : 0 < μ) :
    (if 1 < μ then (1 : ℝ) else 0) ≤ Hj Y 0 μ := by
  have hr' : (1 : ℝ) < r₁ := by exact_mod_cast hr
  split_ifs with h4
  · rcases le_or_gt μ r₁ with h5 | h5
    · exact h2 μ h4 h5
    · exact (h2 r₁ hr' le_rfl).trans (mono_log hN hY (by linarith) h5.le fun x hx _ =>
        uppE_sound hY h3 hx)
  · rcases le_or_gt μ r₀ with h5 | h5
    · refine le_of_tendsto (Hj_tendsto Y) ?_
      filter_upwards [Ioc_mem_nhdsGT hμ] with x hx
      exact mono_log hN hY hx.1 hx.2 fun y hy1 hy2 =>
        lowE_sound hY h0 (hx.1.le.trans hy1) (hy2.trans h5)
    · exact h1 μ h5 (not_lt.mp h4)

end

end BeatLieb.D4.One
