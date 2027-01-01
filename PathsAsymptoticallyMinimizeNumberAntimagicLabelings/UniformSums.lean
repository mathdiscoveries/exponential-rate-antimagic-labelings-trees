/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.WeakDuality
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Examples
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The densities `g_d` and the constant `κ`

Lemma 2.3 (ii) and (iii) of the written proof: `0 ≤ g_d ≤ 3/4` and `∫ D(g_d) ≤ κ` for `d ≥ 3`, and `κ < 0.395`.
For `d ≥ 3` the file also contains the bound `g_d(s) ≤ s² / 2` on `[0, 1]`, which gives `∫₀¹ g_d ≤ 1/6` in Section 10.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-! ## Averages over a unit window -/

/-- The average of `H` over the window `[s - 1, s]`. -/
def smear (H : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, H (s - x)

theorem smear_eq (H : ℝ → ℝ) (s : ℝ) :
    smear H s = ∫ x, (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x * H (s - x) := by
  rw [smear, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp [hx]
  · simp [hx]

theorem integrable_window : Integrable ((Set.Ioc (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

theorem integrable_smear_integrand {H : ℝ → ℝ} (hH : Integrable H) :
    Integrable (fun p : ℝ × ℝ => (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) p.2 * H (p.1 - p.2))
      (volume.prod volume) :=
  integrable_window.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hH

theorem integrable_smear {H : ℝ → ℝ} (hH : Integrable H) : Integrable (smear H) := by
  have h : smear H = fun s => ∫ x, (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x * H (s - x) :=
    funext (smear_eq H)
  rw [h]
  exact (integrable_smear_integrand hH).integral_prod_left

theorem integral_smear {H : ℝ → ℝ} (hH : Integrable H) : ∫ s, smear H s = ∫ s, H s := by
  simp only [smear_eq]
  rw [integral_integral_swap (integrable_smear_integrand hH)]
  have h : ∀ x, ∫ s, (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x * H (s - x) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x * ∫ s, H s := fun x => by
    rw [integral_const_mul, integral_sub_right_eq_self]
  simp only [h]
  rw [integral_mul_const, integral_indicator measurableSet_Ioc]
  simp

theorem intervalIntegrable_shift {H : ℝ → ℝ} (hH : Integrable H) (s : ℝ) :
    IntervalIntegrable (fun x => H (s - x)) volume 0 1 :=
  (hH.comp_sub_left s).intervalIntegrable

/-! ## The functions `g_d` -/

theorem uniformSum_smear (d : ℕ) : uniformSum (d + 2) = smear (uniformSum (d + 1)) := rfl

theorem uniformSum_basic (d : ℕ) : Integrable (uniformSum (d + 1)) ∧ (∀ s, 0 ≤ uniformSum (d + 1) s) ∧
    (∀ s, uniformSum (d + 1) s ≤ 1) ∧ (∀ s, s ∉ Set.Icc (0 : ℝ) (d + 1) → uniformSum (d + 1) s = 0) ∧
    ∫ s, uniformSum (d + 1) s = 1 := by
  induction d with
  | zero =>
    refine ⟨Admissible.integrable_indicator_one, fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) _,
      fun s => Set.indicator_le_self' (fun _ _ => zero_le_one) _, fun s hs => ?_,
      Admissible.integral_indicator_one⟩
    exact Set.indicator_of_notMem (by simpa using hs) _
  | succ d ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨integrable_smear h1, fun s => intervalIntegral.integral_nonneg zero_le_one fun x _ => h2 _,
      fun s => ?_, fun s hs => ?_, (integral_smear h1).trans h5⟩
    · have h6 : ∫ x in (0 : ℝ)..1, uniformSum (d + 1) (s - x) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_shift h1 s) (by simp) fun x _ => h3 _
      have h7 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
      rw [h7] at h6
      exact h6
    · change ∫ x in (0 : ℝ)..1, uniformSum (d + 1) (s - x) = 0
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_]
      · simp
      · rw [Set.uIcc_of_le zero_le_one] at hx
        refine h4 _ fun h => hs ⟨by linarith [h.1, hx.1], ?_⟩
        push_cast
        linarith [h.2, hx.2]

theorem uniformSum_basic' {d : ℕ} (hd : 1 ≤ d) : Integrable (uniformSum d) ∧ (∀ s, 0 ≤ uniformSum d s) ∧
    (∀ s, uniformSum d s ≤ 1) ∧ (∀ s, s ∉ Set.Icc (0 : ℝ) d → uniformSum d s = 0) ∧
    ∫ s, uniformSum d s = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := uniformSum_basic n
  simp only [Nat.succ_eq_add_one] at h ⊢
  push_cast at h ⊢
  exact h

theorem continuous_uniformSum (d : ℕ) : Continuous (uniformSum (d + 2)) := by
  induction d with
  | zero =>
    have h : uniformSum 2 = fun s => max (min s (2 - s)) 0 := funext uniformSum_two
    rw [h]
    exact continuous_tent
  | succ d ih =>
    rw [uniformSum_smear]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact ih.comp (continuous_fst.sub continuous_snd)

theorem continuous_uniformSum' {d : ℕ} (hd : 2 ≤ d) : Continuous (uniformSum d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact continuous_uniformSum n

/-! ## The function `g_3` -/

theorem integral_tent_left {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, max (min t (2 - t)) 0 = b ^ 2 / 2 - a ^ 2 / 2 := by
  rw [intervalIntegral.integral_congr (g := fun t => t) fun t ht => ?_, integral_id]
  · ring
  · rw [Set.uIcc_of_le hab] at ht
    simp only
    rw [min_eq_left (by linarith [ht.2]), max_eq_left (by linarith [ht.1])]

theorem integral_tent_right {a b : ℝ} (h0 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    ∫ t in a..b, max (min t (2 - t)) 0 = (2 - a) ^ 2 / 2 - (2 - b) ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b) (fun t : ℝ => t) 2
  rw [intervalIntegral.integral_congr (g := fun t => 2 - t) fun t ht => ?_, h, integral_id]
  · ring
  · rw [Set.uIcc_of_le hab] at ht
    simp only
    rw [min_eq_right (by linarith [ht.1]), max_eq_left (by linarith [ht.2])]

theorem uniformSum_three_window (s : ℝ) : uniformSum 3 s = ∫ t in (s - 1)..s, max (min t (2 - t)) 0 := by
  rw [uniformSum_three, intervalIntegral.integral_comp_sub_left (fun t => max (min t (2 - t)) 0) s, sub_zero]

theorem tent_integrable (a b : ℝ) : IntervalIntegrable (fun t : ℝ => max (min t (2 - t)) 0) volume a b :=
  continuous_tent.intervalIntegrable _ _

theorem uniformSum_three_left {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : uniformSum 3 s = s ^ 2 / 2 := by
  rw [uniformSum_three_window, ← intervalIntegral.integral_add_adjacent_intervals (tent_integrable _ 0)
    (tent_integrable 0 _), integral_tent_left le_rfl h0 h1]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
  · simp
  · rw [Set.uIcc_of_le (by linarith)] at ht
    exact max_eq_right ((min_le_left _ _).trans ht.2)

theorem uniformSum_three_mid {s : ℝ} (h0 : 1 ≤ s) (h1 : s ≤ 2) :
    uniformSum 3 s = 3 / 4 - (s - 3 / 2) ^ 2 := by
  rw [uniformSum_three_window, ← intervalIntegral.integral_add_adjacent_intervals (tent_integrable _ 1)
    (tent_integrable 1 _), integral_tent_left (by linarith) (by linarith) le_rfl,
    integral_tent_right le_rfl h0 h1]
  ring

theorem uniformSum_three_right {s : ℝ} (h0 : 2 ≤ s) (h1 : s ≤ 3) : uniformSum 3 s = (3 - s) ^ 2 / 2 := by
  rw [uniformSum_three_window, ← intervalIntegral.integral_add_adjacent_intervals (tent_integrable _ 2)
    (tent_integrable 2 _), integral_tent_right (by linarith) (by linarith) le_rfl]
  rw [intervalIntegral.integral_congr (a := 2) (g := fun _ => 0) fun t ht => ?_]
  · simp
    ring
  · rw [Set.uIcc_of_le (by linarith)] at ht
    exact max_eq_right ((min_le_right _ _).trans (by linarith [ht.1]))

theorem uniformSum_three_le (s : ℝ) : uniformSum 3 s ≤ 3 / 4 := by
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 3
  · rcases le_total s 1 with h1 | h1
    · rw [uniformSum_three_left hs.1 h1]
      nlinarith [hs.1]
    · rcases le_total s 2 with h2 | h2
      · rw [uniformSum_three_mid h1 h2]
        nlinarith [sq_nonneg (s - 3 / 2)]
      · rw [uniformSum_three_right h2 hs.2]
        nlinarith [hs.2]
  · rw [(uniformSum_basic 2).2.2.2.1 s (by push_cast; norm_num at hs ⊢; exact hs)]
    norm_num

theorem uniformSum_le (d : ℕ) (s : ℝ) : uniformSum (d + 3) s ≤ 3 / 4 := by
  induction d generalizing s with
  | zero => exact uniformSum_three_le s
  | succ d ih =>
    have h6 : ∫ x in (0 : ℝ)..1, uniformSum (d + 3) (s - x) ≤ ∫ _ in (0 : ℝ)..1, (3 / 4 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_shift (uniformSum_basic (d + 2)).1 s)
        (by simp) fun x _ => ih _
    have h7 : ∫ _ in (0 : ℝ)..1, (3 / 4 : ℝ) = 3 / 4 := by simp
    rw [h7] at h6
    exact h6

/-- On `[0, 1]` every `g_d` with `d ≥ 3` is at most `s² / 2`. -/
theorem uniformSum_le_sq (d : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : uniformSum (d + 3) s ≤ s ^ 2 / 2 := by
  induction d generalizing s with
  | zero => exact (uniformSum_three_left h0 h1).le
  | succ d ih =>
    have h6 : ∫ x in (0 : ℝ)..1, uniformSum (d + 3) (s - x) ≤ ∫ _ in (0 : ℝ)..1, (s ^ 2 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_shift (uniformSum_basic (d + 2)).1 s) (by simp) fun x hx => ?_
      rcases le_or_gt x s with h | h
      · refine (ih (by linarith) (by linarith [hx.1])).trans ?_
        nlinarith [hx.1]
      · rw [(uniformSum_basic (d + 2)).2.2.2.1 _ fun h' => by linarith [h'.1]]
        positivity
    have h7 : ∫ _ in (0 : ℝ)..1, (s ^ 2 / 2 : ℝ) = s ^ 2 / 2 := by simp
    rw [h7] at h6
    exact h6

theorem integral_uniformSum_unit_le (d : ℕ) : ∫ s in (0 : ℝ)..1, uniformSum (d + 3) s ≤ 1 / 6 := by
  have h : ∫ s in (0 : ℝ)..1, uniformSum (d + 3) s ≤ ∫ s in (0 : ℝ)..1, s ^ 2 / 2 :=
    intervalIntegral.integral_mono_on zero_le_one (uniformSum_basic (d + 2)).1.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => uniformSum_le_sq d hs.1 hs.2
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_div, integral_pow]
  norm_num

/-! ## The integrals of `D(g_d)` -/

theorem convexOn_D : ConvexOn ℝ (Set.Iic 1) D := by
  refine ⟨convex_Iic 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (sub_nonneg.2 (Set.mem_Iic.1 hx)))
    (Set.mem_Ici.2 (sub_nonneg.2 (Set.mem_Iic.1 hy))) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have h1 : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by linear_combination hab
  rw [h1] at h
  simp only [D]
  linarith

theorem integrable_D_uniformSum {d : ℕ} (hd : 1 ≤ d) : Integrable fun s => D (uniformSum d s) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := uniformSum_basic' hd
  have h : (fun s => D (uniformSum d s)) = (Set.Icc (0 : ℝ) d).indicator fun s => D (uniformSum d s) := by
    funext s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) d
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, h4 s hs, D_zero]
  rw [h]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    (continuous_D.comp_aestronglyMeasurable h1.aestronglyMeasurable) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (D_nonneg (h3 s))]
  exact D_le_one (h2 s) (h3 s)

theorem kappa_eq : kappa = ∫ s, D (uniformSum 3 s) := by
  rw [kappa, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
  rw [(uniformSum_basic 2).2.2.2.1 s (by push_cast; norm_num at hs ⊢; exact hs), D_zero]

/-- **Lemma 2.3 (ii)**: `∫ D(g_d) ≤ κ` for `d ≥ 3`. -/
theorem integral_D_uniformSum_le (d : ℕ) : ∫ s, D (uniformSum (d + 3) s) ≤ kappa := by
  induction d with
  | zero => exact kappa_eq.ge
  | succ d ih =>
    refine le_trans ?_ ih
    have hi := integrable_D_uniformSum (d := d + 3) (by omega)
    rw [← integral_smear hi]
    refine integral_mono (integrable_D_uniformSum (by omega)) (integrable_smear hi) fun s => ?_
    obtain ⟨h1, h2, h3, -⟩ := uniformSum_basic (d + 2)
    change D (∫ x in (0 : ℝ)..1, uniformSum (d + 3) (s - x)) ≤ ∫ x in (0 : ℝ)..1, D (uniformSum (d + 3) (s - x))
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    exact convexOn_D.map_integral_le continuous_D.continuousOn isClosed_Iic
      (Eventually.of_forall fun x => h3 _) ((h1.comp_sub_left s).integrableOn)
      ((hi.comp_sub_left s).integrableOn)

/-- `-(2 - u) log(1 - u) ≥ 2 u`, the sign of the derivative of `D(u) / u²`. -/
theorem two_mul_le_neg_log {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : 2 * u ≤ -((2 - u) * Real.log (1 - u)) := by
  have hd : ∀ x, x < 1 → HasDerivAt (fun x : ℝ => -((2 - x) * Real.log (1 - x)) - 2 * x)
      (Real.log (1 - x) + (1 - x)⁻¹ - 1) x := by
    intro x hx
    have h0 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have h3 : HasDerivAt (fun x : ℝ => 2 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 2
    refine (((h3.mul (h2.log h0)).neg).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (fun x : ℝ => -((2 - x) * Real.log (1 - x)) - 2 * x) (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (hd x hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).2).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x (interior_subset hx).2).deriv]
    have := Real.one_sub_inv_le_log_of_pos (sub_pos.2 (interior_subset hx).2)
    linarith
  have h := hmono ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  simp only [sub_zero, Real.log_one, mul_zero, neg_zero] at h
  linarith

/-- `D(u) / u²` is increasing. -/
theorem D_div_sq_mono {u w : ℝ} (h0 : 0 < u) (huw : u ≤ w) (h1 : w < 1) : D u / u ^ 2 ≤ D w / w ^ 2 := by
  have hd : ∀ x, 0 < x → x < 1 → HasDerivAt (fun x : ℝ => D x / x ^ 2)
      ((-Real.log (1 - x) * x ^ 2 - D x * (2 * x)) / (x ^ 2) ^ 2) x := by
    intro x hx0 hx
    have h0 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have h3 : HasDerivAt D (-Real.log (1 - x)) x := by
      refine ((hasDerivAt_id x).add (h2.mul (h2.log h0))).congr_deriv ?_
      field_simp
      ring
    have h4 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact h3.div h4 (by positivity)
  have hmono : MonotoneOn (fun x : ℝ => D x / x ^ 2) (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx => (hd x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1 (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    obtain ⟨hx0, hx1⟩ := interior_subset hx
    rw [(hd x hx0 hx1).deriv]
    refine div_nonneg ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left (two_mul_le_neg_log hx0.le hx1) hx0.le
    simp only [D]
    nlinarith
  exact hmono ⟨h0, huw.trans_lt h1⟩ ⟨h0.trans_le huw, h1⟩ huw

theorem D_le_of_le_three_quarters {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 3 / 4) : D u ≤ 16 / 9 * D (3 / 4) * u ^ 2 := by
  rcases h0.eq_or_lt with rfl | h
  · simp [D_zero]
  · have h2 := D_div_sq_mono h h1 (by norm_num)
    rw [div_le_iff₀ (by positivity)] at h2
    refine h2.trans (le_of_eq ?_)
    ring

theorem D_three_quarters : D (3 / 4) = 3 / 4 - Real.log 2 / 2 := by
  have h : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [D, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, h]
  ring

theorem integral_uniformSum_three_sq : ∫ s in (0 : ℝ)..3, uniformSum 3 s ^ 2 = 11 / 20 := by
  have hc : ∀ a b, IntervalIntegrable (fun s => uniformSum 3 s ^ 2) volume a b := fun a b =>
    (continuous_uniformSum_three.pow 2).intervalIntegrable _ _
  have h1 : ∫ s in (0 : ℝ)..1, uniformSum 3 s ^ 2 = 1 / 20 := by
    rw [intervalIntegral.integral_congr (g := fun s => s ^ 4 / 4) fun s hs => ?_,
      intervalIntegral.integral_div, integral_pow]
    · norm_num
    · rw [Set.uIcc_of_le zero_le_one] at hs
      simp only
      rw [uniformSum_three_left hs.1 hs.2]
      ring
  have h3 : ∫ s in (2 : ℝ)..3, uniformSum 3 s ^ 2 = 1 / 20 := by
    have h := intervalIntegral.integral_comp_sub_left (a := 2) (b := 3) (fun t : ℝ => t ^ 4 / 4) 3
    rw [intervalIntegral.integral_congr (g := fun s => (3 - s) ^ 4 / 4) fun s hs => ?_, h,
      intervalIntegral.integral_div, integral_pow]
    · norm_num
    · rw [Set.uIcc_of_le (by norm_num)] at hs
      simp only
      rw [uniformSum_three_right hs.1 hs.2]
      ring
  have h2 : ∫ s in (1 : ℝ)..2, uniformSum 3 s ^ 2 = 9 / 20 := by
    have hd : ∀ x ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt
        (fun s : ℝ => 9 / 16 * (s - 3 / 2) - (s - 3 / 2) ^ 3 / 2 + (s - 3 / 2) ^ 5 / 5)
        ((3 / 4 - (x - 3 / 2) ^ 2) ^ 2) x := by
      intro x _
      have e := (hasDerivAt_id x).sub_const (3 / 2)
      refine (((e.const_mul (9 / 16)).sub ((e.pow 3).div_const 2)).add ((e.pow 5).div_const 5)).congr_deriv ?_
      simp only [id]
      push_cast
      ring
    rw [intervalIntegral.integral_congr (g := fun s => (3 / 4 - (s - 3 / 2) ^ 2) ^ 2) fun s hs => ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · norm_num
    · rw [Set.uIcc_of_le (by norm_num)] at hs
      simp only
      rw [uniformSum_three_mid hs.1 hs.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 2) (hc 2 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hc 0 1) (hc 1 2), h1, h2, h3]
  norm_num

/-- **Lemma 2.3 (iii)**: `κ < 0.395`. -/
theorem kappa_lt : kappa < 0.395 := by
  have h1 : kappa ≤ ∫ s in (0 : ℝ)..3, 16 / 9 * D (3 / 4) * uniformSum 3 s ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_D.comp continuous_uniformSum_three).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_uniformSum_three.pow 2)).intervalIntegrable _ _)
      fun s _ => D_le_of_le_three_quarters (uniformSum_three_mem s).1 (uniformSum_three_le s)
  rw [intervalIntegral.integral_const_mul, integral_uniformSum_three_sq, D_three_quarters] at h1
  linarith [Real.log_two_gt_d9]

/-! ## The law of a sum of uniform variables -/

theorem measurable_uniformSum (d : ℕ) : Measurable (uniformSum (d + 1)) := by
  cases d with
  | zero => exact measurable_const.indicator measurableSet_Icc
  | succ d => exact (continuous_uniformSum d).measurable

theorem lintegral_uniformSum (d : ℕ) : ∀ f : ℝ → ENNReal, Measurable f →
    ∫⁻ x, f (∑ i, x i) ∂(Measure.pi fun _ : Fin (d + 1) => volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫⁻ s, f s * ENNReal.ofReal (uniformSum (d + 1) s) := by
  induction d with
  | zero =>
    intro f hf
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    have h := (measurePreserving_piUnique fun _ : Fin (0 + 1) => volume.restrict (Set.Icc (0 : ℝ) 1)).lintegral_comp
      (f := f) hf
    have e : ∀ x : Fin (0 + 1) → ℝ, f (∑ i, x i) = f (MeasurableEquiv.piUnique (fun _ => ℝ) x) := by
      intro x
      rw [Fin.sum_univ_succ]
      simp
    simp only [e]
    rw [h, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · simp [uniformSum_one, hs]
    · simp [uniformSum_one, hs]
  | succ d ih =>
    intro f hf
    have hm := measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1 + 1) => volume.restrict (Set.Icc (0 : ℝ) 1)) 0
    have e : ∀ x : Fin (d + 1 + 1) → ℝ, f (∑ i, x i) =
        (fun q : ℝ × (Fin (d + 1) → ℝ) => f (q.1 + ∑ i, q.2 i))
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x) := by
      intro x
      rw [Fin.sum_univ_succ]
      rfl
    simp only [e]
    have mf : Measurable fun q : ℝ × (Fin (d + 1) → ℝ) => f (q.1 + ∑ i, q.2 i) :=
      hf.comp (measurable_fst.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd))
    rw [hm.lintegral_comp mf, lintegral_prod _ mf.aemeasurable]
    have h1 : ∀ x : ℝ, ∫⁻ y, f (x + ∑ i, y i)
        ∂(Measure.pi fun _ : Fin (d + 1) => volume.restrict (Set.Icc (0 : ℝ) 1)) =
          ∫⁻ s, f s * ENNReal.ofReal (uniformSum (d + 1) (s - x)) := by
      intro x
      rw [ih (fun s => f (x + s)) (hf.comp (measurable_const.add measurable_id)),
        ← lintegral_sub_right_eq_self _ x]
      simp only [add_sub_cancel]
    simp only [h1]
    have mg := measurable_uniformSum d
    rw [lintegral_lintegral_swap (((hf.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (mg.comp (measurable_snd.sub measurable_fst)))).aemeasurable)]
    refine lintegral_congr fun s => ?_
    have mg' : Measurable fun x => uniformSum (d + 1) (s - x) := mg.comp (measurable_const.sub measurable_id)
    have mg'' : Measurable fun x => ENNReal.ofReal (uniformSum (d + 1) (s - x)) :=
      ENNReal.measurable_ofReal.comp mg'
    rw [lintegral_const_mul _ mg'']
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal ((uniformSum_basic d).1.comp_sub_left s).integrableOn
      (Eventually.of_forall fun x => (uniformSum_basic d).2.1 _), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    rfl

/-- For `d ≥ 1` the function `uniformSum d` is nonnegative, vanishes at every point outside `[0, d]`, and is the
density of the sum of `d` independent uniform variables on `[0, 1]`. -/
theorem uniformSum_law (d : ℕ) (hd : 1 ≤ d) :
    (∀ s, 0 ≤ uniformSum d s) ∧ (∀ s, s ∉ Set.Icc (0 : ℝ) d → uniformSum d s = 0) ∧
    Measure.map (fun x : Fin d → ℝ => ∑ i, x i)
        (Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)) =
      volume.withDensity fun s => ENNReal.ofReal (uniformSum d s) := by
  refine ⟨(uniformSum_basic' hd).2.1, (uniformSum_basic' hd).2.2.2.1, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have ms : Measurable fun x : Fin (n + 1) → ℝ => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  ext A hA
  have h := lintegral_uniformSum n (A.indicator 1) (measurable_one.indicator hA)
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) ms]
  refine h.trans (lintegral_congr fun s => ?_)
  by_cases hs : s ∈ A <;> simp [hs]

end AntimagicTrees
