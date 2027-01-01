/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.UniformSums
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.DualConcave
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Attainment

/-!
# The bounds for the constants

Lemma 2.3 of the written proof. The lower bound for `γ` is weak duality with a constant `u = (log 3) / 2` and the
best `v` for it, `v = -log(1 + 3 g_2)`. The upper bound is the value at the uniform density.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

theorem selfConv_const (c s : ℝ) :
    selfConv (fun _ => c) s = Real.exp (2 * c) * max (min s (2 - s)) 0 := by
  rw [← sumDensity_uniform, selfConv, sumDensity, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [uniformDensity_eq_mul]
  by_cases h1 : x ∈ Set.Icc (0 : ℝ) 1
  · by_cases h2 : s - x ∈ Set.Icc (0 : ℝ) 1
    · rw [expInd_of_mem h1, expInd_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem h2, ← Real.exp_add]
      rw [mul_one, mul_one, two_mul]
    · rw [expInd_of_notMem h2, Set.indicator_of_notMem h2]
      ring
  · rw [expInd_of_notMem h1, Set.indicator_of_notMem h1]
    ring

theorem integral_log_one_add : ∫ s in (0 : ℝ)..1, Real.log (1 + 3 * s) = 4 / 3 * Real.log 4 - 1 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => (1 + 3 * s) * Real.log (1 + 3 * s) / 3 - s) (Real.log (1 + 3 * x)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h0 : (1 : ℝ) + 3 * x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + 3 * x) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).const_add 1
    refine (((h1.mul (h1.log h0)).div_const 3).sub (hasDerivAt_id x)).congr_deriv ?_
    field_simp
    ring
  have hc : ContinuousOn (fun s : ℝ => Real.log (1 + 3 * s)) (Set.uIcc 0 1) := by
    refine ContinuousOn.log (by fun_prop) fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num
  ring

theorem gamma_gt : 0.4018 < gamma := by
  obtain ⟨f, hf, hfg⟩ := exists_admissible_Phi_eq
  set c := Real.log 3 / 2 with hc
  have hM : ∀ _ : ℝ, |c| ≤ |c| := fun _ => le_rfl
  have h1 := dualJ_optV (u := fun _ => c) measurable_const hM
  have hK : ∀ _ : ℝ, |c| ≤ max |c| (Real.exp |c| * Real.exp |c|) := fun _ => le_max_left _ _
  have h2 : dualJ (fun _ => c) (optV fun _ => c) ≤ gamma := by
    rw [← hfg]
    exact dualJ_le_Phi hf measurable_const (continuous_optV measurable_const hM).measurable hK
      fun s => (abs_optV_le measurable_const hM s).trans (le_max_right _ _)
  have h3 : ∀ s, optV (fun _ => c) s = -Real.log (1 + 3 * max (min s (2 - s)) 0) := by
    intro s
    rw [optV, selfConv_const, hc, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by norm_num)]
  have hcont : Continuous fun s : ℝ => Real.log (1 + 3 * max (min s (2 - s)) 0) :=
    (continuous_const.add (continuous_const.mul continuous_tent)).log fun s => by
      have h0 : 0 ≤ max (min s (2 - s)) (0 : ℝ) := le_max_right _ _
      exact (by linarith : (0 : ℝ) < 1 + 3 * max (min s (2 - s)) 0).ne'
  have h4 : ∫ s in Set.Ioc (0 : ℝ) 2, optV (fun _ => c) s = -(2 * (4 / 3 * Real.log 4 - 1)) := by
    simp only [h3]
    rw [integral_neg, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 1)
        (hcont.intervalIntegrable 1 2), ← integral_log_one_add]
    have h5 : ∫ s in (0 : ℝ)..1, Real.log (1 + 3 * max (min s (2 - s)) 0) =
        ∫ s in (0 : ℝ)..1, Real.log (1 + 3 * s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [min_eq_left (by linarith [hs.2]), max_eq_left hs.1]
    have h6 : ∫ s in (1 : ℝ)..2, Real.log (1 + 3 * max (min s (2 - s)) 0) =
        ∫ s in (0 : ℝ)..1, Real.log (1 + 3 * s) := by
      have h7 := intervalIntegral.integral_comp_sub_left (a := 1) (b := 2) (fun s : ℝ => Real.log (1 + 3 * s)) 2
      rw [intervalIntegral.integral_congr (g := fun s => Real.log (1 + 3 * (2 - s))) fun s hs => ?_, h7]
      · norm_num
      · rw [Set.uIcc_of_le one_le_two] at hs
        rw [min_eq_right (by linarith [hs.1]), max_eq_left (by linarith [hs.2])]
    rw [h5, h6]
    ring
  have h5 : ∫ _ in Set.Icc (0 : ℝ) 1, c = c := by simp
  have h6 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h4, h5, h6] at h1
  have h7 := Real.log_two_lt_d9
  have h8 := Real.log_three_gt_d9
  norm_num at h7 h8 ⊢
  linarith

/-- **The constants.** `0.4018 < γ ≤ 1/2` and `κ < 0.395`. -/
theorem constants_bounds : 0.4018 < gamma ∧ gamma ≤ 1 / 2 ∧ kappa < 0.395 :=
  ⟨gamma_gt, gamma_le_half, kappa_lt⟩

theorem kappa_lt_gamma : kappa < gamma := by
  have h1 := gamma_gt
  have h2 := kappa_lt
  norm_num at h1 h2
  linarith

end AntimagicTrees
