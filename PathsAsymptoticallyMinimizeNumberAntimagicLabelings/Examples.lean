/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Density
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SmallTrees
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Values of the variational problem and of the rate in examples

The integral of `D`, the value `1/2` of `Φ` at the uniform density (so `γ ≤ 1/2`), the densities `g_2` and
`g_3`, the positivity of `κ`, and the rate of the path with two edges for the uniform density.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-! ## The integral of `D` -/

/-- An antiderivative of `D`, continuous also at `1`. -/
def primitiveD (u : ℝ) : ℝ := u ^ 2 / 2 + (1 - u) ^ 2 / 4 - (1 - u) * ((1 - u) * Real.log (1 - u)) / 2

theorem continuous_primitiveD : Continuous primitiveD := by
  have h : Continuous fun u : ℝ => (1 - u) * Real.log (1 - u) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  unfold primitiveD
  fun_prop

theorem hasDerivAt_primitiveD {u : ℝ} (hu : u < 1) : HasDerivAt primitiveD (D u) u := by
  have h0 : (1 : ℝ) - u ≠ 0 := (sub_pos.2 hu).ne'
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
  have h2 := h1.log h0
  have h3 := ((((hasDerivAt_id u).pow 2).div_const 2).add ((h1.pow 2).div_const 4)).sub
    ((h1.mul (h1.mul h2)).div_const 2)
  refine h3.congr_deriv ?_
  simp only [D, id, Pi.mul_apply]
  field_simp
  ring

theorem integral_D {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ u in a..b, D u = primitiveD b - primitiveD a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab continuous_primitiveD.continuousOn
    (fun _ hx => hasDerivAt_primitiveD (hx.2.trans_le hb)) (continuous_D.intervalIntegrable _ _)

theorem integral_D_zero_one : ∫ u in (0 : ℝ)..1, D u = 1 / 4 := by
  rw [integral_D zero_le_one le_rfl]
  norm_num [primitiveD]

/-! ## The uniform density -/

theorem Phi_uniform : Phi uniformDensity = 1 / 2 := by
  have h1 : ∫ s in (0 : ℝ)..1, D (sumDensity uniformDensity s) = 1 / 4 := by
    rw [← integral_D_zero_one]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [sumDensity_uniform]
    rw [min_eq_left (by linarith [hs.2]), max_eq_left hs.1]
  have h2 : ∫ s in (1 : ℝ)..2, D (sumDensity uniformDensity s) = 1 / 4 := by
    have h3 : ∫ s in (1 : ℝ)..2, D (2 - s) = ∫ u in (0 : ℝ)..1, D u := by
      rw [intervalIntegral.integral_comp_sub_left D 2]
      norm_num
    rw [← integral_D_zero_one, ← h3]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le one_le_two] at hs
    simp only [sumDensity_uniform]
    rw [min_eq_right (by linarith [hs.1]), max_eq_left (by linarith [hs.2])]
  have hc : Continuous fun s => D (sumDensity uniformDensity s) := by
    simp only [sumDensity_uniform]
    exact continuous_D.comp ((continuous_id.min (continuous_const.sub continuous_id)).max continuous_const)
  rw [Phi, entropy_uniform, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 2), h1, h2]
  norm_num

theorem gamma_le_half : gamma ≤ 1 / 2 := Phi_uniform ▸ gamma_le admissible_uniform

theorem gamma_nonneg : 0 ≤ gamma :=
  le_csInf ⟨_, uniformDensity, admissible_uniform, rfl⟩ (by
    rintro _ ⟨f, hf, rfl⟩
    exact Admissible.Phi_nonneg hf)

/-! ## The densities `g_d` -/

theorem uniformSum_one (s : ℝ) : uniformSum 1 s = Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) s := rfl

theorem uniformSum_succ (d : ℕ) (s : ℝ) :
    uniformSum (d + 2) s = ∫ x in (0 : ℝ)..1, uniformSum (d + 1) (s - x) := rfl

/-- `g_2` is the tent function, the sum density of the uniform density on the square. -/
theorem uniformSum_two (s : ℝ) : uniformSum 2 s = max (min s (2 - s)) 0 := by
  rw [← sumDensity_uniform, uniformSum_succ 0, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc, sumDensity]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [uniformDensity_eq_mul]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

theorem continuous_tent : Continuous fun s : ℝ => max (min s (2 - s)) 0 :=
  (continuous_id.min (continuous_const.sub continuous_id)).max continuous_const

theorem uniformSum_three (s : ℝ) :
    uniformSum 3 s = ∫ x in (0 : ℝ)..1, max (min (s - x) (2 - (s - x))) 0 := by
  rw [uniformSum_succ 1]
  simp only [Nat.reduceAdd, uniformSum_two]

theorem continuous_uniformSum_three : Continuous (uniformSum 3) := by
  have h : uniformSum 3 = fun s => ∫ x in (0 : ℝ)..1, max (min (s - x) (2 - (s - x))) 0 :=
    funext uniformSum_three
  rw [h]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact continuous_tent.comp (continuous_fst.sub continuous_snd)

theorem uniformSum_three_mem (s : ℝ) : 0 ≤ uniformSum 3 s ∧ uniformSum 3 s ≤ 1 := by
  rw [uniformSum_three]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun x _ => le_max_right _ _, ?_⟩
  have h : ∫ x in (0 : ℝ)..1, max (min (s - x) (2 - (s - x))) 0 ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_tent.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun x _ => max_le ?_ zero_le_one
    rcases le_total (s - x) 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  simpa using h

theorem uniformSum_three_one : uniformSum 3 1 = 1 / 2 := by
  have h : ∫ x in (0 : ℝ)..1, max (min (1 - x) (2 - (1 - x))) 0 = ∫ x in (0 : ℝ)..1, (1 - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [min_eq_left (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x : ℝ => x) 1
  rw [uniformSum_three, h, h1, integral_id]
  norm_num

theorem D_half_pos : 0 < D (1 / 2) := by
  have h : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [D, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h]
  linarith [Real.log_two_lt_d9]

theorem kappa_pos : 0 < kappa :=
  intervalIntegral.integral_pos (by norm_num) (continuous_D.comp continuous_uniformSum_three).continuousOn
    (fun s _ => D_nonneg (uniformSum_three_mem s).2)
    ⟨1, by norm_num, by simp only [uniformSum_three_one]; exact D_half_pos⟩

theorem kappa_le_three : kappa ≤ 3 := by
  have h : kappa ≤ ∫ _s in (0 : ℝ)..3, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_D.comp continuous_uniformSum_three).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
      fun s _ => D_le_one (uniformSum_three_mem s).1 (uniformSum_three_mem s).2
  simpa using h

/-! ## The rate of the path with two edges for the uniform density -/

theorem load_path2 (s : ℝ) : load uniformDensity path2 s = max (min s (2 - s)) 0 / 2 := by
  rw [load, numDegree_path2.2.1, sumDensity_uniform, Finset.Icc_eq_empty (by decide)]
  simp

theorem rate_path2 : rate uniformDensity path2 = Real.log 2 / 4 - 1 / 8 := by
  have h1 : ∀ s, min 1 (((numDegree path2 1 : ℕ) : ℝ) / (2 : ℕ) + load uniformDensity path2 s) = 1 := by
    intro s
    rw [numDegree_path2.1, load_path2]
    refine min_eq_left ?_
    have := le_max_right (min s (2 - s)) 0
    norm_num
    linarith
  have h2 : ((numDegree path2 1 : ℕ) : ℝ) / (2 : ℕ) = 1 := by
    rw [numDegree_path2.1]
    norm_num
  have h3 : ∫ s in Set.Ioi (1 : ℝ), D (load uniformDensity path2 s) =
      ∫ s in (1 : ℝ)..2, D (1 - s / 2) := by
    have h4 : ∫ s in Set.Ioi (1 : ℝ), D (load uniformDensity path2 s) =
        ∫ s in Set.Ioc (1 : ℝ) 2, D (load uniformDensity path2 s) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Set.Ioc_subset_Ioi_self fun s hs => ?_
      have h4 : 2 < s := not_le.1 fun h => hs.2 ⟨hs.1, h⟩
      rw [load_path2, min_eq_right (by linarith), max_eq_right (by linarith), zero_div, D_zero]
    rw [intervalIntegral.integral_of_le one_le_two, h4]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [load_path2]
    rw [min_eq_right (by linarith [hs.1]), max_eq_left (by linarith [hs.2])]
    congr 1
    ring
  have h5 : ∫ s in (1 : ℝ)..2, D (1 - s / 2) = 2 * (primitiveD (1 / 2) - primitiveD 0) := by
    rw [intervalIntegral.integral_comp_sub_div D two_ne_zero 1, smul_eq_mul,
      show (1 : ℝ) - 2 / 2 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      integral_D (by norm_num) (by norm_num)]
  have h6 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [rate, entropy_uniform, h3, h5]
  simp only [h1]
  rw [h2]
  simp only [sub_self, intervalIntegral.integral_zero, primitiveD]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h6]
  norm_num
  ring

end AntimagicTrees
