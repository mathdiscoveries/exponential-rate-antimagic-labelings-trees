/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.ProductForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The minimizer on a grid

The unit square is divided into `m²` cells, and `grid u v m i j` is the mean of the density of the minimizer over
a cell. This matrix has row and column means one. For large `m` it is close to the density on the cell. So, up to small
errors, the entropy of the matrix is at most the entropy of the minimizer, and the law of the sum of two labels has
at most the density `Tf`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology intervalIntegral

variable {u v : ℝ → ℝ} {M : ℝ}

/-- The continuous function that agrees with the density on the unit square. -/
def smoothDensity (u v : ℝ → ℝ) (x y : ℝ) : ℝ := Real.exp (u x + u y + v (x + y))

theorem smoothDensity_symm (x y : ℝ) : smoothDensity u v x y = smoothDensity u v y x := by
  rw [smoothDensity, smoothDensity, add_comm (u x), add_comm x y]

/-- `m²` times the integral over a cell. -/
def cellMean (u v : ℝ → ℝ) (m : ℕ) (i j : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * ∫ x in ((i : ℝ) / m)..((i + 1 : ℕ) : ℝ) / m, ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m,
    smoothDensity u v x y

/-- The matrix of the means over the cells. -/
def grid (u v : ℝ → ℝ) (m : ℕ) (i j : Fin m) : ℝ := cellMean u v m i j

namespace IsPotential

variable (h : IsPotential u v M)
include h

theorem continuous_smooth : Continuous (Function.uncurry (smoothDensity u v)) := by
  have h1 := h.continuous_u
  have h2 := h.continuous_v
  unfold Function.uncurry smoothDensity
  fun_prop

theorem smooth_mem (x y : ℝ) : Real.exp (-(3 * M)) ≤ smoothDensity u v x y ∧ smoothDensity u v x y ≤ Real.exp (3 * M) := by
  have h1 := abs_le.1 (h.abs_u_le x)
  have h2 := abs_le.1 (h.abs_u_le y)
  have h3 := abs_le.1 (h.abs_v_le (x + y))
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

theorem continuous_inner (a b : ℝ) : Continuous fun x => ∫ y in a..b, smoothDensity u v x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h.continuous_smooth a b

theorem integral_smooth (x : ℝ) : ∫ y in (0 : ℝ)..1, smoothDensity u v x y = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact h.row x

theorem row_sum {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : ∑ j ∈ Finset.range m, cellMean u v m i j = m := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [cellMean]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun j _ =>
    (h.continuous_inner _ _).intervalIntegrable _ _]
  have h1 : ∀ x, ∑ j ∈ Finset.range m, ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m, smoothDensity u v x y = 1 := by
    intro x
    have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := smoothDensity u v x) (μ := volume)
      (a := fun j : ℕ => (j : ℝ) / m) (n := m) fun j _ => (h.continuous_smooth.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [h2, Nat.cast_zero, zero_div, div_self hm', h.integral_smooth]
  simp only [h1]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

theorem integrable_smooth (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (smoothDensity u v)) (μ.prod ν) :=
  Integrable.of_bound h.continuous_smooth.aestronglyMeasurable (Real.exp (3 * M)) (Eventually.of_forall fun q => by
    have h1 := h.smooth_mem q.1 q.2
    rw [Function.uncurry, Real.norm_eq_abs, abs_of_pos ((Real.exp_pos _).trans_le h1.1)]
    exact h1.2)

theorem cellMean_symm {m : ℕ} (i j : ℕ) : cellMean u v m i j = cellMean u v m j i := by
  rw [cellMean, cellMean]
  congr 1
  have h1 : ∀ i : ℕ, (i : ℝ) / m ≤ ((i + 1 : ℕ) : ℝ) / m := fun i =>
    div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg m)
  simp only [intervalIntegral.integral_of_le (h1 _)]
  rw [integral_integral_swap (h.integrable_smooth _ _)]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
  exact smoothDensity_symm x y

theorem col_sum {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : ∑ i ∈ Finset.range m, cellMean u v m i j = m := by
  simp only [h.cellMean_symm _ j]
  exact h.row_sum hm j

theorem grid_row {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : ∑ j, grid u v m i j = m := by
  rw [← h.row_sum hm i, Finset.sum_range]; rfl

theorem grid_col {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : ∑ i, grid u v m i j = m := by
  rw [← h.col_sum hm j, Finset.sum_range]; rfl

omit h in
theorem cell_le {m : ℕ} (i : ℕ) : (i : ℝ) / m ≤ ((i + 1 : ℕ) : ℝ) / m :=
  div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg m)

omit h in
theorem cell_length {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : ((i + 1 : ℕ) : ℝ) / m - (i : ℝ) / m = 1 / m := by
  push_cast; field_simp; ring

omit h in
/-- An upper bound for the mean of a continuous function over a cell. -/
theorem cell_mean_le {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) {b : ℝ}
    (hb : ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m), ∀ y ∈ Set.Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m),
      H x y ≤ b) :
    (m : ℝ) ^ 2 * ∫ x in ((i : ℝ) / m)..((i + 1 : ℕ) : ℝ) / m, ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m, H x y ≤ b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m),
      ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m, H x y ≤ 1 / m * b := by
    intro x hx
    have h2 := intervalIntegral.integral_mono_on (μ := volume) (cell_le (m := m) j)
      ((hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      intervalIntegrable_const fun y hy => hb x hx y hy
    rwa [intervalIntegral.integral_const, smul_eq_mul, cell_length hm] at h2
  have h3 := intervalIntegral.integral_mono_on (μ := volume) (cell_le (m := m) i)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH _ _).intervalIntegrable _ _)
    intervalIntegrable_const h1
  rw [intervalIntegral.integral_const, smul_eq_mul, cell_length hm] at h3
  calc _ ≤ (m : ℝ) ^ 2 * (1 / m * (1 / m * b)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = b := by field_simp

omit h in
theorem le_cell_mean {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) {b : ℝ}
    (hb : ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m), ∀ y ∈ Set.Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m),
      b ≤ H x y) :
    b ≤ (m : ℝ) ^ 2 * ∫ x in ((i : ℝ) / m)..((i + 1 : ℕ) : ℝ) / m, ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m, H x y := by
  have h1 := cell_mean_le (H := fun x y => -H x y) (b := -b) hH.neg hm i j fun x hx y hy => neg_le_neg (hb x hx y hy)
  simp only [intervalIntegral.integral_neg, mul_neg] at h1
  exact neg_le_neg_iff.1 h1

theorem grid_mem {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) :
    Real.exp (-(3 * M)) ≤ cellMean u v m i j ∧ cellMean u v m i j ≤ Real.exp (3 * M) :=
  ⟨le_cell_mean h.continuous_smooth hm i j fun x _ y _ => (h.smooth_mem x y).1,
    cell_mean_le h.continuous_smooth hm i j fun x _ y _ => (h.smooth_mem x y).2⟩

omit h in
theorem cell_subset {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i < m) :
    Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m) ⊆ Set.Icc 0 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine Set.Icc_subset_Icc (by positivity) ((div_le_one hm').2 ?_)
  exact_mod_cast hi

/-- For large `m` the matrix is close to the density on every cell. -/
theorem grid_close {η : ℝ} (hη : 0 < η) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → ∀ i j : ℕ, i < m → j < m →
    ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m), ∀ y ∈ Set.Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m),
      |cellMean u v m i j - smoothDensity u v x y| ≤ η := by
  have h1 := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous
    h.continuous_smooth.continuousOn
  obtain ⟨ε, hε, h2⟩ := Metric.uniformContinuousOn_iff_le.1 h1 η hη
  refine ⟨⌈1 / ε⌉₊, fun m hm hm1 i j hi hj x hx y hy => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  have h3 : 1 / (m : ℝ) ≤ ε := by
    have h4 : 1 / ε ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hε] at h4
    rw [div_le_iff₀ hm']
    linarith
  have h4 : ∀ {a b : ℝ} {i : ℕ}, a ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m) →
      b ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m) → dist a b ≤ ε := by
    intro a b i ha hb
    have h5 := cell_length hm1 i
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h6 : ∀ x' ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m), ∀ y' ∈ Set.Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m),
      |smoothDensity u v x' y' - smoothDensity u v x y| ≤ η := by
    intro x' hx' y' hy'
    have h7 := h2 (x', y') ⟨cell_subset hm1 hi hx', cell_subset hm1 hj hy'⟩ (x, y)
      ⟨cell_subset hm1 hi hx, cell_subset hm1 hj hy⟩ (max_le (h4 hx' hx) (h4 hy' hy))
    rwa [Real.dist_eq] at h7
  rw [abs_le]
  constructor
  · have := le_cell_mean (b := smoothDensity u v x y - η) h.continuous_smooth hm1 i j fun x' hx' y' hy' => by
      linarith [(abs_le.1 (h6 x' hx' y' hy')).1]
    rw [cellMean]; linarith
  · have := cell_mean_le (b := smoothDensity u v x y + η) h.continuous_smooth hm1 i j fun x' hx' y' hy' => by
      linarith [(abs_le.1 (h6 x' hx' y' hy')).2]
    rw [cellMean]; linarith

omit h in
/-- The integrals over the cells add up. -/
theorem sum_cells {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      ∫ x in ((i : ℝ) / m)..((i + 1 : ℕ) : ℝ) / m, ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m, H x y =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, H x y := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hc := fun a b => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH a b (μ := volume)
  have h1 : ∀ x, ∑ j ∈ Finset.range m, ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m, H x y = ∫ y in (0 : ℝ)..1, H x y := by
    intro x
    have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := H x) (μ := volume)
      (a := fun j : ℕ => (j : ℝ) / m) (n := m) fun j _ => (hH.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [h2, Nat.cast_zero, zero_div, div_self hm']
  have h3 : ∀ i : ℕ, ∑ j ∈ Finset.range m,
      ∫ x in ((i : ℝ) / m)..((i + 1 : ℕ) : ℝ) / m, ∫ y in ((j : ℝ) / m)..((j + 1 : ℕ) : ℝ) / m, H x y =
      ∫ x in ((i : ℝ) / m)..((i + 1 : ℕ) : ℝ) / m, ∫ y in (0 : ℝ)..1, H x y := by
    intro i
    rw [← intervalIntegral.integral_finsetSum fun j _ => (hc _ _).intervalIntegrable _ _]
    simp only [h1]
  simp only [h3]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => ∫ y in (0 : ℝ)..1, H x y) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) / m) (n := m) fun j _ => (hc _ _).intervalIntegrable _ _
  rw [h2, Nat.cast_zero, zero_div, div_self hm']

/-- The entropy as an iterated integral. -/
theorem entropy_eq : entropy (prodDensity u v) =
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, smoothDensity u v x y * Real.log (smoothDensity u v x y) := by
  have h0 : ∀ x y, 0 < smoothDensity u v x y := fun x y => Real.exp_pos _
  have hc : Continuous (Function.uncurry fun x y => smoothDensity u v x y * Real.log (smoothDensity u v x y)) :=
    h.continuous_smooth.mul (h.continuous_smooth.log fun q => (h0 q.1 q.2).ne')
  rw [entropy, setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    (g := Function.uncurry fun x y => smoothDensity u v x y * Real.log (smoothDensity u v x y)) fun q hq => by
      simp only [Function.uncurry]
      rw [prodDensity_of_mem hq.1 hq.2]; rfl,
    Measure.volume_eq_prod, setIntegral_prod _ (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rfl

/-- For large `m` the entropy of the matrix, as a mean over its entries, is at most the entropy of the density up to an
error. -/
theorem grid_entropy {η : ℝ} (hη : 0 < η) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m →
    (∑ i : Fin m, ∑ j : Fin m, grid u v m i j * Real.log (grid u v m i j)) ≤
      (m : ℝ) ^ 2 * (entropy (prodDensity u v) + η) := by
  have h0 : ∀ x y, 0 < smoothDensity u v x y := fun x y => Real.exp_pos _
  have hc : Continuous (Function.uncurry fun x y => smoothDensity u v x y * Real.log (smoothDensity u v x y)) :=
    h.continuous_smooth.mul (h.continuous_smooth.log fun q => (h0 q.1 q.2).ne')
  have h1 := (isCompact_Icc : IsCompact (Set.Icc 0 (Real.exp (3 * M)))).uniformContinuousOn_of_continuous
    Real.continuous_mul_log.continuousOn
  obtain ⟨ε, hε, h2⟩ := Metric.uniformContinuousOn_iff_le.1 h1 η hη
  obtain ⟨m₀, hm₀⟩ := h.grid_close hε
  refine ⟨m₀, fun m hm hm1 => ?_⟩
  have h3 : ∀ i j : Fin m, grid u v m i j * Real.log (grid u v m i j) ≤ η +
      (m : ℝ) ^ 2 * ∫ x in (((i : ℕ) : ℝ) / m)..(((i : ℕ) + 1 : ℕ) : ℝ) / m,
        ∫ y in (((j : ℕ) : ℝ) / m)..(((j : ℕ) + 1 : ℕ) : ℝ) / m,
          smoothDensity u v x y * Real.log (smoothDensity u v x y) := by
    intro i j
    have h4 := le_cell_mean (H := fun x y => smoothDensity u v x y * Real.log (smoothDensity u v x y))
      (b := grid u v m i j * Real.log (grid u v m i j) - η) hc hm1 i j fun x hx y hy => by
        have h5 := hm₀ m hm hm1 i j i.2 j.2 x hx y hy
        have h6 := h.grid_mem hm1 i j
        have h7 := h.smooth_mem x y
        have h8 := h2 (cellMean u v m i j) ⟨(Real.exp_pos _).le.trans h6.1, h6.2⟩ (smoothDensity u v x y)
          ⟨(h0 x y).le, h7.2⟩ (by rw [Real.dist_eq]; exact h5)
        rw [Real.dist_eq] at h8
        have := (abs_le.1 h8).2
        rw [grid]; linarith
    linarith
  calc _ ≤ ∑ i : Fin m, ∑ j : Fin m, (η + (m : ℝ) ^ 2 * ∫ x in (((i : ℕ) : ℝ) / m)..(((i : ℕ) + 1 : ℕ) : ℝ) / m,
        ∫ y in (((j : ℕ) : ℝ) / m)..(((j : ℕ) + 1 : ℕ) : ℝ) / m,
          smoothDensity u v x y * Real.log (smoothDensity u v x y)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h3 i j
    _ = (m : ℝ) ^ 2 * η + (m : ℝ) ^ 2 * entropy (prodDensity u v) := by
        rw [h.entropy_eq, ← sum_cells hc hm1, Finset.sum_range]
        simp only [Finset.sum_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ = _ := by ring

end IsPotential

end AntimagicTrees
