/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.RateBound
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SumLaws

/-!
# The cost of a load

At an integer whose type is `U` with probability `q`, a load `W` of sums costs `q D(W / q) - W log q`, which is
`costFn q W = W + (q - W) log (q - W) - q log q`. This file bounds the change of this cost when the load or the
probability changes a little, and compares sums over the integers with integrals.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-- The cost of the load `W` at an integer that has the type of a sum with probability `q`. -/
def costFn (q W : ℝ) : ℝ := W + (q - W) * Real.log (q - W) - q * Real.log q

theorem costFn_eq {q W : ℝ} (hq : 0 < q) (hW : W < q) : q * D (q⁻¹ * W) - W * Real.log q = costFn q W := by
  have h1 : 1 - q⁻¹ * W = (q - W) / q := by field_simp
  rw [D, h1, Real.log_div (by linarith) hq.ne', costFn]
  field_simp
  ring

/-- The cost in terms of `D` for the probability `1 - a`. -/
theorem costFn_one_sub (a W : ℝ) : costFn (1 - a) W = D (a + W) - D a := by
  rw [costFn, D, D, show 1 - (a + W) = 1 - a - W by ring]
  ring

/-- The cost increases with the load, with a slope at most `1 / g`. -/
theorem costFn_step {p W e g : ℝ} (hg : 0 < g) (he : 0 ≤ e) (h : W + e + g ≤ p) (hp : p - W ≤ 1) :
    costFn p W ≤ costFn p (W + e) ∧ costFn p (W + e) ≤ costFn p W + e / g := by
  obtain ⟨a, ha⟩ : ∃ a, a = p - (W + e) := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hae : p - W = a + e := by linarith
  have h1 : costFn p (W + e) - costFn p W = e + a * Real.log a - (a + e) * Real.log (a + e) := by
    rw [costFn, costFn, ← ha, hae]; ring
  constructor
  · have h2 : Real.log a ≤ Real.log (a + e) := Real.log_le_log ha0 (by linarith)
    have h3 : Real.log (a + e) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have h4 : a * Real.log (a + e) - a * Real.log a ≤ e := by
      have h5 : Real.log ((a + e) / a) ≤ (a + e) / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) ha0.ne'] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 ha0.le
      have h7 : a * ((a + e) / a - 1) = e := by field_simp; ring
      linarith
    have h5 := mul_nonpos_of_nonneg_of_nonpos he h3
    linarith
  · have h2 : -Real.log a ≤ 1 / g := by
      have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 ha0)
      rw [Real.log_inv] at h3
      have h4 : a⁻¹ ≤ 1 / g := by rw [one_div]; exact inv_anti₀ hg (by linarith)
      linarith
    have h3 : e ≤ (a + e) * (Real.log (a + e) - Real.log a) := by
      have h5 : Real.log (a / (a + e)) ≤ a / (a + e) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div ha0.ne' (by linarith)] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ a + e)
      have h7 : (a + e) * (a / (a + e) - 1) = -e := by
        have : a + e ≠ 0 := by linarith
        field_simp; ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 he
    have h5 : e * (1 / g) = e / g := by ring
    linarith

/-- A smaller probability costs a little more, in proportion to the load. -/
theorem costFn_shift {p q W g : ℝ} (hg : 0 < g) (hW : 0 ≤ W) (hqp : q ≤ p) (h : W + g ≤ q) :
    costFn q W ≤ costFn p W + 2 * (p - q) * W / g := by
  have hq : 0 < q := by linarith
  have hp : 0 < p := by linarith
  have hqW : 0 < q - W := by linarith
  have hpW : 0 < p - W := by linarith
  -- the logarithms of `(q - W) / q` and `(p - W) / p`
  have e1 : costFn q W = W + (q - W) * Real.log ((q - W) / q) - W * Real.log q := by
    rw [costFn, Real.log_div hqW.ne' hq.ne']; ring
  have e2 : costFn p W = W + (p - W) * Real.log ((p - W) / p) - W * Real.log p := by
    rw [costFn, Real.log_div hpW.ne' hp.ne']; ring
  have h1 : Real.log ((q - W) / q) ≤ Real.log ((p - W) / p) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hq hp]
    nlinarith
  have h2 : -Real.log ((p - W) / p) ≤ W / g := by
    have h3 := Real.log_le_sub_one_of_pos (show 0 < p / (p - W) by positivity)
    rw [← inv_div, Real.log_inv] at h3
    have h4 : (((p - W) / p)⁻¹) - 1 = W / (p - W) := by
      rw [inv_div]; field_simp; ring
    have h5 : W / (p - W) ≤ W / g := div_le_div_of_nonneg_left hW hg (by linarith)
    linarith
  have h3 : Real.log p - Real.log q ≤ (p - q) / g := by
    have h4 := Real.log_le_sub_one_of_pos (show 0 < p / q by positivity)
    rw [Real.log_div hp.ne' hq.ne'] at h4
    have h5 : p / q - 1 = (p - q) / q := by field_simp
    have h6 : (p - q) / q ≤ (p - q) / g := div_le_div_of_nonneg_left (by linarith) hg (by linarith)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 hqW.le
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ p - q)
  have h6 := mul_le_mul_of_nonneg_left h3 hW
  have h7 : 2 * (p - q) * W / g = (p - q) * (W / g) + W * ((p - q) / g) := by ring
  rw [e1, e2, h7]
  linarith

/-- A sum of `c i` over the integers `a ≤ i < b` is at most `m` times the integral of `f` over `[a / m, b / m]`, if
`c i ≤ f` on the interval `[i / m, (i + 1) / m]` for each of these `i`. -/
theorem sum_Ico_le_integral {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : Continuous f) (c : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hc : ∀ i, a ≤ i → i < b → ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m), c i ≤ f x) :
    ∑ i ∈ Finset.Ico a b, c i ≤ m * ∫ x in ((a : ℝ) / m)..((b : ℝ) / m), f x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := f) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) / m) hab fun j _ => hf.intervalIntegrable _ _
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hi
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (IsPotential.cell_le (m := m) i)
    (intervalIntegrable_const (c := c i)) (hf.intervalIntegrable _ _) (hc i h3 h4)
  rw [intervalIntegral.integral_const, smul_eq_mul, IsPotential.cell_length hm] at h2
  have h5 := mul_le_mul_of_nonneg_left h2 hm'.le
  rwa [← mul_assoc, mul_one_div_cancel hm'.ne', one_mul] at h5

section Load

variable {m : ℕ} (T : SimpleGraph (Fin (m + 1))) {u v : ℝ → ℝ} {M : ℝ}

theorem continuous_load (h : IsPotential u v M) : Continuous (load (prodDensity u v) T) := by
  unfold load
  refine Continuous.div_const (Continuous.add (continuous_const.mul h.continuous_sumDensity)
    (continuous_finsetSum _ fun d hd => continuous_const.mul (continuous_uniformSum' ?_))) _
  have := (Finset.mem_Icc.1 hd).1
  omega

theorem load_nonneg (h : IsPotential u v M) (s : ℝ) : 0 ≤ load (prodDensity u v) T s := by
  rw [load]
  refine div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.sumDensity_nonneg s))
    (Finset.sum_nonneg fun d hd => mul_nonneg (Nat.cast_nonneg _) ?_)) (Nat.cast_nonneg _)
  have := (Finset.mem_Icc.1 hd).1
  exact (uniformSum_basic' (by omega)).2.1 s

theorem load_eq_zero (h : IsPotential u v M) {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) (m + 2)) :
    load (prodDensity u v) T s = 0 := by
  rw [load, h.sumDensity_eq_zero, Finset.sum_eq_zero, mul_zero, add_zero, zero_div]
  · intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hd
    rw [(uniformSum_basic' (by omega)).2.2.2.1, mul_zero]
    intro h3
    have h4 : (d : ℝ) ≤ m := by exact_mod_cast h2
    exact hs ⟨h3.1, by linarith [h3.2]⟩
  · intro h3
    exact hs ⟨h3.1, by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith [h3.2]⟩

/-- The load is at most the proportion of the vertices other than leaves, times a number below one. -/
theorem load_le (h : IsPotential u v M) (hT : T.IsTree) (hm : 1 ≤ m) (s : ℝ) :
    load (prodDensity u v) T s ≤ (1 - (numDegree T 1 : ℝ) / m + 1 / m) * max (1 - Real.exp (-M)) (3 / 4) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c, hc⟩ : ∃ c, c = max (1 - Real.exp (-M)) (3 / 4) := ⟨_, rfl⟩
  have h1 : sumDensity (prodDensity u v) s ≤ c := hc ▸ (h.sumDensity_le s).trans (le_max_left _ _)
  have h2 : ∑ d ∈ Finset.Icc 3 m, (numDegree T d : ℝ) * uniformSum d s ≤ numBranch T * c := by
    have h3 : (numBranch T : ℝ) = ∑ d ∈ Finset.Icc 3 m, (numDegree T d : ℝ) := by
      exact_mod_cast (sum_numDegree_eq (T := T)).symm
    rw [h3, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by have := (Finset.mem_Icc.1 hd).1; omega⟩
    exact hc ▸ (uniformSum_le e s).trans (le_max_right _ _)
  have h4 : (numDegree T 1 : ℝ) + numDegree T 2 + numBranch T = m + 1 := by exact_mod_cast numDegree_add hT hm
  have h5 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (numDegree T 2) : (0 : ℝ) ≤ _)
  rw [load, ← hc, div_le_iff₀ hm']
  have h6 : (1 - (numDegree T 1 : ℝ) / m + 1 / m) * c * m = (m - numDegree T 1 + 1) * c := by field_simp
  rw [h6, show (m : ℝ) - numDegree T 1 + 1 = numDegree T 2 + numBranch T by linarith, add_mul]
  exact add_le_add h5 h2

theorem integrable_D_load (h : IsPotential u v M) : Integrable fun s => D (load (prodDensity u v) T s) := by
  refine (continuous_D.comp (continuous_load T h)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := Set.Icc (0 : ℝ) (m + 2)) isCompact_Icc fun s hs => ?_
  simp only [Function.comp]
  rw [load_eq_zero T h hs, D_zero]

end Load

end AntimagicTrees
