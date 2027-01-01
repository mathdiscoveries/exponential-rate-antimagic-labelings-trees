/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Riemann sums and factorials

The labels `1, ..., m` are placed at the points `i / m`. The written proof replaces sums over labels by
integrals with an error `o(m)`; `riemann_uniform` is this step, uniformly in a parameter `x`. The bounds for
`log n!` and `log (n choose r)` are the elementary forms of Stirling's formula used in Sections 6 and 11.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-- Riemann sums over the points `(j + 1) / m` converge to the integral, uniformly in the parameter `x`. -/
theorem riemann_uniform (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ Set.Icc (0 : ℝ) K,
      |∑ j ∈ Finset.range (K * m), g x (((j : ℝ) + 1) / m) - m * ∫ y in (0 : ℝ)..K, g x y| ≤ ε * m := by
  have hc : IsCompact (Set.Icc (0 : ℝ) K ×ˢ Set.Icc (0 : ℝ) K) := isCompact_Icc.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨δ, hδ, h⟩ := hu (ε / (K + 1)) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨m₀ + 1, Nat.succ_pos _, fun m hm x hx => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos m₀).trans_le hm
  have hmδ : 1 / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm0]
    have h1 : (m₀ : ℝ) + 1 ≤ m := by exact_mod_cast hm
    have h2 := (div_lt_iff₀ hδ).1 hm₀
    nlinarith
  have hgx : Continuous (g x) := hg.comp (Continuous.prodMk continuous_const continuous_id)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g x)
    (a := fun j : ℕ => (j : ℝ) / m) (n := K * m) fun j _ => hgx.intervalIntegrable _ _
  have he : ((K * m : ℕ) : ℝ) / m = K := by
    push_cast
    field_simp
  rw [he, Nat.cast_zero, zero_div] at hsum
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcell : ∀ j ∈ Finset.range (K * m),
      |g x (((j : ℝ) + 1) / m) - m * ∫ y in ((j : ℕ) : ℝ) / m..((j + 1 : ℕ) : ℝ) / m, g x y| ≤ ε / (K + 1) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ K * m := by exact_mod_cast Finset.mem_range.1 hj
    have hle : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := by gcongr; linarith
    have hlen : ((j : ℝ) + 1) / m - j / m = 1 / m := by ring
    have h0 : 0 ≤ (j : ℝ) / m := by positivity
    have h1 : ((j : ℝ) + 1) / m ≤ K := by
      rw [div_le_iff₀ hm0]; exact hj'
    have e : g x (((j : ℝ) + 1) / m) = m * ∫ y in ((j : ℕ) : ℝ) / m..((j + 1 : ℕ) : ℝ) / m,
        g x (((j : ℝ) + 1) / m) := by
      rw [intervalIntegral.integral_const, Nat.cast_succ, hlen, smul_eq_mul]
      field_simp
    rw [e, ← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_const) (hgx.intervalIntegrable _ _),
      abs_mul, abs_of_pos hm0]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ) / m) (b := ((j + 1 : ℕ) : ℝ) / m)
      (f := fun y => g x (((j : ℝ) + 1) / m) - g x y) (C := ε / (K + 1)) fun y hy => by
        rw [Nat.cast_succ, Set.uIoc_of_le hle] at hy
        have h3 := h (x, ((j : ℝ) + 1) / m) ⟨hx, h0.trans hle, h1⟩ (x, y)
          ⟨hx, h0.trans hy.1.le, hy.2.trans h1⟩ (by
            rw [Prod.dist_eq, dist_self, Real.dist_eq]
            refine max_le hδ.le ?_
            rw [abs_of_nonneg (by linarith [hy.2])]
            linarith [hy.1])
        rwa [Real.dist_eq] at h3
    rw [Nat.cast_succ, hlen, abs_of_pos (by positivity), Real.norm_eq_abs] at h2
    calc (m : ℝ) * _ ≤ m * (ε / (K + 1) * (1 / m)) := by
          rw [Nat.cast_succ]
          exact mul_le_mul_of_nonneg_left h2 hm0.le
      _ = ε / (K + 1) := by field_simp
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have h4 : (K : ℝ) * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- Riemann sums of one continuous function. -/
theorem riemann_one (g : ℝ → ℝ) (hg : Continuous g) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      |∑ j ∈ Finset.range (K * m), g (((j : ℝ) + 1) / m) - m * ∫ y in (0 : ℝ)..K, g y| ≤ ε * m := by
  obtain ⟨m₀, h0, h⟩ := riemann_uniform (fun _ y => g y) (hg.comp continuous_snd) K hε
  exact ⟨m₀, h0, fun m hm => h m hm 0 ⟨le_rfl, Nat.cast_nonneg _⟩⟩

/-- `log n! ≥ n log n - n`. -/
theorem log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log n.factorial := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have h1 := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
    linarith

/-- `log n! ≤ (n + 1) log (n + 1) - n`. -/
theorem log_factorial_le (n : ℕ) : Real.log n.factorial ≤ (n + 1) * Real.log (n + 1) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (0 : ℝ) < n + 1 := by positivity
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hf.ne']
    push_cast
    have h1 := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / (n + 1 + 1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : ((n : ℝ) + 1) / (n + 1 + 1) - 1 = -(1 / (n + 1 + 1)) := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : ((n : ℝ) + 1 + 1) * (1 / (n + 1 + 1)) = 1 := by field_simp
    nlinarith

/-- `log (n choose r) ≤ r log (e n / r)` for `1 ≤ r ≤ n`. -/
theorem log_choose_le (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    Real.log (n.choose r) ≤ r * Real.log (Real.exp 1 * n / r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hr.trans hrn
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have h1 : ((n.choose r : ℕ) : ℝ) ≤ (n : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r n
  have h2 : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
  have h3 := Real.log_le_log h2 h1
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow] at h3
  rw [Real.log_div (by positivity) hr'.ne', Real.log_mul (Real.exp_pos 1).ne' hn'.ne', Real.log_exp]
  linarith [log_factorial_ge r]

/-- For some `Q` the mean of `log (1 - q / Q)` over `q < Q` is at most `-1 + η`, where `-1 = ∫₀¹ log p dp`. -/
theorem exists_mean_log {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℕ, 0 < Q ∧ (∑ q : Fin Q, Real.log (((Q - q : ℕ) : ℝ) / Q)) / Q ≤ -1 + η := by
  have hlim : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by linarith))).and
    (eventually_gt_atTop ⌈1 / (η / 2)⌉₊)
  obtain ⟨Q, hQ1, hQ2⟩ := h2.exists
  have hQ0 : 0 < Q := (Nat.zero_le _).trans_lt hQ2
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
  refine ⟨Q, hQ0, ?_⟩
  have h3 : ∑ q : Fin Q, Real.log (((Q - q : ℕ) : ℝ) / Q) = Real.log Q.factorial - Q * Real.log Q := by
    have h4 : ∀ q : Fin Q, Real.log (((Q - q : ℕ) : ℝ) / Q) = Real.log ((Q - q : ℕ) : ℝ) - Real.log Q := by
      intro q
      have : (0 : ℝ) < (Q - q : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt q.isLt
      exact Real.log_div this.ne' (by positivity)
    simp only [h4]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Real.log_prod (fun i _ => by positivity),
      Fin.sum_univ_eq_sum_range (fun q => Real.log ((Q - q : ℕ) : ℝ)) Q, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    congr 2
    omega
  rw [h3, div_le_iff₀ (by positivity)]
  have h5 := log_factorial_le Q
  have h6 : Real.log ((Q : ℝ) + 1) - Real.log Q ≤ 1 / Q := by
    have h7 := Real.log_le_sub_one_of_pos (x := ((Q : ℝ) + 1) / Q) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h7
    have h8 : ((Q : ℝ) + 1) / Q - 1 = 1 / Q := by field_simp; ring
    linarith
  have h7 : (1 : ℝ) / Q ≤ η / 2 := by
    have h8 : 1 / (η / 2) < Q := (Nat.le_ceil _).trans_lt (by exact_mod_cast hQ2)
    rw [div_lt_iff₀ (by linarith)] at h8
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [div_lt_iff₀ (by positivity)] at hQ1
  have h9 : Q * (Real.log ((Q : ℝ) + 1) - Real.log Q) ≤ Q * (η / 2) :=
    mul_le_mul_of_nonneg_left (h6.trans h7) (by positivity)
  nlinarith

end AntimagicTrees
