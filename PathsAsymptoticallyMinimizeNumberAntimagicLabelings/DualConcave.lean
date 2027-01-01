/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.WeakDuality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The dual functional: the best `v` for a given `u`, and strong concavity

For a given `u` put `C(s) = ∫ a(x) a(s - x) dx` with `a = e^u` on `[0, 1]`. The dual functional is largest at
`e^v = 1 / (1 + C)`, which is formula (2.3) of the written proof. The quantitative concavity of the dual
functional (`dualJ_gap`) replaces the weak compactness argument in Step 1 of Lemma 2.2: it makes maximizing
sequences Cauchy sequences.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-! ## The function `C` -/

/-- The function `e^u` on `[0, 1]`, extended by zero. -/
def expInd (u : ℝ → ℝ) (x : ℝ) : ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun x => Real.exp (u x)) x

/-- The self-convolution `C(s) = ∫ a(x) a(s - x) dx` of `a = e^u` on `[0, 1]`. -/
def selfConv (u : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, expInd u x * expInd u (s - x)

variable {u v : ℝ → ℝ} {M N : ℝ}

theorem expInd_nonneg (u : ℝ → ℝ) (x : ℝ) : 0 ≤ expInd u x :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem expInd_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : expInd u x = Real.exp (u x) :=
  Set.indicator_of_mem hx _

theorem expInd_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) : expInd u x = 0 :=
  Set.indicator_of_notMem hx _

theorem expInd_le (hM : ∀ x, |u x| ≤ M) (x : ℝ) : expInd u x ≤ Real.exp M :=
  Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) _ |>.trans
    (Real.exp_le_exp.2 ((le_abs_self _).trans (hM x)))

theorem measurable_expInd (hu : Measurable u) : Measurable (expInd u) :=
  (Real.measurable_exp.comp hu).indicator measurableSet_Icc

theorem integrable_expInd (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) : Integrable (expInd u) := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  exact integrableOn_of_bdd (by simp) (Real.measurable_exp.comp hu) fun x => abs_exp_le (hM x)

theorem abs_expInd_le (hM : ∀ x, |u x| ≤ M) (x : ℝ) : |expInd u x| ≤ Real.exp M := by
  rw [abs_of_nonneg (expInd_nonneg u x)]
  exact expInd_le hM x

theorem integrable_conv (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (s : ℝ) :
    Integrable fun x => expInd u x * expInd u (s - x) :=
  (integrable_expInd hu hM).mul_bdd (c := Real.exp M)
    ((measurable_expInd hu).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_expInd_le hM _)

theorem selfConv_nonneg (u : ℝ → ℝ) (s : ℝ) : 0 ≤ selfConv u s :=
  integral_nonneg fun _ => mul_nonneg (expInd_nonneg _ _) (expInd_nonneg _ _)

theorem selfConv_le (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (s : ℝ) :
    selfConv u s ≤ Real.exp M * Real.exp M := by
  have h1 : ∀ x, expInd u x * expInd u (s - x) ≤
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => Real.exp M * Real.exp M) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact mul_le_mul (expInd_le hM _) (expInd_le hM _) (expInd_nonneg _ _) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hx, expInd_of_notMem hx, zero_mul]
  have h2 : Integrable ((Set.Icc (0 : ℝ) 1).indicator fun _ => Real.exp M * Real.exp M) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine (integral_mono (integrable_conv hu hM s) h2 h1).trans ?_
  rw [integral_indicator measurableSet_Icc]
  simp

theorem selfConv_eq_zero {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) 2) : selfConv u s = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have h : s - x ∉ Set.Icc (0 : ℝ) 1 := fun h => hs ⟨by linarith [h.1, hx.1], by linarith [h.2, hx.2]⟩
    simp only [expInd_of_notMem h, mul_zero, Pi.zero_apply]
  · simp only [expInd_of_notMem hx, zero_mul, Pi.zero_apply]

theorem continuous_selfConv (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) : Continuous (selfConv u) := by
  refine continuous_of_uniform_approx_of_continuous fun W hW => ?_
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.1 hW
  have hK := Real.exp_pos M
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := (integrable_expInd hu hM).exists_hasCompactSupport_integral_sub_le
    (ε := ε / (2 * Real.exp M)) (by positivity)
  obtain ⟨B, hB⟩ := hg1.exists_bound_of_continuous hg3
  have e : ∀ s, ∫ x, g x * expInd u (s - x) = ∫ x, g (s - x) * expInd u x := by
    intro s
    rw [← integral_sub_left_eq_self (fun x => g x * expInd u (s - x)) volume s]
    simp only [sub_sub_cancel]
  refine ⟨fun s => ∫ x, g x * expInd u (s - x), ?_, fun s => hεW ?_⟩
  · simp only [e]
    refine continuous_of_dominated (bound := fun x => B * |expInd u x|)
      (fun s => ((hg3.comp (continuous_const.sub continuous_id)).measurable.mul
        (measurable_expInd hu)).aestronglyMeasurable)
      (fun s => Eventually.of_forall fun x => ?_) ((integrable_expInd hu hM).abs.const_mul B)
      (Eventually.of_forall fun x => by fun_prop)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
  · have i1 := integrable_conv hu hM s
    have i2 : Integrable fun x => g x * expInd u (s - x) :=
      hg4.mul_bdd (c := Real.exp M)
        ((measurable_expInd hu).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun x => abs_expInd_le hM _)
    rw [Real.dist_eq, selfConv, ← integral_sub i1 i2]
    have i3 : Integrable fun x => ‖expInd u x - g x‖ * Real.exp M :=
      ((integrable_expInd hu hM).sub hg4).norm.mul_const _
    calc |∫ x, (expInd u x * expInd u (s - x) - g x * expInd u (s - x))|
        ≤ ∫ x, ‖expInd u x - g x‖ * Real.exp M := by
          refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs i3 fun x => ?_)
          simp only
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_expInd_le hM _) (abs_nonneg _)
      _ = (∫ x, ‖expInd u x - g x‖) * Real.exp M := integral_mul_const _ _
      _ ≤ ε / (2 * Real.exp M) * Real.exp M := mul_le_mul_of_nonneg_right hg2 hK.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith

/-- Fubini along the lines `x + y = s`. -/
theorem integral_exp_mul_sum (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) {g : ℝ → ℝ} (hg : Measurable g)
    (hN : ∀ x, |g x| ≤ N) :
    ∫ q in square, Real.exp (u q.1 + u q.2) * g (q.1 + q.2) = ∫ s in Set.Ioc (0 : ℝ) 2, selfConv u s * g s := by
  have h0 : ∀ q : ℝ × ℝ, square.indicator (fun q => Real.exp (u q.1 + u q.2) * g (q.1 + q.2)) q =
      expInd u q.1 * expInd u q.2 * g (q.1 + q.2) := by
    intro q
    by_cases h1 : q.1 ∈ Set.Icc (0 : ℝ) 1
    · by_cases h2 : q.2 ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem (show q ∈ square from ⟨h1, h2⟩), expInd_of_mem h1, expInd_of_mem h2, Real.exp_add]
      · rw [Set.indicator_of_notMem fun h => h2 h.2, expInd_of_notMem h2, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem fun h => h1 h.1, expInd_of_notMem h1, zero_mul, zero_mul]
  have hi : Integrable fun q : ℝ × ℝ => expInd u q.1 * expInd u q.2 * g (q.1 + q.2) := by
    have h1 : Integrable fun q : ℝ × ℝ => expInd u q.1 * expInd u q.2 := by
      rw [Measure.volume_eq_prod]
      exact (integrable_expInd hu hM).mul_prod (integrable_expInd hu hM)
    exact h1.mul_bdd (c := N) (hg.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun q => hN _)
  have h1 := measurePreserving_line.integrable_comp_of_integrable hi
  rw [← integral_indicator measurableSet_square]
  simp only [h0]
  have e1 : ∫ s in Set.Ioc (0 : ℝ) 2, selfConv u s * g s = ∫ s in Set.Icc (0 : ℝ) 2, selfConv u s * g s :=
    (integral_Icc_eq_integral_Ioc).symm
  rw [e1, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by rw [selfConv_eq_zero hs, zero_mul],
    ← measurePreserving_line.integral_comp measurableEmbedding_line, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at h1
  simp only [Function.comp_def] at h1
  rw [integral_prod _ h1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [add_sub_cancel]
  rw [integral_mul_const, selfConv]

/-! ## The best `v` -/

/-- The best `v` for a given `u`, formula (2.3): `e^v = 1 / (1 + C)`. -/
def optV (u : ℝ → ℝ) (s : ℝ) : ℝ := -Real.log (1 + selfConv u s)

theorem one_add_selfConv_pos (u : ℝ → ℝ) (s : ℝ) : 0 < 1 + selfConv u s := by
  linarith [selfConv_nonneg u s]

theorem exp_optV (u : ℝ → ℝ) (s : ℝ) : Real.exp (optV u s) = (1 + selfConv u s)⁻¹ := by
  rw [optV, Real.exp_neg, Real.exp_log (one_add_selfConv_pos u s)]

theorem optV_nonpos (u : ℝ → ℝ) (s : ℝ) : optV u s ≤ 0 :=
  neg_nonpos.2 (Real.log_nonneg (by linarith [selfConv_nonneg u s]))

theorem abs_optV_le (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (s : ℝ) :
    |optV u s| ≤ Real.exp M * Real.exp M := by
  rw [optV, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith [selfConv_nonneg u s]))]
  refine (Real.log_le_sub_one_of_pos (one_add_selfConv_pos u s)).trans ?_
  linarith [selfConv_le hu hM s]

theorem continuous_optV (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) : Continuous (optV u) :=
  ((continuous_const.add (continuous_selfConv hu hM)).log fun s => (one_add_selfConv_pos u s).ne').neg

/-- The dual functional with the two exponential terms collected at each `s`. -/
theorem dualJ_eq (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (hv : Measurable v) (hN : ∀ x, |v x| ≤ N) :
    dualJ u v = 3 + 2 * (∫ x in Set.Icc (0 : ℝ) 1, u x) +
      ∫ s in Set.Ioc (0 : ℝ) 2, (v s - (1 + selfConv u s) * Real.exp (v s)) := by
  have h1 := integral_exp_mul_sum hu hM (Real.measurable_exp.comp hv) (N := Real.exp N) fun s => abs_exp_le (hN s)
  simp only [Function.comp_apply] at h1
  have h2 : ∫ q in square, Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) =
      ∫ q in square, Real.exp (u q.1 + u q.2) * Real.exp (v (q.1 + q.2)) := by
    simp only [Real.exp_add]
  have i1 : IntegrableOn v (Set.Ioc 0 2) := integrableOn_of_bdd (volume_Ioc_ne_top _ _) hv hN
  have i2 : IntegrableOn (fun s => Real.exp (v s)) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) (Real.measurable_exp.comp hv) fun s => abs_exp_le (hN s)
  have i3 : IntegrableOn (fun s => selfConv u s * Real.exp (v s)) (Set.Ioc 0 2) := by
    refine Integrable.bdd_mul (c := Real.exp M * Real.exp M) i2
      (continuous_selfConv hu hM).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (selfConv_nonneg u s)]
    exact selfConv_le hu hM s
  have e : ∀ s, v s - (1 + selfConv u s) * Real.exp (v s) =
      v s - Real.exp (v s) - selfConv u s * Real.exp (v s) := fun s => by ring
  simp only [e]
  rw [dualJ, h2, h1, integral_sub (isub i1 i2) i3, integral_sub i1 i2]
  ring

theorem le_optV {c : ℝ} (hc : 0 < c) (X : ℝ) : X - c * Real.exp X ≤ -Real.log c - 1 := by
  have h := Real.add_one_le_exp (X + Real.log c)
  rw [Real.exp_add, Real.exp_log hc] at h
  linarith

theorem integrableOn_dual_term (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (hv : Measurable v)
    (hN : ∀ x, |v x| ≤ N) :
    IntegrableOn (fun s => v s - (1 + selfConv u s) * Real.exp (v s)) (Set.Ioc 0 2) := by
  have i1 : IntegrableOn v (Set.Ioc 0 2) := integrableOn_of_bdd (volume_Ioc_ne_top _ _) hv hN
  have i2 : IntegrableOn (fun s => Real.exp (v s)) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) (Real.measurable_exp.comp hv) fun s => abs_exp_le (hN s)
  refine isub i1 (Integrable.bdd_mul (c := 1 + Real.exp M * Real.exp M) i2
    (continuous_const.add (continuous_selfConv hu hM)).aestronglyMeasurable (Eventually.of_forall fun s => ?_))
  rw [Real.norm_of_nonneg (one_add_selfConv_pos u s).le]
  linarith [selfConv_le hu hM s]

/-- The value of the dual functional at the best `v`. -/
theorem dualJ_optV (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) :
    dualJ u (optV u) = 1 + 2 * (∫ x in Set.Icc (0 : ℝ) 1, u x) + ∫ s in Set.Ioc (0 : ℝ) 2, optV u s := by
  have hv := (continuous_optV hu hM).measurable
  rw [dualJ_eq hu hM hv (abs_optV_le hu hM)]
  have e : ∀ s, optV u s - (1 + selfConv u s) * Real.exp (optV u s) = optV u s - 1 := fun s => by
    rw [exp_optV, mul_inv_cancel₀ (one_add_selfConv_pos u s).ne']
  simp only [e]
  have i1 : IntegrableOn (optV u) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) hv (abs_optV_le hu hM)
  rw [integral_sub i1 (integrableOn_const (by simp))]
  have h3 : ∫ _ in Set.Ioc (0 : ℝ) 2, (1 : ℝ) = 2 := by simp
  rw [h3]
  ring

theorem dualJ_le_optV (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (hv : Measurable v) (hN : ∀ x, |v x| ≤ N) :
    dualJ u v ≤ dualJ u (optV u) := by
  have hv' := (continuous_optV hu hM).measurable
  rw [dualJ_eq hu hM hv hN, dualJ_eq hu hM hv' (abs_optV_le hu hM)]
  refine (add_le_add_iff_left _).2 (integral_mono (integrableOn_dual_term hu hM hv hN)
    (integrableOn_dual_term hu hM hv' (abs_optV_le hu hM)) fun s => ?_)
  simp only
  rw [exp_optV, mul_inv_cancel₀ (one_add_selfConv_pos u s).ne', optV]
  exact le_optV (one_add_selfConv_pos u s) _

/-! ## Strong concavity -/

theorem sq_le_exp_gap {X Y K : ℝ} (hX : |X| ≤ K) (hY : |Y| ≤ K) :
    Real.exp (-K) * (X - Y) ^ 2 / 4 ≤ Real.exp X + Real.exp Y - 2 * Real.exp ((X + Y) / 2) := by
  have h1 : ((X - Y) / 4) ^ 2 ≤ Real.sinh ((X - Y) / 4) ^ 2 := by
    refine sq_le_sq.2 ?_
    rcases le_total 0 ((X - Y) / 4) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h)]
      exact Real.self_le_sinh_iff.2 h
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h)]
      exact neg_le_neg (Real.sinh_le_self_iff.2 h)
  have h2 : Real.exp X + Real.exp Y - 2 * Real.exp ((X + Y) / 2) =
      Real.exp ((X + Y) / 2) * (4 * Real.sinh ((X - Y) / 4) ^ 2) := by
    have e1 : Real.exp X = Real.exp ((X + Y) / 2) * (Real.exp ((X - Y) / 4) * Real.exp ((X - Y) / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp Y = Real.exp ((X + Y) / 2) * (Real.exp (-((X - Y) / 4)) * Real.exp (-((X - Y) / 4))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have e3 : Real.exp ((X - Y) / 4) * Real.exp (-((X - Y) / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq]
    nth_rewrite 1 [e1]
    nth_rewrite 1 [e2]
    linear_combination (2 * Real.exp ((X + Y) / 2)) * e3
  have h3 : Real.exp (-K) ≤ Real.exp ((X + Y) / 2) :=
    Real.exp_le_exp.2 (by linarith [(abs_le.1 hX).1, (abs_le.1 hY).1])
  rw [h2]
  calc Real.exp (-K) * (X - Y) ^ 2 / 4 = Real.exp (-K) * (4 * ((X - Y) / 4) ^ 2) := by ring
    _ ≤ Real.exp ((X + Y) / 2) * (4 * Real.sinh ((X - Y) / 4) ^ 2) :=
        mul_le_mul h3 (by linarith) (by positivity) (Real.exp_pos _).le

/-- `∫∫ (φ(x) + φ(y))² ≥ 2 ∫ φ²` on the unit square. -/
theorem integral_sq_add_ge {φ : ℝ → ℝ} (hφ : Measurable φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K) :
    2 * ∫ x in Set.Icc (0 : ℝ) 1, φ x ^ 2 ≤ ∫ q in square, (φ q.1 + φ q.2) ^ 2 := by
  have h1 := admissible_uniform.integral_mul_fst (hφ.pow_const 2) (M := K ^ 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  have h2 := admissible_uniform.integral_mul_snd (hφ.pow_const 2) (M := K ^ 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  rw [← admissible_uniform.setIntegral_square, setIntegral_congr_fun (g := fun q : ℝ × ℝ => φ q.1 ^ 2)
    measurableSet_square fun q hq => by simp [uniformDensity_of_mem hq]] at h1
  rw [← admissible_uniform.setIntegral_square (g := fun q => φ q.2 ^ 2),
    setIntegral_congr_fun (g := fun q : ℝ × ℝ => φ q.2 ^ 2)
    measurableSet_square fun q hq => by simp [uniformDensity_of_mem hq]] at h2
  have h3 : ∫ q in square, φ q.1 * φ q.2 = (∫ x in Set.Icc (0 : ℝ) 1, φ x) ^ 2 := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul, sq]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have i1 : IntegrableOn (fun q : ℝ × ℝ => φ q.1 ^ 2) square :=
    integrableOn_of_bdd volume_square_ne_top ((hφ.comp measurable_fst).pow_const 2) (M := K ^ 2) fun q => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
  have i2 : IntegrableOn (fun q : ℝ × ℝ => φ q.2 ^ 2) square :=
    integrableOn_of_bdd volume_square_ne_top ((hφ.comp measurable_snd).pow_const 2) (M := K ^ 2) fun q => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
  have i3 : IntegrableOn (fun q : ℝ × ℝ => φ q.1 * φ q.2) square :=
    integrableOn_of_bdd volume_square_ne_top ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd))
      (M := K * K) fun q => by
      rw [abs_mul]; exact mul_le_mul (hK _) (hK _) (abs_nonneg _) hK0
  have e : ∀ q : ℝ × ℝ, (φ q.1 + φ q.2) ^ 2 = φ q.1 ^ 2 + φ q.2 ^ 2 + 2 * (φ q.1 * φ q.2) := fun q => by ring
  simp only [e]
  rw [integral_add (iadd i1 i2) (Integrable.const_mul i3 2), integral_add i1 i2, integral_const_mul, h1, h2, h3]
  linarith [sq_nonneg (∫ x in Set.Icc (0 : ℝ) 1, φ x)]

/-- `∫∫ g(x + y) ≤ ∫₀² g` on the unit square, for bounded measurable `g ≥ 0`. In `dualJ_gap` it is used with `g = ψ²`. -/
theorem integral_sum_le {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ x, |g x| ≤ K) (h0 : ∀ x, 0 ≤ g x) :
    ∫ q in square, g (q.1 + q.2) ≤ ∫ s in Set.Ioc (0 : ℝ) 2, g s := by
  have h1 := admissible_uniform.integral_mul_sum hg hK
  rw [← admissible_uniform.setIntegral_square (g := fun q => g (q.1 + q.2)),
    setIntegral_congr_fun (g := fun q : ℝ × ℝ => g (q.1 + q.2))
    measurableSet_square fun q hq => by simp [uniformDensity_of_mem hq]] at h1
  rw [h1]
  have i1 : IntegrableOn g (Set.Ioc 0 2) := integrableOn_of_bdd (volume_Ioc_ne_top _ _) hg hK
  refine integral_mono_ae ((admissible_uniform.integrable_sumDensity.mul_bdd (c := K)
    hg.aestronglyMeasurable (Eventually.of_forall hK)).integrableOn) i1 (ae_restrict_of_ae ?_)
  filter_upwards [admissible_uniform.sumDensity_le_one] with s hs
  exact mul_le_of_le_one_left (h0 s) hs

/-- Quantitative concavity of the dual functional. -/
theorem dualJ_gap {u₁ u₂ v₁ v₂ : ℝ → ℝ} (hu₁ : Measurable u₁) (hu₂ : Measurable u₂) (hv₁ : Measurable v₁)
    (hv₂ : Measurable v₂) (h1 : ∀ x, |u₁ x| ≤ M) (h2 : ∀ x, |u₂ x| ≤ M) (h3 : ∀ x, |v₁ x| ≤ M)
    (h4 : ∀ x, |v₂ x| ≤ M) :
    Real.exp (-(3 * M)) / 4 * ∫ x in Set.Icc (0 : ℝ) 1, (u₁ x - u₂ x) ^ 2 ≤
      2 * dualJ (fun x => (u₁ x + u₂ x) / 2) (fun x => (v₁ x + v₂ x) / 2) - dualJ u₁ v₁ - dualJ u₂ v₂ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (h1 0)
  set c := Real.exp (-(3 * M)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  let L₁ : ℝ × ℝ → ℝ := fun q => u₁ q.1 + u₁ q.2 + v₁ (q.1 + q.2)
  let L₂ : ℝ × ℝ → ℝ := fun q => u₂ q.1 + u₂ q.2 + v₂ (q.1 + q.2)
  have mL₁ : Measurable L₁ := measurable_potential hu₁ hv₁
  have mL₂ : Measurable L₂ := measurable_potential hu₂ hv₂
  have bL₁ : ∀ q, |L₁ q| ≤ 3 * M := abs_potential_le h1 h3
  have bL₂ : ∀ q, |L₂ q| ≤ 3 * M := abs_potential_le h2 h4
  have hv₁' : ∀ s, |v₁ s| ≤ 3 * M := fun s => (h3 s).trans (by linarith)
  have hv₂' : ∀ s, |v₂ s| ≤ 3 * M := fun s => (h4 s).trans (by linarith)
  have hmid : ∀ {X Y K : ℝ}, |X| ≤ K → |Y| ≤ K → |(X + Y) / 2| ≤ K := fun {X Y K} hX hY => by
    rw [abs_le] at *
    constructor <;> linarith
  have hsub : ∀ {X Y K : ℝ}, |X| ≤ K → |Y| ≤ K → |(X - Y) ^ 2| ≤ (2 * K) ^ 2 := fun {X Y K} hX hY => by
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le] at *
    constructor <;> linarith
  -- the terms with `v`
  have i1 : IntegrableOn (fun s => Real.exp (v₁ s)) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) (Real.measurable_exp.comp hv₁) fun s => abs_exp_le (h3 s)
  have i2 : IntegrableOn (fun s => Real.exp (v₂ s)) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) (Real.measurable_exp.comp hv₂) fun s => abs_exp_le (h4 s)
  have i3 : IntegrableOn (fun s => Real.exp ((v₁ s + v₂ s) / 2)) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) (Real.measurable_exp.comp ((hv₁.add hv₂).div_const 2))
      fun s => abs_exp_le (hmid (h3 s) (h4 s))
  have i4 : IntegrableOn (fun s => (v₁ s - v₂ s) ^ 2) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) ((hv₁.sub hv₂).pow_const 2) fun s => hsub (h3 s) (h4 s)
  have g1 : c / 4 * ∫ s in Set.Ioc (0 : ℝ) 2, (v₁ s - v₂ s) ^ 2 ≤
      (∫ s in Set.Ioc (0 : ℝ) 2, Real.exp (v₁ s)) + (∫ s in Set.Ioc (0 : ℝ) 2, Real.exp (v₂ s)) -
        2 * ∫ s in Set.Ioc (0 : ℝ) 2, Real.exp ((v₁ s + v₂ s) / 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2,
      ← integral_sub (iadd i1 i2) (Integrable.const_mul i3 2)]
    refine integral_mono (Integrable.const_mul i4 _) (isub (iadd i1 i2) (Integrable.const_mul i3 2)) fun s => ?_
    have := sq_le_exp_gap (hv₁' s) (hv₂' s)
    simp only
    linarith
  -- the terms on the square
  have j1 : IntegrableOn (fun q => Real.exp (L₁ q)) square :=
    integrableOn_of_bdd volume_square_ne_top (Real.measurable_exp.comp mL₁) fun s => abs_exp_le (bL₁ s)
  have j2 : IntegrableOn (fun q => Real.exp (L₂ q)) square :=
    integrableOn_of_bdd volume_square_ne_top (Real.measurable_exp.comp mL₂) fun s => abs_exp_le (bL₂ s)
  have j3 : IntegrableOn (fun q => Real.exp ((L₁ q + L₂ q) / 2)) square :=
    integrableOn_of_bdd volume_square_ne_top (Real.measurable_exp.comp ((mL₁.add mL₂).div_const 2))
      fun s => abs_exp_le (hmid (bL₁ s) (bL₂ s))
  have j4 : IntegrableOn (fun q => (L₁ q - L₂ q) ^ 2) square :=
    integrableOn_of_bdd volume_square_ne_top ((mL₁.sub mL₂).pow_const 2) fun s => hsub (bL₁ s) (bL₂ s)
  have g2 : c / 4 * ∫ q in square, (L₁ q - L₂ q) ^ 2 ≤
      (∫ q in square, Real.exp (L₁ q)) + (∫ q in square, Real.exp (L₂ q)) -
        2 * ∫ q in square, Real.exp ((L₁ q + L₂ q) / 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2,
      ← integral_sub (iadd j1 j2) (Integrable.const_mul j3 2)]
    refine integral_mono (Integrable.const_mul j4 _) (isub (iadd j1 j2) (Integrable.const_mul j3 2)) fun s => ?_
    have := sq_le_exp_gap (bL₁ s) (bL₂ s)
    simp only
    linarith
  -- from `L` and `v` back to `u`
  have g3 := integral_sum_le (g := fun s => (v₁ s - v₂ s) ^ 2) ((hv₁.sub hv₂).pow_const 2)
    (fun s => hsub (h3 s) (h4 s)) fun s => sq_nonneg _
  have g4 := integral_sq_add_ge (φ := fun x => u₁ x - u₂ x) (hu₁.sub hu₂) (K := 2 * M) fun x => by
    have a1 := abs_le.1 (h1 x)
    have a2 := abs_le.1 (h2 x)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have j5 : IntegrableOn (fun q : ℝ × ℝ => (v₁ (q.1 + q.2) - v₂ (q.1 + q.2)) ^ 2) square :=
    integrableOn_of_bdd volume_square_ne_top
      (((hv₁.sub hv₂).comp (measurable_fst.add measurable_snd)).pow_const 2) fun s => hsub (h3 _) (h4 _)
  have g5 : ∫ q in square, (u₁ q.1 - u₂ q.1 + (u₁ q.2 - u₂ q.2)) ^ 2 ≤
      2 * (∫ q in square, (L₁ q - L₂ q) ^ 2) + 2 * ∫ q in square, (v₁ (q.1 + q.2) - v₂ (q.1 + q.2)) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (Integrable.const_mul j4 2) (Integrable.const_mul j5 2)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun q => sq_nonneg _)
      (iadd (Integrable.const_mul j4 2) (Integrable.const_mul j5 2)) (Eventually.of_forall fun q => ?_)
    simp only [L₁, L₂]
    nlinarith [sq_nonneg (u₁ q.1 + u₁ q.2 + v₁ (q.1 + q.2) - (u₂ q.1 + u₂ q.2 + v₂ (q.1 + q.2)) +
      (v₁ (q.1 + q.2) - v₂ (q.1 + q.2)))]
  -- the linear terms cancel
  have k1 : IntegrableOn u₁ (Set.Icc 0 1) := integrableOn_of_bdd (by simp) hu₁ h1
  have k2 : IntegrableOn u₂ (Set.Icc 0 1) := integrableOn_of_bdd (by simp) hu₂ h2
  have k3 : IntegrableOn v₁ (Set.Ioc 0 2) := integrableOn_of_bdd (by simp) hv₁ h3
  have k4 : IntegrableOn v₂ (Set.Ioc 0 2) := integrableOn_of_bdd (by simp) hv₂ h4
  have e1 : ∫ x in Set.Icc (0 : ℝ) 1, (u₁ x + u₂ x) / 2 =
      ((∫ x in Set.Icc (0 : ℝ) 1, u₁ x) + ∫ x in Set.Icc (0 : ℝ) 1, u₂ x) / 2 := by
    rw [integral_div, integral_add k1 k2]
  have e2 : ∫ x in Set.Ioc (0 : ℝ) 2, (v₁ x + v₂ x) / 2 =
      ((∫ x in Set.Ioc (0 : ℝ) 2, v₁ x) + ∫ x in Set.Ioc (0 : ℝ) 2, v₂ x) / 2 := by
    rw [integral_div, integral_add k3 k4]
  have e3 : ∀ q : ℝ × ℝ, (u₁ q.1 + u₂ q.1) / 2 + (u₁ q.2 + u₂ q.2) / 2 +
      (v₁ (q.1 + q.2) + v₂ (q.1 + q.2)) / 2 = (L₁ q + L₂ q) / 2 := fun q => by simp only [L₁, L₂]; ring
  simp only [dualJ, e1, e2, e3]
  change _ ≤ 2 * (3 + 2 * _ + _ - _ - ∫ q in square, Real.exp ((L₁ q + L₂ q) / 2)) -
    (3 + 2 * _ + _ - _ - ∫ q in square, Real.exp (L₁ q)) - (3 + 2 * _ + _ - _ - ∫ q in square, Real.exp (L₂ q))
  have g6 : c / 4 * ∫ x in Set.Icc (0 : ℝ) 1, (u₁ x - u₂ x) ^ 2 ≤
      c / 4 * (∫ q in square, (L₁ q - L₂ q) ^ 2) + c / 4 * ∫ s in Set.Ioc (0 : ℝ) 2, (v₁ s - v₂ s) ^ 2 := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  linarith

end AntimagicTrees
