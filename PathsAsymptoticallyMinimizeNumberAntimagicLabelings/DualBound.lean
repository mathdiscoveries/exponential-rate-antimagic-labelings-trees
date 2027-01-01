/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.DualConcave
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Attainment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounds for the dual variables that do not depend on the box

This is Step 2 of Lemma 2.2 of the written proof. The density `1 + (2 x - 1) (2 y - 1) / 2` is bounded below by
`1/2` and its sum density is at most `5/6`. Testing the dual functional against it bounds the integrals of `|u|`
and `|v|` by absolute constants as soon as the dual functional is nonnegative at `(u, v)`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-- The test density `F₀ = 1 + (2 x - 1) (2 y - 1) / 2` on the unit square. -/
def tilt (x y : ℝ) : ℝ := square.indicator (fun q => 1 + (2 * q.1 - 1) * (2 * q.2 - 1) / 2) (x, y)

theorem tilt_of_mem {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    tilt x y = 1 + (2 * x - 1) * (2 * y - 1) / 2 :=
  Set.indicator_of_mem (show (x, y) ∈ square from ⟨hx, hy⟩) _

theorem tilt_of_notMem {x y : ℝ} (h : ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1)) : tilt x y = 0 :=
  Set.indicator_of_notMem (fun h' : (x, y) ∈ square => h ⟨h'.1, h'.2⟩) _

theorem tilt_mem {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ tilt x y ∧ tilt x y ≤ 3 / 2 := by
  rw [tilt_of_mem hx hy]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> nlinarith [mul_nonneg h1 h3, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4),
    mul_nonneg h1 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) h3]

theorem measurable_tilt : Measurable (Function.uncurry tilt) := by
  refine Measurable.indicator ?_ measurableSet_square
  fun_prop

theorem integral_tilt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∫ y, tilt x y = 1 := by
  have h : (fun y => tilt x y) =
      (Set.Icc (0 : ℝ) 1).indicator fun y => 1 + (2 * x - 1) * (2 * y - 1) / 2 := by
    funext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, tilt_of_mem hx hy]
    · rw [Set.indicator_of_notMem hy, tilt_of_notMem fun h => hy h.2]
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∀ y : ℝ, 1 + (2 * x - 1) * (2 * y - 1) / 2 = (1 - (2 * x - 1) / 2) + (2 * x - 1) * y := fun y => by
    ring
  simp only [h1]
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem tilt_comm (x y : ℝ) : tilt x y = tilt y x := by
  by_cases h : x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1
  · rw [tilt_of_mem h.1 h.2, tilt_of_mem h.2 h.1]
    ring
  · rw [tilt_of_notMem h, tilt_of_notMem fun h' => h ⟨h'.2, h'.1⟩]

theorem tilt_reflect (x y : ℝ) : tilt (1 - x) (1 - y) = tilt x y := by
  by_cases h : x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1
  · rw [tilt_of_mem h.1 h.2, tilt_of_mem (sub_mem_Icc h.1) (sub_mem_Icc h.2)]
    ring
  · rw [tilt_of_notMem h, tilt_of_notMem fun h' => h ⟨by simpa using sub_mem_Icc h'.1,
      by simpa using sub_mem_Icc h'.2⟩]

theorem sumDensity_tilt_le_of_le_one {s : ℝ} (hs : s ≤ 1) : sumDensity tilt s ≤ 5 / 6 := by
  rcases lt_or_ge s 0 with h0 | h0
  · have h : sumDensity tilt s = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => tilt_of_notMem fun h => ?_)
      linarith [h.1.1, h.2.1]
    rw [h]
    norm_num
  · have h : (fun x => tilt x (s - x)) =
        (Set.Icc (0 : ℝ) s).indicator fun x => 1 + (2 * x - 1) * (2 * (s - x) - 1) / 2 := by
      funext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) s
      · rw [Set.indicator_of_mem hx, tilt_of_mem ⟨hx.1, hx.2.trans hs⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩]
      · rw [Set.indicator_of_notMem hx, tilt_of_notMem fun h => hx ⟨h.1.1, by linarith [h.2.1]⟩]
    rw [sumDensity, h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h0]
    have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (3 / 2 - s) * x + s * x ^ 2 - 2 * x ^ 3 / 3)
        (1 + (2 * x - 1) * (2 * (s - x) - 1) / 2) x := by
      intro x
      have h2 := ((hasDerivAt_id x).const_mul (3 / 2 - s)).add (((hasDerivAt_id x).pow 2).const_mul s)
      have h3 := h2.sub ((((hasDerivAt_id x).pow 3).const_mul 2).div_const 3)
      refine h3.congr_deriv ?_
      simp only [id]
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (by nlinarith : 0 ≤ 5 / 6 - 2 * s / 3 + s ^ 2 / 3)]

theorem sumDensity_tilt_le (s : ℝ) : sumDensity tilt s ≤ 5 / 6 := by
  rcases le_total s 1 with h | h
  · exact sumDensity_tilt_le_of_le_one h
  · have h1 := sumDensity_reflect tilt s
    simp only [tilt_reflect] at h1
    have h2 : (fun x y => tilt x y) = tilt := rfl
    rw [h2] at h1
    rw [h1]
    exact sumDensity_tilt_le_of_le_one (by linarith)

theorem admissible_tilt : Admissible tilt where
  measurable := measurable_tilt
  nonneg x y := by
    by_cases h : x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1
    · linarith [(tilt_mem h.1 h.2).1]
    · rw [tilt_of_notMem h]
  eq_zero _ _ h := tilt_of_notMem h
  fst_uniform := Eventually.of_forall fun _ hx => integral_tilt hx
  snd_uniform := Eventually.of_forall fun y hy => by
    simp only [tilt_comm _ y]
    exact integral_tilt hy
  entropy_integrable := by
    refine Measure.integrableOn_of_bounded (M := 3) volume_square_ne_top
      (measurable_tilt.mul (Real.measurable_log.comp measurable_tilt)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_square).2 (Eventually.of_forall fun q hq => ?_)
    obtain ⟨h1, h2⟩ := tilt_mem hq.1 hq.2
    have h3 : |Real.log (tilt q.1 q.2)| ≤ 1 := by
      have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < tilt q.1 q.2)
      have h5 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < tilt q.1 q.2)
      have h6 : (tilt q.1 q.2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      exact abs_le.2 ⟨by linarith, by linarith⟩
    change |tilt q.1 q.2 * Real.log (tilt q.1 q.2)| ≤ 3
    rw [abs_mul, abs_of_pos (by linarith : 0 < tilt q.1 q.2)]
    nlinarith [abs_nonneg (Real.log (tilt q.1 q.2))]
  sumDensity_le_one := Eventually.of_forall fun s => (sumDensity_tilt_le s).trans (by norm_num)

/-- `r X - e^X ≤ -|X| / 6` for `1/6 ≤ r ≤ 3/2`. -/
theorem linear_sub_exp_le {r X : ℝ} (h1 : 1 / 6 ≤ r) (h2 : r ≤ 3 / 2) : r * X - Real.exp X ≤ -(|X| / 6) := by
  rcases le_total X 0 with h | h
  · rw [abs_of_nonpos h]
    nlinarith [Real.exp_pos X]
  · rw [abs_of_nonneg h]
    have h3 := young_exp (r := 5 / 3) (by norm_num) X
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3)
    nlinarith

variable {u v : ℝ → ℝ} {M : ℝ}

/-- **Step 2 of Lemma 2.2**, the integrals of the potentials. -/
theorem integral_abs_potential_le (hu : Measurable u) (hv : Measurable v) (hM : ∀ x, |u x| ≤ M)
    (hN : ∀ x, |v x| ≤ M) (h0 : 0 ≤ dualJ u v) :
    (∫ q in square, |u q.1 + u q.2 + v (q.1 + q.2)|) + (∫ s in Set.Ioc (0 : ℝ) 2, |v s|) ≤ 18 := by
  have hf := admissible_tilt
  have h1 := hf.integral_mul_potential hu hv hM hN
  have i1 : IntegrableOn (fun q : ℝ × ℝ => tilt q.1 q.2 * (u q.1 + u q.2 + v (q.1 + q.2))) square :=
    (hf.integrable_mul (measurable_potential hu hv) (abs_potential_le hM hN)).integrableOn
  have i2 := integrableOn_exp_potential hu hv hM hN
  have i3 : IntegrableOn (fun s => sumDensity tilt s * v s) (Set.Ioc 0 2) :=
    (hf.integrable_sumDensity.mul_bdd (c := M) hv.aestronglyMeasurable (Eventually.of_forall hN)).integrableOn
  have i4 : IntegrableOn v (Set.Ioc 0 2) := integrableOn_of_bdd (volume_Ioc_ne_top _ _) hv hN
  have i5 : IntegrableOn (fun s => Real.exp (v s)) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) (Real.measurable_exp.comp hv) fun s => abs_exp_le (hN s)
  have i6 : IntegrableOn (fun q : ℝ × ℝ => |u q.1 + u q.2 + v (q.1 + q.2)|) square :=
    integrableOn_of_bdd volume_square_ne_top (measurable_potential hu hv).norm (M := 3 * M)
      fun q => by rw [abs_abs]; exact abs_potential_le hM hN q
  have i7 : IntegrableOn (fun s => |v s|) (Set.Ioc 0 2) := i4.abs
  have h2 : (∫ q in square, tilt q.1 q.2 * (u q.1 + u q.2 + v (q.1 + q.2))) -
      (∫ q in square, Real.exp (u q.1 + u q.2 + v (q.1 + q.2))) ≤
        -((∫ q in square, |u q.1 + u q.2 + v (q.1 + q.2)|) / 6) := by
    rw [← integral_sub i1 i2, ← integral_div, ← integral_neg]
    refine setIntegral_mono_on (isub i1 i2) (Integrable.neg (i6.div_const 6)) measurableSet_square fun q hq => ?_
    have h3 := tilt_mem hq.1 hq.2
    exact linear_sub_exp_le (by linarith [h3.1]) h3.2
  have h4 : (∫ s in Set.Ioc (0 : ℝ) 2, v s) - (∫ s in Set.Ioc (0 : ℝ) 2, sumDensity tilt s * v s) -
      (∫ s in Set.Ioc (0 : ℝ) 2, Real.exp (v s)) ≤ -((∫ s in Set.Ioc (0 : ℝ) 2, |v s|) / 6) := by
    rw [← integral_sub i4 i3, ← integral_sub (isub i4 i3) i5, ← integral_div, ← integral_neg]
    refine integral_mono (isub (isub i4 i3) i5) (Integrable.neg (i7.div_const 6)) fun s => ?_
    have h5 := sumDensity_tilt_le s
    have h6 := hf.sumDensity_nonneg s
    have h7 := linear_sub_exp_le (r := 1 - sumDensity tilt s) (X := v s) (by linarith) (by linarith)
    simp only
    linarith
  rw [dualJ] at h0
  linarith

/-- The integral of `|u|` is bounded by an absolute constant. -/
theorem integral_abs_u_le (hu : Measurable u) (hv : Measurable v) (hM : ∀ x, |u x| ≤ M)
    (hN : ∀ x, |v x| ≤ M) (h0 : 0 ≤ dualJ u v) :
    ∫ x in Set.Icc (0 : ℝ) 1, |u x| ≤ 54 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 := integral_abs_potential_le hu hv hM hN h0
  have h2 := integral_sum_le (g := fun s => |v s|) hv.norm (K := M) (fun s => by rw [abs_abs]; exact hN s)
    fun s => abs_nonneg _
  let σ : ℝ → ℝ := fun x => if 0 ≤ u x then 1 else -1
  have mσ : Measurable σ := Measurable.ite (measurableSet_le measurable_const hu) measurable_const measurable_const
  have bσ : ∀ x, |σ x| ≤ 1 := fun x => by simp only [σ]; split_ifs <;> simp
  have hσ : ∀ x, σ x * u x = |u x| := fun x => by
    simp only [σ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have i1 : IntegrableOn (fun q : ℝ × ℝ => u q.1 + u q.2) square :=
    integrableOn_of_bdd volume_square_ne_top ((hu.comp measurable_fst).add (hu.comp measurable_snd))
      (M := 2 * M) fun q => (abs_add_le _ _).trans (by linarith [hM q.1, hM q.2])
  have i2 : IntegrableOn (fun q : ℝ × ℝ => |u q.1 + u q.2 + v (q.1 + q.2)|) square :=
    integrableOn_of_bdd volume_square_ne_top (measurable_potential hu hv).norm (M := 3 * M)
      fun q => by rw [abs_abs]; exact abs_potential_le hM hN q
  have i3 : IntegrableOn (fun q : ℝ × ℝ => |v (q.1 + q.2)|) square :=
    integrableOn_of_bdd volume_square_ne_top (hv.comp (measurable_fst.add measurable_snd)).norm (M := M)
      fun q => by rw [abs_abs]; exact hN _
  have h3 : ∫ q in square, |u q.1 + u q.2| ≤ 36 := by
    have h4 : ∫ q in square, |u q.1 + u q.2| ≤
        ∫ q in square, (|u q.1 + u q.2 + v (q.1 + q.2)| + |v (q.1 + q.2)|) := by
      refine integral_mono i1.abs (iadd i2 i3) fun q => ?_
      have := abs_sub (u q.1 + u q.2 + v (q.1 + q.2)) (v (q.1 + q.2))
      rwa [add_sub_cancel_right] at this
    rw [integral_add i2 i3] at h4
    have h5 : 0 ≤ ∫ q in square, |u q.1 + u q.2 + v (q.1 + q.2)| := integral_nonneg fun _ => abs_nonneg _
    linarith
  have ku : IntegrableOn u (Set.Icc 0 1) := integrableOn_of_bdd (by simp) hu hM
  have k1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) := integrableOn_const (by simp)
  have pr : ∀ f g : ℝ → ℝ, ∫ q in square, f q.1 * g q.2 =
      (∫ x in Set.Icc (0 : ℝ) 1, f x) * ∫ x in Set.Icc (0 : ℝ) 1, g x := fun f g => by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul]
  have o1 : ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
  have i4 : IntegrableOn (fun q : ℝ × ℝ => u q.1 * 1) square :=
    integrableOn_of_bdd volume_square_ne_top ((hu.comp measurable_fst).mul_const 1) (M := M)
      fun q => by rw [mul_one]; exact hM _
  have i5 : IntegrableOn (fun q : ℝ × ℝ => 1 * u q.2) square :=
    integrableOn_of_bdd volume_square_ne_top ((hu.comp measurable_snd).const_mul 1) (M := M)
      fun q => by rw [one_mul]; exact hM _
  have h6 : |2 * ∫ x in Set.Icc (0 : ℝ) 1, u x| ≤ 36 := by
    have h7 : ∫ q in square, (u q.1 + u q.2) = 2 * ∫ x in Set.Icc (0 : ℝ) 1, u x := by
      have h8 := pr u fun _ => 1
      have h9 := pr (fun _ => 1) u
      have e : ∀ q : ℝ × ℝ, u q.1 + u q.2 = u q.1 * 1 + 1 * u q.2 := fun q => by ring
      simp only [e]
      rw [integral_add i4 i5, h8, h9, o1]
      ring
    rw [← h7]
    exact (abs_integral_le_integral_abs).trans h3
  have i6 : IntegrableOn (fun q : ℝ × ℝ => |u q.1| * 1) square :=
    integrableOn_of_bdd volume_square_ne_top ((hu.comp measurable_fst).norm.mul_const 1) (M := M)
      fun q => by rw [mul_one, abs_abs]; exact hM _
  have i7 : IntegrableOn (fun q : ℝ × ℝ => σ q.1 * u q.2) square :=
    integrableOn_of_bdd volume_square_ne_top ((mσ.comp measurable_fst).mul (hu.comp measurable_snd)) (M := 1 * M)
      fun q => by rw [abs_mul]; exact mul_le_mul (bσ _) (hM _) (abs_nonneg _) zero_le_one
  have h10 : (∫ x in Set.Icc (0 : ℝ) 1, |u x|) + (∫ x in Set.Icc (0 : ℝ) 1, σ x) *
      (∫ x in Set.Icc (0 : ℝ) 1, u x) ≤ 36 := by
    have h11 : ∫ q in square, (|u q.1| * 1 + σ q.1 * u q.2) ≤ ∫ q in square, |u q.1 + u q.2| := by
      refine integral_mono (iadd i6 i7) i1.abs fun q => ?_
      simp only
      rw [mul_one, ← hσ, ← mul_add]
      calc σ q.1 * (u q.1 + u q.2) ≤ |σ q.1 * (u q.1 + u q.2)| := le_abs_self _
        _ = |σ q.1| * |u q.1 + u q.2| := abs_mul _ _
        _ ≤ 1 * |u q.1 + u q.2| := mul_le_mul_of_nonneg_right (bσ _) (abs_nonneg _)
        _ = _ := one_mul _
    rw [integral_add i6 i7, pr (fun x => |u x|) fun _ => 1, pr σ u, o1, mul_one] at h11
    exact h11.trans h3
  have h12 : |∫ x in Set.Icc (0 : ℝ) 1, σ x| ≤ 1 := by
    refine (abs_integral_le_integral_abs).trans ?_
    have h14 : ∫ x in Set.Icc (0 : ℝ) 1, |σ x| ≤ ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) :=
      integral_mono (integrableOn_of_bdd (by simp) mσ bσ).abs k1 fun x => bσ x
    rwa [o1] at h14
  have h13 : |(∫ x in Set.Icc (0 : ℝ) 1, σ x) * ∫ x in Set.Icc (0 : ℝ) 1, u x| ≤ 18 := by
    rw [abs_mul]
    rw [abs_mul, abs_two] at h6
    calc _ ≤ 1 * |∫ x in Set.Icc (0 : ℝ) 1, u x| := mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
      _ ≤ 18 := by linarith
  linarith [(abs_le.1 h13).1]

/-- `∫₀¹ |v(x + y)| dy ≤ ∫₀² |v|` for `x` in `[0, 1]`. -/
theorem integral_abs_shift_le (hv : Measurable v) (hN : ∀ x, |v x| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in Set.Icc (0 : ℝ) 1, |v (x + y)| ≤ ∫ s in Set.Ioc (0 : ℝ) 2, |v s| := by
  have i1 : IntegrableOn (fun s => |v s|) (Set.Ioc 0 2) :=
    (integrableOn_of_bdd (volume_Ioc_ne_top _ _) hv hN).abs
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left (fun s => |v s|) x,
    intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_mono_set i1 (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun s hs => ⟨?_, ?_⟩)
  · linarith [hs.1, hx.1]
  · linarith [hs.2, hx.2]

end AntimagicTrees
