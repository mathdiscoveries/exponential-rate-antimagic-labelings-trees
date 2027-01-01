/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Density
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak duality (Lemma 2.1 of the written proof)

For bounded measurable `u` and `v` the number
`3 + 2 ∫₀¹ u + ∫₀² v - ∫₀² e^v - ∫∫ e^(u(x) + u(y) + v(x + y))` is a lower bound for `Φ` on the admissible
densities. It is attained if the density is `e^(u(x) + u(y) + v(x + y))` and `1 - Tf = e^v`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-- `Integrable.add` for a sum written with a bound variable. -/
theorem iadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg

/-- `Integrable.sub` for a difference written with a bound variable. -/
theorem isub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg

/-- Young's inequality `r X + r - e^X ≤ r log r`. -/
theorem young_exp {r : ℝ} (hr : 0 ≤ r) (X : ℝ) : r * X + r - Real.exp X ≤ r * Real.log r := by
  rcases hr.eq_or_lt with rfl | h
  · simpa using (Real.exp_pos X).le
  · have h1 := Real.add_one_le_exp (X - Real.log r)
    rw [Real.exp_sub, Real.exp_log h] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hr
    rw [mul_div_cancel₀ _ h.ne'] at h2
    linarith

namespace Admissible

variable {f : ℝ → ℝ → ℝ}

theorem sumDensity_eq_zero (hf : Admissible f) {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) 2) :
    sumDensity f s = 0 := by
  rw [sumDensity]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => hf.eq_zero _ _ fun h => hs ?_)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨by linarith, by linarith⟩

theorem integrable_mul (hf : Admissible f) {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M) :
    Integrable fun q : ℝ × ℝ => f q.1 q.2 * g q :=
  hf.integrable.mul_bdd (c := M) hg.aestronglyMeasurable (Eventually.of_forall hM)

theorem integral_mul_fst (hf : Admissible f) {u : ℝ → ℝ} (hu : Measurable u) {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    ∫ q : ℝ × ℝ, f q.1 q.2 * u q.1 = ∫ x in Set.Icc (0 : ℝ) 1, u x := by
  have h := hf.integrable_mul (g := fun q => u q.1) (hu.comp measurable_fst) fun q => hM q.1
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hf.ae_integral_fst] with x hx
  rw [integral_mul_const, hx]
  by_cases h' : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h', Set.indicator_of_mem h', one_mul]
  · rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h', zero_mul]

theorem integral_mul_snd (hf : Admissible f) {u : ℝ → ℝ} (hu : Measurable u) {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    ∫ q : ℝ × ℝ, f q.1 q.2 * u q.2 = ∫ x in Set.Icc (0 : ℝ) 1, u x := by
  have h := hf.integrable_mul (g := fun q => u q.2) (hu.comp measurable_snd) fun q => hM q.2
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod_symm _ h, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hf.snd_uniform] with y hy
  rw [integral_mul_const]
  by_cases h' : y ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h', hy h', one_mul]
  · rw [Set.indicator_of_notMem h']
    simp [hf.eq_zero _ y fun h'' => h' h''.2]

theorem integral_mul_sum (hf : Admissible f) {v : ℝ → ℝ} (hv : Measurable v) {M : ℝ} (hM : ∀ x, |v x| ≤ M) :
    ∫ q : ℝ × ℝ, f q.1 q.2 * v (q.1 + q.2) = ∫ s in Set.Ioc (0 : ℝ) 2, sumDensity f s * v s := by
  have h := hf.integrable_mul (g := fun q => v (q.1 + q.2)) (hv.comp (measurable_fst.add measurable_snd)) fun q => hM (q.1 + q.2)
  have h1 := measurePreserving_line.integrable_comp_of_integrable h
  rw [← measurePreserving_line.integral_comp measurableEmbedding_line, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at h1
  simp only [Function.comp_def] at h1
  have e1 : ∫ s in Set.Ioc (0 : ℝ) 2, sumDensity f s * v s = ∫ s in Set.Icc (0 : ℝ) 2, sumDensity f s * v s :=
    (integral_Icc_eq_integral_Ioc).symm
  rw [integral_prod _ h1, e1,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by rw [hf.sumDensity_eq_zero hs, zero_mul]]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [add_sub_cancel]
  rw [integral_mul_const, sumDensity]

theorem setIntegral_square {g : ℝ × ℝ → ℝ} (hf : Admissible f) :
    ∫ q in square, f q.1 q.2 * g q = ∫ q : ℝ × ℝ, f q.1 q.2 * g q :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by rw [hf.eq_zero_of_notMem hq, zero_mul]

/-- The linear terms: only the marginals and the sum density enter. -/
theorem integral_mul_potential (hf : Admissible f) {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M) :
    ∫ q in square, f q.1 q.2 * (u q.1 + u q.2 + v (q.1 + q.2)) =
      2 * (∫ x in Set.Icc (0 : ℝ) 1, u x) + ∫ s in Set.Ioc (0 : ℝ) 2, sumDensity f s * v s := by
  rw [hf.setIntegral_square, ← hf.integral_mul_sum hv hN]
  have h1 := hf.integrable_mul (g := fun q => u q.1) (hu.comp measurable_fst) fun q => hM q.1
  have h2 := hf.integrable_mul (g := fun q => u q.2) (hu.comp measurable_snd) fun q => hM q.2
  have h3 := hf.integrable_mul (g := fun q => v (q.1 + q.2)) (hv.comp (measurable_fst.add measurable_snd)) fun q => hN (q.1 + q.2)
  have e : ∀ q : ℝ × ℝ, f q.1 q.2 * (u q.1 + u q.2 + v (q.1 + q.2)) =
      f q.1 q.2 * u q.1 + f q.1 q.2 * u q.2 + f q.1 q.2 * v (q.1 + q.2) := fun q => by ring
  simp only [e]
  rw [integral_add (iadd h1 h2) h3, integral_add h1 h2, hf.integral_mul_fst hu hM, hf.integral_mul_snd hu hM]
  ring

end Admissible

/-- A bounded measurable function is integrable on a set of finite measure. -/
theorem integrableOn_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤)
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M) : IntegrableOn g s μ :=
  Measure.integrableOn_of_bounded hs hg.aestronglyMeasurable (Eventually.of_forall hM)

theorem volume_square_ne_top : volume square ≠ ⊤ := by rw [volume_square]; exact ENNReal.one_ne_top

theorem volume_Ioc_ne_top (a b : ℝ) : volume (Set.Ioc a b) ≠ ⊤ := by simp

/-- The dual functional. -/
def dualJ (u v : ℝ → ℝ) : ℝ :=
  3 + 2 * (∫ x in Set.Icc (0 : ℝ) 1, u x) + (∫ s in Set.Ioc (0 : ℝ) 2, v s) -
    (∫ s in Set.Ioc (0 : ℝ) 2, Real.exp (v s)) -
    ∫ q in square, Real.exp (u q.1 + u q.2 + v (q.1 + q.2))

theorem measurable_potential {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun q : ℝ × ℝ => u q.1 + u q.2 + v (q.1 + q.2) :=
  ((hu.comp measurable_fst).add (hu.comp measurable_snd)).add (hv.comp (measurable_fst.add measurable_snd))

theorem abs_potential_le {u v : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M) (q : ℝ × ℝ) :
    |u q.1 + u q.2 + v (q.1 + q.2)| ≤ 3 * M :=
  (abs_add_three _ _ _).trans (by linarith [hM q.1, hM q.2, hN (q.1 + q.2)])

theorem abs_exp_le {x M : ℝ} (h : |x| ≤ M) : |Real.exp x| ≤ Real.exp M := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans h)

theorem integrableOn_exp_potential {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M) :
    IntegrableOn (fun q : ℝ × ℝ => Real.exp (u q.1 + u q.2 + v (q.1 + q.2))) square :=
  integrableOn_of_bdd volume_square_ne_top (Real.measurable_exp.comp (measurable_potential hu hv))
    fun q => abs_exp_le (abs_potential_le hM hN q)

/-- **Weak duality.** -/
theorem dualJ_le_Phi {f : ℝ → ℝ → ℝ} (hf : Admissible f) {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M) : dualJ u v ≤ Phi f := by
  have i1 : IntegrableOn (fun q : ℝ × ℝ => f q.1 q.2 * (u q.1 + u q.2 + v (q.1 + q.2))) square :=
    (hf.integrable_mul (measurable_potential hu hv) (abs_potential_le hM hN)).integrableOn
  have i2 := integrableOn_exp_potential hu hv hM hN
  have h1 : ∫ q in square, (f q.1 q.2 * (u q.1 + u q.2 + v (q.1 + q.2)) + f q.1 q.2 -
      Real.exp (u q.1 + u q.2 + v (q.1 + q.2))) ≤ entropy f :=
    integral_mono ((i1.add hf.integrable.integrableOn).sub i2) hf.entropy_integrable
      fun q => young_exp (hf.nonneg _ _) _
  have i3 : IntegrableOn (fun s => sumDensity f s * v s) (Set.Ioc 0 2) :=
    (hf.integrable_sumDensity.mul_bdd (c := M) hv.aestronglyMeasurable (Eventually.of_forall hN)).integrableOn
  have i4 : IntegrableOn v (Set.Ioc 0 2) := integrableOn_of_bdd (volume_Ioc_ne_top _ _) hv hN
  have i5 : IntegrableOn (fun s => Real.exp (v s)) (Set.Ioc 0 2) :=
    integrableOn_of_bdd (volume_Ioc_ne_top _ _) (Real.measurable_exp.comp hv) fun s => abs_exp_le (hN s)
  have i6 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 2) := integrableOn_const (by simp)
  have h2 : ∫ s in Set.Ioc (0 : ℝ) 2, (1 + v s - sumDensity f s * v s - Real.exp (v s)) ≤
      ∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity f s) := by
    refine integral_mono_ae (((i6.add i4).sub i3).sub i5) hf.integrableOn_D (ae_restrict_of_ae ?_)
    filter_upwards [hf.sumDensity_le_one] with s hs
    have h3 := young_exp (r := 1 - sumDensity f s) (by linarith) (v s)
    simp only [D]
    linarith
  rw [integral_sub (iadd i1 hf.integrable.integrableOn) i2, integral_add i1 hf.integrable.integrableOn,
    hf.integral_mul_potential hu hv hM hN, hf.setIntegral_eq_one] at h1
  rw [integral_sub (isub (iadd i6 i4) i3) i5, integral_sub (iadd i6 i4) i3, integral_add i6 i4] at h2
  have h3 : ∫ _ in Set.Ioc (0 : ℝ) 2, (1 : ℝ) = 2 := by simp
  rw [h3] at h2
  rw [Admissible.Phi_eq, dualJ]
  linarith

/-- Weak duality is an equality for a density of the form `e^(u(x) + u(y) + v(x + y))` with `1 - Tf = e^v`. -/
theorem Phi_eq_of_potential {f : ℝ → ℝ → ℝ} (hf : Admissible f) {u v : ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) {M : ℝ} (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M)
    (h1 : ∀ q ∈ square, f q.1 q.2 = Real.exp (u q.1 + u q.2 + v (q.1 + q.2)))
    (h2 : ∀ s ∈ Set.Ioc (0 : ℝ) 2, 1 - sumDensity f s = Real.exp (v s)) :
    Phi f = 1 + 2 * (∫ x in Set.Icc (0 : ℝ) 1, u x) + ∫ s in Set.Ioc (0 : ℝ) 2, v s := by
  have i3 : IntegrableOn (fun s => sumDensity f s * v s) (Set.Ioc 0 2) :=
    (hf.integrable_sumDensity.mul_bdd (c := M) hv.aestronglyMeasurable (Eventually.of_forall hN)).integrableOn
  have i4 : IntegrableOn v (Set.Ioc 0 2) := integrableOn_of_bdd (volume_Ioc_ne_top _ _) hv hN
  have e1 : entropy f = ∫ q in square, f q.1 q.2 * (u q.1 + u q.2 + v (q.1 + q.2)) :=
    setIntegral_congr_fun measurableSet_square fun q hq => by
      rw [h1 q hq, Real.log_exp]
  have e2 : ∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity f s) =
      ∫ s in Set.Ioc (0 : ℝ) 2, (sumDensity f s + (v s - sumDensity f s * v s)) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      simp only [D]
      rw [h2 s hs, Real.log_exp, ← h2 s hs]
      ring
  have e3 : ∫ s in Set.Ioc (0 : ℝ) 2, sumDensity f s = 1 := by
    have h3 := hf.integral_mul_sum (v := fun _ => 1) measurable_const (M := 1) fun _ => by simp
    simp only [mul_one] at h3
    rw [← h3, hf.integral_eq_one]
  rw [Admissible.Phi_eq, e1, e2, hf.integral_mul_potential hu hv hM hN,
    integral_add hf.integrable_sumDensity.integrableOn (isub i4 i3), integral_sub i4 i3, e3]
  ring

end AntimagicTrees
