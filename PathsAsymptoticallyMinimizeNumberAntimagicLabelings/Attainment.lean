/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Density
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The variational problem has a unique minimizer

The proof uses the strict convexity of `r log r` in a quantitative form (`abs_sub_le`): if two admissible
densities have values of `Φ` close to `γ`, then their `L¹` distance is small, because their midpoint is
admissible too. So a minimizing sequence is a Cauchy sequence in `L¹`, its limit is admissible, and Fatou's
lemma shows that the limit is a minimizer. The same inequality gives uniqueness, and uniqueness gives both
symmetries. This replaces the weak compactness argument of the written proof for the attainment.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ## Quantitative strict convexity -/

theorem log_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    2 * p ^ 2 - 2 * p * q ≤ p ^ 2 * Real.log (p ^ 2) - p ^ 2 * Real.log (q ^ 2) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne', inv_div] at h
    have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * p ^ 2)
    have h2 : 2 * p ^ 2 * (1 - q / p) = 2 * p ^ 2 - 2 * p * q := by field_simp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    nlinarith

theorem abs_sub_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    |a - b| ≤ (a * Real.log a + b * Real.log b - 2 * ((a + b) / 2 * Real.log ((a + b) / 2))) / t +
      t * (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    simp
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ p ^ 2 = a := ⟨√a, Real.sqrt_nonneg _, Real.sq_sqrt ha⟩
  obtain ⟨r, hr, rfl⟩ : ∃ p, 0 ≤ p ∧ p ^ 2 = b := ⟨√b, Real.sqrt_nonneg _, Real.sq_sqrt hb⟩
  obtain ⟨q, hq, hqc⟩ : ∃ q, 0 < q ∧ q ^ 2 = (p ^ 2 + r ^ 2) / 2 :=
    ⟨√((p ^ 2 + r ^ 2) / 2), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have h1 := log_gap hp hq
  have h2 := log_gap hr hq
  rw [← hqc]
  set J := p ^ 2 * Real.log (p ^ 2) + r ^ 2 * Real.log (r ^ 2) - 2 * (q ^ 2 * Real.log (q ^ 2)) with hJ
  have h3 : (p - r) ^ 2 / 2 ≤ J := by
    have h4 : 2 * (q ^ 2 * Real.log (q ^ 2)) = p ^ 2 * Real.log (q ^ 2) + r ^ 2 * Real.log (q ^ 2) := by
      rw [← mul_assoc, hqc]; ring
    rw [hJ, h4]
    nlinarith [sq_nonneg (p + r - 2 * q)]
  have h5 : |p ^ 2 - r ^ 2| ≤ (p - r) ^ 2 / 2 / t + t * (p ^ 2 + r ^ 2) := by
    have h6 : (p - r) ^ 2 / 2 / t + t * (p ^ 2 + r ^ 2) =
        ((p - r) ^ 2 + 2 * t ^ 2 * (p ^ 2 + r ^ 2)) / (2 * t) := by field_simp
    rw [h6, le_div_iff₀ (by positivity), abs_mul_eq, abs_of_nonneg (add_nonneg hp hr)]
    have h7 : t ^ 2 * (p + r) ^ 2 ≤ 2 * t ^ 2 * (p ^ 2 + r ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (p - r))]
    have h8 : 2 * (|p - r| * (t * (p + r))) ≤ |p - r| ^ 2 + (t * (p + r)) ^ 2 := by
      nlinarith [sq_nonneg (|p - r| - t * (p + r))]
    rw [sq_abs] at h8
    nlinarith
  refine h5.trans ?_
  gcongr
where
  abs_mul_eq {p r : ℝ} : |p ^ 2 - r ^ 2| = |p - r| * |p + r| := by rw [← abs_mul]; congr 1; ring

/-! ## The midpoint of two admissible densities -/

section Midpoint

variable {f g : ℝ → ℝ → ℝ}

/-- The midpoint of two densities. -/
def midDensity (f g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (f x y + g x y) / 2

/-- The loss of `r log r` at the midpoint. -/
def gap (f g : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  f q.1 q.2 * Real.log (f q.1 q.2) + g q.1 q.2 * Real.log (g q.1 q.2) -
    2 * (midDensity f g q.1 q.2 * Real.log (midDensity f g q.1 q.2))

theorem gap_nonneg (hf : Admissible f) (hg : Admissible g) (q : ℝ × ℝ) : 0 ≤ gap f g q := by
  have h := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (hf.nonneg q.1 q.2)) (Set.mem_Ici.2 (hg.nonneg q.1 q.2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have h1 : 1 / 2 * f q.1 q.2 + 1 / 2 * g q.1 q.2 = midDensity f g q.1 q.2 := by
    rw [midDensity]; ring
  rw [h1] at h
  rw [gap]
  linarith

theorem ae_sumDensity_mid (hf : Admissible f) (hg : Admissible g) :
    ∀ᵐ s, sumDensity (midDensity f g) s = (sumDensity f s + sumDensity g s) / 2 := by
  filter_upwards [ae_integrable_line measurePreserving_line hf.integrable,
    ae_integrable_line measurePreserving_line hg.integrable] with s h1 h2
  simp only [sumDensity, midDensity]
  rw [integral_div, integral_add h1 h2]

theorem admissible_mid (hf : Admissible f) (hg : Admissible g) : Admissible (midDensity f g) where
  measurable := (hf.measurable.add hg.measurable).div_const 2
  nonneg x y := div_nonneg (add_nonneg (hf.nonneg x y) (hg.nonneg x y)) zero_le_two
  eq_zero x y h := by rw [midDensity, hf.eq_zero x y h, hg.eq_zero x y h, add_zero, zero_div]
  fst_uniform := by
    filter_upwards [hf.fst_uniform, hg.fst_uniform] with x h1 h2 hx
    change ∫ y, (f x y + g x y) / 2 = 1
    rw [integral_div, integral_add (integrable_of_integral_eq_one (h1 hx))
      (integrable_of_integral_eq_one (h2 hx)), h1 hx, h2 hx]
    norm_num
  snd_uniform := by
    filter_upwards [hf.snd_uniform, hg.snd_uniform] with y h1 h2 hy
    change ∫ x, (f x y + g x y) / 2 = 1
    rw [integral_div, integral_add (integrable_of_integral_eq_one (h1 hy))
      (integrable_of_integral_eq_one (h2 hy)), h1 hy, h2 hy]
    norm_num
  entropy_integrable := by
    have hm : Measurable fun q : ℝ × ℝ => midDensity f g q.1 q.2 :=
      (hf.measurable.add hg.measurable).div_const 2
    have h0 : IntegrableOn (fun q : ℝ × ℝ => (f q.1 q.2 * Real.log (f q.1 q.2) +
        g q.1 q.2 * Real.log (g q.1 q.2)) / 2) square :=
      (hf.entropy_integrable.add hg.entropy_integrable).div_const 2
    refine integrable_of_le_of_le (Real.continuous_mul_log.measurable.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
      (integrableOn_const_square (-1)) h0
    · have h1 : 0 ≤ midDensity f g q.1 q.2 :=
        div_nonneg (add_nonneg (hf.nonneg _ _) (hg.nonneg _ _)) zero_le_two
      have h2 := sub_one_le_mul_log h1
      dsimp only [Function.comp_apply]
      linarith
    · have h1 := gap_nonneg hf hg q
      rw [gap] at h1
      dsimp only [Function.comp_apply]
      linarith
  sumDensity_le_one := by
    filter_upwards [ae_sumDensity_mid hf hg, hf.sumDensity_le_one, hg.sumDensity_le_one] with s h h1 h2
    rw [h]
    linarith

theorem integrableOn_gap (hf : Admissible f) (hg : Admissible g) : IntegrableOn (gap f g) square :=
  (hf.entropy_integrable.add hg.entropy_integrable).sub
    ((admissible_mid hf hg).entropy_integrable.const_mul 2)

theorem integral_gap_le (hf : Admissible f) (hg : Admissible g) :
    ∫ q in square, gap f g q ≤ Phi f + Phi g - 2 * gamma := by
  have hm := admissible_mid hf hg
  have h1 : ∫ q in square, gap f g q = entropy f + entropy g - 2 * entropy (midDensity f g) := by
    have a : ∫ q in square, gap f g q = (∫ q in square, (f q.1 q.2 * Real.log (f q.1 q.2) +
        g q.1 q.2 * Real.log (g q.1 q.2))) - ∫ q in square, 2 * (midDensity f g q.1 q.2 *
          Real.log (midDensity f g q.1 q.2)) :=
      integral_sub (hf.entropy_integrable.add hg.entropy_integrable) (hm.entropy_integrable.const_mul 2)
    have b : ∫ q in square, (f q.1 q.2 * Real.log (f q.1 q.2) + g q.1 q.2 * Real.log (g q.1 q.2)) =
        entropy f + entropy g := integral_add hf.entropy_integrable hg.entropy_integrable
    rw [a, b, integral_const_mul]
    rfl
  have h2 : 2 * ∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity (midDensity f g) s) ≤
      (∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity f s)) + ∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity g s) := by
    rw [← integral_const_mul, ← integral_add hf.integrableOn_D hg.integrableOn_D]
    refine integral_mono_ae (hm.integrableOn_D.const_mul 2) (hf.integrableOn_D.add hg.integrableOn_D)
      (ae_restrict_of_ae ?_)
    filter_upwards [ae_sumDensity_mid hf hg, hf.sumDensity_le_one, hg.sumDensity_le_one] with s h h1 h2
    simp only [h]
    exact D_midpoint h1 h2
  have h3 := gamma_le hm
  rw [Admissible.Phi_eq] at h3
  rw [h1, Admissible.Phi_eq f, Admissible.Phi_eq g]
  linarith

theorem integral_abs_sub_le (hf : Admissible f) (hg : Admissible g) {t : ℝ} (ht : 0 < t) :
    ∫ q : ℝ × ℝ, |f q.1 q.2 - g q.1 q.2| ≤ (Phi f + Phi g - 2 * gamma) / t + 2 * t := by
  have hfg := hf.integrable.add hg.integrable
  have h1 : ∫ q : ℝ × ℝ, |f q.1 q.2 - g q.1 q.2| = ∫ q in square, |f q.1 q.2 - g q.1 q.2| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
    rw [hf.eq_zero_of_notMem hq, hg.eq_zero_of_notMem hq, sub_zero, abs_zero]
  have h2 : ∫ q in square, (gap f g q / t + t * (f q.1 q.2 + g q.1 q.2)) =
      (∫ q in square, gap f g q) / t + t * 2 := by
    have a : ∫ q in square, (gap f g q / t + t * (f q.1 q.2 + g q.1 q.2)) =
        (∫ q in square, gap f g q / t) + ∫ q in square, t * (f q.1 q.2 + g q.1 q.2) :=
      integral_add ((integrableOn_gap hf hg).div_const t) (hfg.integrableOn.const_mul t)
    have b : ∫ q in square, (f q.1 q.2 + g q.1 q.2) = 1 + 1 := by
      have c := integral_add (μ := volume.restrict square) hf.integrable.integrableOn
        hg.integrable.integrableOn
      rwa [hf.setIntegral_eq_one, hg.setIntegral_eq_one] at c
    rw [a, integral_div, integral_const_mul, b]
    norm_num
  have h3 : ∫ q in square, |f q.1 q.2 - g q.1 q.2| ≤
      ∫ q in square, (gap f g q / t + t * (f q.1 q.2 + g q.1 q.2)) :=
    integral_mono (hf.integrable.sub hg.integrable).abs.integrableOn
      (((integrableOn_gap hf hg).div_const t).add (hfg.integrableOn.const_mul t))
      fun q => abs_sub_le (hf.nonneg _ _) (hg.nonneg _ _) ht
  have h4 := div_le_div_of_nonneg_right (integral_gap_le hf hg) ht.le
  rw [h1]
  linarith

end Midpoint

/-! ## Uniqueness and symmetry -/

theorem ae_eq_zero_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ} (h0 : 0 ≤ᵐ[μ] u)
    (hu : Integrable u μ) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (h : ∀ n, ∫ x, u x ∂μ ≤ c n) :
    u =ᵐ[μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae h0 hu).1
    (le_antisymm (ge_of_tendsto' hc h) (integral_nonneg_of_ae h0))

theorem minimizer_unique {f g : ℝ → ℝ → ℝ} (hf : Admissible f) (hg : Admissible g) (h1 : Phi f = gamma)
    (h2 : Phi g = gamma) : ∀ᵐ q : ℝ × ℝ, g q.1 q.2 = f q.1 q.2 := by
  have hc : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have h := ae_eq_zero_of_le (Eventually.of_forall fun q => abs_nonneg _)
    (hg.integrable.sub hf.integrable).abs hc fun n => by
      have h3 := integral_abs_sub_le hg hf (t := 1 / ((n : ℝ) + 1)) (by positivity)
      rw [h1, h2] at h3
      refine h3.trans_eq ?_
      ring
  filter_upwards [h] with q hq
  exact sub_eq_zero.1 (abs_eq_zero.1 hq)

theorem measurePreserving_reflect :
    MeasurePreserving (fun p : ℝ × ℝ => (1 - p.1, 1 - p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod (Measure.measurePreserving_sub_left volume (1 : ℝ))

theorem measurableEmbedding_reflect : MeasurableEmbedding fun p : ℝ × ℝ => (1 - p.1, 1 - p.2) :=
  ((MeasurableEquiv.subLeft (1 : ℝ)).prodCongr (MeasurableEquiv.subLeft (1 : ℝ))).measurableEmbedding

section Symmetry

variable {f : ℝ → ℝ → ℝ}

theorem sub_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 1 - x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem sumDensity_swap (f : ℝ → ℝ → ℝ) (s : ℝ) : sumDensity (fun x y => f y x) s = sumDensity f s := by
  have h := integral_sub_left_eq_self (fun x => f x (s - x)) volume s
  simp only [sub_sub_cancel] at h
  exact h

theorem sumDensity_reflect (f : ℝ → ℝ → ℝ) (s : ℝ) :
    sumDensity (fun x y => f (1 - x) (1 - y)) s = sumDensity f (2 - s) := by
  have h := integral_sub_left_eq_self (fun x => f x (2 - s - x)) volume 1
  rw [sumDensity, sumDensity, ← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  ring

theorem swap_preimage : (fun p : ℝ × ℝ => (p.2, p.1)) ⁻¹' square = square := by
  ext p
  exact and_comm

theorem reflect_preimage : (fun p : ℝ × ℝ => (1 - p.1, 1 - p.2)) ⁻¹' square = square := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using sub_mem_Icc h1, by simpa using sub_mem_Icc h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_mem_Icc h1, sub_mem_Icc h2⟩

theorem entropy_swap (f : ℝ → ℝ → ℝ) : entropy (fun x y => f y x) = entropy f := by
  have h := measurePreserving_swap'.setIntegral_preimage_emb measurableEmbedding_swap'
    (fun q : ℝ × ℝ => f q.1 q.2 * Real.log (f q.1 q.2)) square
  rw [swap_preimage] at h
  exact h

theorem entropy_reflect (f : ℝ → ℝ → ℝ) : entropy (fun x y => f (1 - x) (1 - y)) = entropy f := by
  have h := measurePreserving_reflect.setIntegral_preimage_emb measurableEmbedding_reflect
    (fun q : ℝ × ℝ => f q.1 q.2 * Real.log (f q.1 q.2)) square
  rw [reflect_preimage] at h
  exact h

theorem admissible_swap (hf : Admissible f) : Admissible fun x y => f y x where
  measurable := hf.measurable.comp measurable_swap
  nonneg x y := hf.nonneg y x
  eq_zero x y h := hf.eq_zero y x fun h' => h h'.symm
  fst_uniform := hf.snd_uniform
  snd_uniform := hf.fst_uniform
  entropy_integrable := by
    have h := (measurePreserving_swap'.integrableOn_comp_preimage measurableEmbedding_swap').2
      hf.entropy_integrable
    rw [swap_preimage] at h
    exact h
  sumDensity_le_one := by
    filter_upwards [hf.sumDensity_le_one] with s hs
    rwa [sumDensity_swap]

theorem admissible_reflect (hf : Admissible f) : Admissible fun x y => f (1 - x) (1 - y) where
  measurable := hf.measurable.comp measurePreserving_reflect.measurable
  nonneg x y := hf.nonneg _ _
  eq_zero x y h := hf.eq_zero _ _ fun h' =>
    h ⟨by simpa using sub_mem_Icc h'.1, by simpa using sub_mem_Icc h'.2⟩
  fst_uniform := by
    have h := (Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.ae hf.fst_uniform
    filter_upwards [h] with x hx hx1
    rw [integral_sub_left_eq_self (fun y => f (1 - x) y) volume 1]
    exact hx (sub_mem_Icc hx1)
  snd_uniform := by
    have h := (Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.ae hf.snd_uniform
    filter_upwards [h] with y hy hy1
    rw [integral_sub_left_eq_self (fun x => f x (1 - y)) volume 1]
    exact hy (sub_mem_Icc hy1)
  entropy_integrable := by
    have h := (measurePreserving_reflect.integrableOn_comp_preimage measurableEmbedding_reflect).2
      hf.entropy_integrable
    rw [reflect_preimage] at h
    exact h
  sumDensity_le_one := by
    have h := (Measure.measurePreserving_sub_left volume (2 : ℝ)).quasiMeasurePreserving.ae hf.sumDensity_le_one
    filter_upwards [h] with s hs
    rwa [sumDensity_reflect]

theorem Phi_swap (f : ℝ → ℝ → ℝ) : Phi (fun x y => f y x) = Phi f := by
  simp only [Phi, entropy_swap, sumDensity_swap]

theorem Phi_reflect (f : ℝ → ℝ → ℝ) : Phi (fun x y => f (1 - x) (1 - y)) = Phi f := by
  simp only [Phi, entropy_reflect, sumDensity_reflect]
  rw [intervalIntegral.integral_comp_sub_left (fun s => D (sumDensity f s)) 2]
  norm_num

theorem isSymmetricMinimizer_of_eq (hf : Admissible f) (h : Phi f = gamma) : IsSymmetricMinimizer f where
  admissible := hf
  minimal _ hg := h.trans_le (gamma_le hg)
  swap := minimizer_unique hf (admissible_swap hf) h ((Phi_swap f).trans h)
  reflect := minimizer_unique hf (admissible_reflect hf) h ((Phi_reflect f).trans h)

end Symmetry

/-! ## Existence -/

/-- A minimizing sequence whose members have `L¹` distance less than `2⁻ᴺ` from the index `N` on. -/
theorem exists_minimizing_sequence :
    ∃ F : ℕ → ℝ → ℝ → ℝ, (∀ n, Admissible (F n)) ∧ Tendsto (fun n => Phi (F n)) atTop (𝓝 gamma) ∧
      ∀ N n m, N ≤ n → N ≤ m → ∫ q : ℝ × ℝ, |F n q.1 q.2 - F m q.1 q.2| < (1 / 2) ^ N := by
  have h1 : ∀ n : ℕ, ∃ f, Admissible f ∧ Phi f < gamma + ((1 / 2) ^ n / 8) ^ 2 := fun n => by
    obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := Phi '' {f | Admissible f})
      ⟨_, uniformDensity, admissible_uniform, rfl⟩
      (lt_add_of_pos_right gamma (by positivity : (0 : ℝ) < ((1 / 2) ^ n / 8) ^ 2))
    exact ⟨f, hf, h⟩
  choose F hF hP using h1
  refine ⟨F, hF, ?_, fun N n m hn hm => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => gamma_le (hF n))
      fun n => (hP n).le
    have h2 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n / 8) ^ 2) atTop (𝓝 ((0 / 8) ^ 2)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).div_const 8).pow 2
    simpa using h2.const_add gamma
  · have h3 : ∀ {i}, N ≤ i → Phi (F i) < gamma + ((1 / 2) ^ N / 8) ^ 2 := fun {i} hi =>
      (hP i).trans_le (by
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hi
        gcongr)
    have ht : (0 : ℝ) < (1 / 2) ^ N / 8 := by positivity
    refine (integral_abs_sub_le (hF n) (hF m) ht).trans_lt ?_
    have h4 : (Phi (F n) + Phi (F m) - 2 * gamma) / ((1 / 2) ^ N / 8) ≤ 2 * ((1 / 2) ^ N / 8) := by
      rw [div_le_iff₀ ht]
      nlinarith [h3 hn, h3 hm]
    linarith

/-- The limit of a sequence as in `exists_minimizing_sequence`, changed on a null set. -/
theorem exists_limit {F : ℕ → ℝ → ℝ → ℝ} (hF : ∀ n, Admissible (F n))
    (hc : ∀ N n m, N ≤ n → N ≤ m → ∫ q : ℝ × ℝ, |F n q.1 q.2 - F m q.1 q.2| < (1 / 2) ^ N) :
    ∃ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) ∧ (∀ x y, 0 ≤ f x y) ∧
      (∀ x y, ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1) → f x y = 0) ∧
      (Integrable fun q : ℝ × ℝ => f q.1 q.2) ∧
      Tendsto (fun n => ∫ q : ℝ × ℝ, |F n q.1 q.2 - f q.1 q.2|) atTop (𝓝 0) := by
  have he : ∀ {u : ℝ × ℝ → ℝ}, Integrable u → eLpNorm u 1 volume = ENNReal.ofReal (∫ q, |u q|) := by
    intro u hu
    rw [eLpNorm_one_eq_lintegral_enorm hu.1, ← ofReal_integral_norm_eq_lintegral_enorm hu]
    rfl
  obtain ⟨u, hu, hl⟩ := Lp.cauchy_complete_eLpNorm (μ := volume) (p := 1) le_rfl
    (f := fun n (q : ℝ × ℝ) => F n q.1 q.2) (fun n => memLp_one_iff_integrable.2 (hF n).integrable)
    (B := fun N => ENNReal.ofReal ((1 / 2) ^ N))
    (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top)
    (fun N n m hn hm => by
      rw [he ((hF n).integrable.sub (hF m).integrable)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hc N n m hn hm))
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl).exists_seq_tendsto_ae
  have hum : AEStronglyMeasurable u volume := hu.aestronglyMeasurable
  set v : ℝ × ℝ → ℝ := square.indicator fun q => max (hum.mk u q) 0 with hv
  have hvm : Measurable v :=
    ((hum.stronglyMeasurable_mk.measurable).max measurable_const).indicator measurableSet_square
  have hvu : v =ᵐ[volume] u := by
    filter_upwards [hφ, hum.ae_eq_mk] with q h1 h2
    by_cases hq : q ∈ square
    · rw [hv, Set.indicator_of_mem hq, ← h2]
      exact max_eq_left (ge_of_tendsto' h1 fun n => (hF _).nonneg _ _)
    · rw [hv, Set.indicator_of_notMem hq]
      refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h1
      exact ((hF _).eq_zero_of_notMem hq).symm
  have hvi : Integrable v := (memLp_one_iff_integrable.1 hu).congr hvu.symm
  refine ⟨fun x y => v (x, y), hvm, fun x y => ?_, fun x y h => ?_, hvi, ?_⟩
  · exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  · exact Set.indicator_of_notMem (fun h' => h ⟨h'.1, h'.2⟩) _
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun n => ?_
    have h2 : eLpNorm ((fun q : ℝ × ℝ => F n q.1 q.2) - u) 1 volume =
        eLpNorm (fun q : ℝ × ℝ => F n q.1 q.2 - v q) 1 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hvu] with q hq
      rw [Pi.sub_apply, hq]
    simp only [Function.comp_apply]
    rw [h2, show eLpNorm (fun q : ℝ × ℝ => F n q.1 q.2 - v q) 1 volume =
      ENNReal.ofReal (∫ q : ℝ × ℝ, |F n q.1 q.2 - v q|) from he ((hF n).integrable.sub hvi), ENNReal.toReal_ofReal (integral_nonneg fun q => abs_nonneg _)]

theorem exists_admissible_Phi_eq : ∃ f, Admissible f ∧ Phi f = gamma := by
  obtain ⟨F, hF, hP, hc⟩ := exists_minimizing_sequence
  obtain ⟨f, hm, h0, hz, hi, hl⟩ := exists_limit hF hc
  have hd : ∀ n, Integrable fun q : ℝ × ℝ => F n q.1 q.2 - f q.1 q.2 := fun n => (hF n).integrable.sub hi
  -- one marginal, for any of the two coordinates
  have marg : ∀ e : ℝ × ℝ → ℝ × ℝ, MeasurePreserving e volume volume → MeasurableEmbedding e →
      (∀ n, ∀ᵐ s, s ∈ Set.Icc (0 : ℝ) 1 → ∫ t, F n (e (s, t)).1 (e (s, t)).2 = 1) →
      ∀ᵐ s, s ∈ Set.Icc (0 : ℝ) 1 → ∫ t, f (e (s, t)).1 (e (s, t)).2 = 1 := by
    intro e he hem hu
    have hs := integrable_line he hi
    have h1 : IntegrableOn (fun s => |1 - ∫ t, f (e (s, t)).1 (e (s, t)).2|) (Set.Icc (0 : ℝ) 1) :=
      ((integrableOn_const (by simp)).sub hs.integrableOn).abs
    have h2 := ae_eq_zero_of_le (Eventually.of_forall fun s => abs_nonneg _) h1 hl fun n => by
      refine le_trans ?_ (integral_abs_line_le he hem (hd n))
      refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Set.Icc (0 : ℝ) 1)
        (integrable_line he (hd n)).abs (Eventually.of_forall fun s => abs_nonneg _))
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [hu n, ae_integrable_line he (hF n).integrable, ae_integrable_line he hi]
        with s h3 h4 h5 h6
      rw [integral_sub h4 h5, h3 h6]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 h2] with s h3 h4
    have h5 := abs_eq_zero.1 (h3 h4)
    linarith
  have hfst := marg _ measurePreserving_id' MeasurableEmbedding.id fun n => (hF n).fst_uniform
  have hsnd := marg _ measurePreserving_swap' measurableEmbedding_swap' fun n => (hF n).snd_uniform
  -- a subsequence along which the densities and the sum densities converge almost everywhere
  have he : ∀ {α : Type} [MeasureSpace α] {u : α → ℝ}, Integrable u →
      eLpNorm u 1 volume = ENNReal.ofReal (∫ q, |u q|) := by
    intro α _ u hu
    rw [eLpNorm_one_eq_lintegral_enorm hu.1, ← ofReal_integral_norm_eq_lintegral_enorm hu]
    rfl
  have hTi : Integrable (sumDensity f) := integrable_line measurePreserving_line hi
  have hT : Tendsto (fun n => ∫ s, |sumDensity (F n) s - sumDensity f s|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => integral_nonneg fun s => abs_nonneg _) fun n => ?_
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (integral_abs_line_le measurePreserving_line measurableEmbedding_line (hd n))
    filter_upwards [ae_integrable_line measurePreserving_line (hF n).integrable,
      ae_integrable_line measurePreserving_line hi] with s h4 h5
    simp only [sumDensity]
    rw [integral_sub h4 h5]
  have hz' : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
  have hl1 : Tendsto (fun n => eLpNorm ((fun q : ℝ × ℝ => F n q.1 q.2) - fun q => f q.1 q.2) 1 volume)
      atTop (𝓝 0) := by
    rw [← hz']
    exact (ENNReal.tendsto_ofReal hl).congr fun n => (he (hd n)).symm
  obtain ⟨φ, hφ, hφl⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl1).exists_seq_tendsto_ae
  have hT1 : Tendsto (fun n => eLpNorm (sumDensity (F (φ n)) - sumDensity f) 1 volume) atTop (𝓝 0) := by
    rw [← hz']
    exact (ENNReal.tendsto_ofReal (hT.comp hφ.tendsto_atTop)).congr fun n =>
      (he ((hF (φ n)).integrable_sumDensity.sub hTi)).symm
  obtain ⟨ψ, hψ, hψl⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hT1).exists_seq_tendsto_ae
  set χ : ℕ → ℕ := fun n => φ (ψ n) with hχ
  have hχt : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hq : ∀ᵐ q : ℝ × ℝ, Tendsto (fun n => F (χ n) q.1 q.2) atTop (𝓝 (f q.1 q.2)) := by
    filter_upwards [hφl] with q h using h.comp hψ.tendsto_atTop
  have hcap : ∀ᵐ s, sumDensity f s ≤ 1 := by
    filter_upwards [hψl, ae_all_iff.2 fun n => (hF (χ n)).sumDensity_le_one] with s h1 h2
    exact le_of_tendsto' h1 h2
  -- the second summand of `Phi` converges
  have hDl : Tendsto (fun n => ∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity (F (χ n)) s)) atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity f s))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hF (χ n)).integrableOn_D.aestronglyMeasurable) (integrableOn_const (by simp))
      (fun n => ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
    · filter_upwards [(hF (χ n)).sumDensity_le_one] with s hs
      rw [Real.norm_of_nonneg (D_nonneg hs)]
      exact D_le_one ((hF (χ n)).sumDensity_nonneg s) hs
    · filter_upwards [hψl] with s hs
      exact (continuous_D.tendsto _).comp hs
  have hEl : Tendsto (fun n => entropy (F (χ n)) + 1) atTop
      (𝓝 (gamma - (∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity f s)) + 1)) := by
    refine (((hP.comp hχt).sub hDl).add_const 1).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Admissible.Phi_eq]
    ring
  set E : ℝ := gamma - (∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity f s)) + 1 with hE
  have hE0 : 0 ≤ E := ge_of_tendsto' hEl fun n => by linarith [(hF (χ n)).entropy_nonneg]
  -- Fatou's lemma for `f log f + 1`
  have hpos : ∀ {r : ℝ}, 0 ≤ r → 0 ≤ r * Real.log r + 1 := fun {r} hr => by
    linarith [sub_one_le_mul_log hr]
  have hmu : Measurable fun q : ℝ × ℝ => f q.1 q.2 * Real.log (f q.1 q.2) + 1 :=
    (Real.continuous_mul_log.measurable.comp hm).add_const 1
  have hfat : ∫⁻ q in square, ENNReal.ofReal (f q.1 q.2 * Real.log (f q.1 q.2) + 1) ≤ ENNReal.ofReal E := by
    have h1 : ∀ n, ∫⁻ q in square, ENNReal.ofReal
        (F (χ n) q.1 q.2 * Real.log (F (χ n) q.1 q.2) + 1) = ENNReal.ofReal (entropy (F (χ n)) + 1) := by
      intro n
      have h2 := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict square)
        (f := fun q : ℝ × ℝ => F (χ n) q.1 q.2 * Real.log (F (χ n) q.1 q.2) + 1)
        ((hF (χ n)).entropy_integrable.add (integrableOn_const_square 1))
        (Eventually.of_forall fun q => hpos ((hF (χ n)).nonneg _ _))
      rw [← h2]
      congr 1
      rw [integral_add (hF (χ n)).entropy_integrable (integrableOn_const_square 1), setIntegral_const,
        volume_real_square, one_smul, entropy]
    calc ∫⁻ q in square, ENNReal.ofReal (f q.1 q.2 * Real.log (f q.1 q.2) + 1)
        = ∫⁻ q in square, liminf (fun n => ENNReal.ofReal
            (F (χ n) q.1 q.2 * Real.log (F (χ n) q.1 q.2) + 1)) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hq] with q h
          exact (((ENNReal.continuous_ofReal.tendsto _).comp
            (((Real.continuous_mul_log.tendsto _).comp h).add_const 1)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ q in square, ENNReal.ofReal
            (F (χ n) q.1 q.2 * Real.log (F (χ n) q.1 q.2) + 1)) atTop :=
          lintegral_liminf_le fun n => ((Real.continuous_mul_log.measurable.comp
            (hF (χ n)).measurable).add_const 1).ennreal_ofReal
      _ = ENNReal.ofReal E := by
          simp only [h1]
          exact (ENNReal.tendsto_ofReal hEl).liminf_eq
  have hint1 : IntegrableOn (fun q : ℝ × ℝ => f q.1 q.2 * Real.log (f q.1 q.2) + 1) square := by
    refine ⟨hmu.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => hpos (h0 _ _))]
    exact hfat.trans_lt ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun q : ℝ × ℝ => f q.1 q.2 * Real.log (f q.1 q.2)) square := by
    refine (hint1.sub (integrableOn_const_square 1)).congr (Eventually.of_forall fun q => ?_)
    simp
  have hf : Admissible f := ⟨hm, h0, hz, hfst, hsnd, hint, hcap⟩
  refine ⟨f, hf, le_antisymm ?_ (gamma_le hf)⟩
  have h2 : entropy f + 1 ≤ E := by
    rw [← ENNReal.ofReal_le_ofReal_iff hE0]
    refine le_trans (le_of_eq ?_) hfat
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall fun q => hpos (h0 _ _)),
      integral_add hint (integrableOn_const_square 1), setIntegral_const, volume_real_square, one_smul,
      entropy]
  rw [Admissible.Phi_eq]
  rw [hE] at h2
  linarith

/-- **The minimizer.** The infimum `γ` is attained by an admissible density with both symmetries, and every
minimizer agrees with it almost everywhere. So `Tf`, up to a null set, and the integral of `f log f` do not
depend on the choice of the minimizer in part (A). -/
theorem minimizer_exists_unique :
    ∃ f, IsSymmetricMinimizer f ∧ Phi f = gamma ∧
      ∀ g, Admissible g → Phi g = gamma → ∀ᵐ q : ℝ × ℝ, g q.1 q.2 = f q.1 q.2 := by
  obtain ⟨f, hf, h⟩ := exists_admissible_Phi_eq
  exact ⟨f, isSymmetricMinimizer_of_eq hf h, h, fun g hg hg' => minimizer_unique hf hg h hg'⟩

end AntimagicTrees
