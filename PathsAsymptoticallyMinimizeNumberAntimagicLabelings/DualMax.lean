/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.DualConcave
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Attainment
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Examples

/-!
# The dual functional has a maximizer under a bound for `u`

This is Step 1 of Lemma 2.2 of the written proof. A maximizing sequence is a Cauchy sequence in `L¹` by
`dualJ_gap`, and the dual functional is continuous along sequences that converge almost everywhere.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-- Bounded functions that form a fast Cauchy sequence in `L¹` converge almost everywhere along a
subsequence. -/
theorem exists_ae_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (g n))
    {M : ℝ} (hM : ∀ n x, |g n x| ≤ M)
    (hc : ∀ N n m, N ≤ n → N ≤ m → ∫ x, |g n x - g m x| ∂μ < (1 / 2) ^ N) :
    ∃ u : ℝ → ℝ, Measurable u ∧ (∀ x, |u x| ≤ M) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g (φ n) x) atTop (𝓝 (u x)) := by
  have hi : ∀ n, Integrable (g n) μ := fun n =>
    Integrable.of_bound (hm n).aestronglyMeasurable M (Eventually.of_forall (hM n))
  have he : ∀ {u : ℝ → ℝ}, Integrable u μ → eLpNorm u 1 μ = ENNReal.ofReal (∫ q, |u q| ∂μ) := by
    intro u hu
    rw [eLpNorm_one_eq_lintegral_enorm hu.1, ← ofReal_integral_norm_eq_lintegral_enorm hu]
    rfl
  obtain ⟨u, hu, hl⟩ := Lp.cauchy_complete_eLpNorm (μ := μ) (p := 1) le_rfl
    (f := g) (fun n => memLp_one_iff_integrable.2 (hi n)) (B := fun N => ENNReal.ofReal ((1 / 2) ^ N))
    (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top)
    (fun N n m hn hm => by
      rw [he ((hi n).sub (hi m))]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hc N n m hn hm))
  obtain ⟨φ, hφm, hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl).exists_seq_tendsto_ae
  have hum : AEStronglyMeasurable u μ := hu.aestronglyMeasurable
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  refine ⟨fun x => max (-M) (min M (hum.mk u x)),
    measurable_const.max (measurable_const.min hum.stronglyMeasurable_mk.measurable), fun x => ?_, φ, hφm, ?_⟩
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hφ, hum.ae_eq_mk] with x h1 h2
    have h3 := isClosed_Icc.mem_of_tendsto h1 (Eventually.of_forall fun n => abs_le.1 (hM (φ n) x))
    rw [← h2, min_eq_right h3.2, max_eq_right h3.1]
    exact h1

/-- On a set of measure one the mean of `|φ|` is controlled by the mean of `φ²`. -/
theorem integral_abs_le_of_sq {φ : ℝ → ℝ} (hφ : Measurable φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K) {τ : ℝ}
    (hτ : 0 < τ) (h : ∫ x in Set.Icc (0 : ℝ) 1, φ x ^ 2 ≤ τ ^ 2 / 2) :
    ∫ x in Set.Icc (0 : ℝ) 1, |φ x| < τ := by
  have i1 : IntegrableOn (fun x => φ x ^ 2) (Set.Icc 0 1) :=
    integrableOn_of_bdd (by simp) (hφ.pow_const 2) (M := K ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  have i2 : IntegrableOn (fun x => |φ x|) (Set.Icc 0 1) :=
    integrableOn_of_bdd (by simp) hφ.norm (M := K) fun x => by rw [abs_abs]; exact hK x
  have i3 : IntegrableOn (fun _ : ℝ => τ / 2) (Set.Icc 0 1) := integrableOn_const (by simp)
  have h1 : ∫ x in Set.Icc (0 : ℝ) 1, |φ x| ≤ ∫ x in Set.Icc (0 : ℝ) 1, ((2 * τ)⁻¹ * φ x ^ 2 + τ / 2) := by
    refine integral_mono i2 (iadd (Integrable.const_mul i1 _) i3) fun x => ?_
    simp only
    have h2 : 0 ≤ (2 * τ)⁻¹ * (|φ x| - τ) ^ 2 := by positivity
    have h3 : (2 * τ)⁻¹ * (|φ x| - τ) ^ 2 = (2 * τ)⁻¹ * φ x ^ 2 + τ / 2 - |φ x| := by
      rw [sub_sq, sq_abs]
      field_simp
      ring
    linarith
  rw [integral_add (Integrable.const_mul i1 _) i3, integral_const_mul] at h1
  have h4 : ∫ _ in Set.Icc (0 : ℝ) 1, τ / 2 = τ / 2 := by simp
  have h5 : (2 * τ)⁻¹ * (∫ x in Set.Icc (0 : ℝ) 1, φ x ^ 2) ≤ (2 * τ)⁻¹ * (τ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h6 : (2 * τ)⁻¹ * (τ ^ 2 / 2) = τ / 4 := by field_simp; norm_num
  rw [h4] at h1
  linarith

theorem ae_expInd {g : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Tendsto (fun n => g n x) atTop (𝓝 (u x))) :
    ∀ᵐ x, Tendsto (fun n => expInd (g n) x) atTop (𝓝 (expInd u x)) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h
  filter_upwards [h] with x hx
  by_cases h' : x ∈ Set.Icc (0 : ℝ) 1
  · simp only [expInd_of_mem h']
    exact (Real.continuous_exp.tendsto _).comp (hx h')
  · simp only [expInd_of_notMem h']
    exact tendsto_const_nhds

/-- The dual functional at the best `v` is continuous along bounded sequences that converge almost
everywhere. -/
theorem tendsto_dualJ {g : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {M : ℝ} (hm : ∀ n, Measurable (g n))
    (hM : ∀ n x, |g n x| ≤ M) (hu : Measurable u) (hu' : ∀ x, |u x| ≤ M)
    (h : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Tendsto (fun n => g n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => dualJ (g n) (optV (g n))) atTop (𝓝 (dualJ u (optV u))) := by
  have h1 : Tendsto (fun n => ∫ x in Set.Icc (0 : ℝ) 1, g n x) atTop (𝓝 (∫ x in Set.Icc (0 : ℝ) 1, u x)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (hm n).aestronglyMeasurable)
      (integrableOn_const (by simp)) (fun n => Eventually.of_forall (hM n)) h
  have h2 := ae_expInd h
  have h3 : ∀ s, Tendsto (fun n => selfConv (g n) s) atTop (𝓝 (selfConv u s)) := by
    intro s
    refine tendsto_integral_of_dominated_convergence
      ((Set.Icc (0 : ℝ) 1).indicator fun _ => Real.exp M * Real.exp M)
      (fun n => (integrable_conv (hm n) (hM n) s).aestronglyMeasurable)
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (expInd_nonneg _ _) (expInd_nonneg _ _))]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul (expInd_le (hM n) _) (expInd_le (hM n) _) (expInd_nonneg _ _) (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hx, expInd_of_notMem hx, zero_mul]
    · have h4 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae h2
      filter_upwards [h2, h4] with x a1 a2 using a1.mul a2
  have h5 : ∀ s, Tendsto (fun n => optV (g n) s) atTop (𝓝 (optV u s)) := fun s =>
    (((h3 s).const_add 1).log (one_add_selfConv_pos u s).ne').neg
  have h6 : Tendsto (fun n => ∫ s in Set.Ioc (0 : ℝ) 2, optV (g n) s) atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ) 2, optV u s)) :=
    tendsto_integral_of_dominated_convergence (fun _ => Real.exp M * Real.exp M)
      (fun n => (continuous_optV (hm n) (hM n)).aestronglyMeasurable) (integrableOn_const (by simp))
      (fun n => Eventually.of_forall (abs_optV_le (hm n) (hM n))) (Eventually.of_forall h5)
  simp only [fun n => dualJ_optV (hm n) (hM n), dualJ_optV hu hu']
  exact ((h1.const_mul 2).const_add 1).add h6

/-- **Step 1 of Lemma 2.2**: a maximizer under the constraint `|u| ≤ M`. -/
theorem exists_box_maximizer {M : ℝ} (hM0 : 0 ≤ M) : ∃ u : ℝ → ℝ, Measurable u ∧ (∀ x, |u x| ≤ M) ∧
    ∀ w : ℝ → ℝ, Measurable w → (∀ x, |w x| ≤ M) → dualJ w (optV w) ≤ dualJ u (optV u) := by
  set A : Set ℝ := {r | ∃ w : ℝ → ℝ, Measurable w ∧ (∀ x, |w x| ≤ M) ∧ r = dualJ w (optV w)} with hA
  have hMN : M ≤ Real.exp M * Real.exp M := by
    have h1 := Real.add_one_le_exp M
    nlinarith
  have hbdd : BddAbove A := by
    refine ⟨Phi uniformDensity, ?_⟩
    rintro r ⟨w, hw, hwM, rfl⟩
    exact dualJ_le_Phi admissible_uniform hw (continuous_optV hw hwM).measurable
      (M := Real.exp M * Real.exp M) (fun x => (hwM x).trans hMN) (abs_optV_le hw hwM)
  have hne : A.Nonempty := ⟨_, fun _ => 0, measurable_const, fun x => by simpa using hM0, rfl⟩
  set K := Real.exp M * Real.exp M with hK
  set c := Real.exp (-(3 * K)) / 4 with hc
  have hc0 : 0 < c := by positivity
  have h1 : ∀ n : ℕ, ∃ w : ℝ → ℝ, Measurable w ∧ (∀ x, |w x| ≤ M) ∧
      sSup A - c / 4 * ((1 / 2) ^ n) ^ 2 < dualJ w (optV w) := by
    intro n
    obtain ⟨r, ⟨w, hw, hwM, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne
      (show sSup A - c / 4 * ((1 / 2) ^ n) ^ 2 < sSup A from sub_lt_self _ (by positivity))
    exact ⟨w, hw, hwM, hr⟩
  choose g hg hgM hgS using h1
  obtain ⟨u, hu, huM, φ, hφm, hφ⟩ := exists_ae_limit (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) hg hgM (by
    intro N n m hn hm
    refine integral_abs_le_of_sq (φ := fun x => g n x - g m x) ((hg n).sub (hg m)) (K := 2 * M) (fun x => ?_)
      (by positivity) ?_
    · have a1 := abs_le.1 (hgM n x)
      have a2 := abs_le.1 (hgM m x)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h2 := dualJ_gap (M := K) (hg n) (hg m) (continuous_optV (hg n) (hgM n)).measurable
        (continuous_optV (hg m) (hgM m)).measurable (fun x => (hgM n x).trans hMN)
        (fun x => (hgM m x).trans hMN) (abs_optV_le (hg n) (hgM n)) (abs_optV_le (hg m) (hgM m))
      rw [← hc] at h2
      have hwm : Measurable fun x => (g n x + g m x) / 2 := ((hg n).add (hg m)).div_const 2
      have hwM : ∀ x, |(g n x + g m x) / 2| ≤ M := fun x => by
        have a1 := abs_le.1 (hgM n x)
        have a2 := abs_le.1 (hgM m x)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h3 := dualJ_le_optV (v := fun x => (optV (g n) x + optV (g m) x) / 2) (N := K) hwm hwM
        (((continuous_optV (hg n) (hgM n)).measurable.add
          (continuous_optV (hg m) (hgM m)).measurable).div_const 2) (fun x => by
          have a1 := abs_le.1 (abs_optV_le (hg n) (hgM n) x)
          have a2 := abs_le.1 (abs_optV_le (hg m) (hgM m) x)
          exact abs_le.2 ⟨by linarith, by linarith⟩)
      have h4 : dualJ _ _ ≤ sSup A := le_csSup hbdd ⟨_, hwm, hwM, rfl⟩
      have hp : ∀ k, N ≤ k → c / 4 * ((1 / 2 : ℝ) ^ k) ^ 2 ≤ c / 4 * ((1 / 2) ^ N) ^ 2 := fun k hk =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) 2) (by positivity)
      have h5 := hp n hn
      have h6 := hp m hm
      have h7 := hgS n
      have h8 := hgS m
      have h9 : c * ∫ x in Set.Icc (0 : ℝ) 1, (g n x - g m x) ^ 2 ≤ c * (((1 / 2 : ℝ) ^ N) ^ 2 / 2) := by
        linarith
      exact le_of_mul_le_mul_left h9 hc0)
  refine ⟨u, hu, huM, fun w hw hwM => ?_⟩
  have h2 := tendsto_dualJ (fun n => hg (φ n)) (fun n => hgM (φ n)) hu huM hφ
  have h3 : Tendsto (fun n => sSup A - c / 4 * ((1 / 2) ^ φ n) ^ 2) atTop (𝓝 (sSup A - c / 4 * 0 ^ 2)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hφm.tendsto_atTop).pow 2).const_mul
      _).const_sub _
  have h4 := le_of_tendsto_of_tendsto' h3 h2 fun n => (hgS (φ n)).le
  have h5 : dualJ w (optV w) ≤ sSup A := le_csSup hbdd ⟨w, hw, hwM, rfl⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h4
  exact h5.trans h4

end AntimagicTrees
