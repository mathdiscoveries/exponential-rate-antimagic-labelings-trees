/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GridDensity
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.UniformSums
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Forms

/-!
# The laws of the sums of labels

For labels with the grid density of the minimizer, and for independent uniform labels, `m` times the probability of
the value `k` of the sum is at most the limit density at the points of the interval `[(k-1)/m, k/m]` up to a small
error, if `m` is large (Section 4 of the written proof). Only the upper bound is needed.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology intervalIntegral
open scoped Classical

/-- A continuous function that vanishes outside `[0, a]` is uniformly continuous. -/
theorem uniform_of_support {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) (h0 : ∀ s, s ∉ Set.Icc (0 : ℝ) a → f s = 0)
    {η : ℝ} (hη : 0 < η) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → ∀ s s' : ℝ, |s - s'| ≤ 1 / m → |f s - f s'| ≤ η := by
  have h1 : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc h0
  obtain ⟨ε, hε, h2⟩ := Metric.uniformContinuous_iff_le.1 (h1.uniformContinuous_of_continuous hf) η hη
  refine ⟨⌈1 / ε⌉₊, fun m hm hm1 s s' hs => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  have h3 : 1 / (m : ℝ) ≤ ε := by
    have h4 : 1 / ε ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hε] at h4
    rw [div_le_iff₀ hm']
    linarith
  have h4 := h2 (a := s) (b := s') (by rw [Real.dist_eq]; exact hs.trans h3)
  rwa [Real.dist_eq] at h4

/-- The interval of the value `k`. -/
theorem mem_cell_sub {m : ℕ} (hm : 1 ≤ m) {k i : ℕ} (hik : i + 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m)) :
    ((k : ℝ) - 1) / m - x ∈ Set.Icc (((k - i - 2 : ℕ) : ℝ) / m) (((k - i - 2 + 1 : ℕ) : ℝ) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((k - i - 2 : ℕ) : ℝ) = k - i - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  obtain ⟨h2, h3⟩ := hx
  push_cast [h1] at h2 h3 ⊢
  constructor
  · have : ((k : ℝ) - i - 2) / m = (k - 1) / m - (i + 1) / m := by ring
    linarith
  · have : ((k : ℝ) - i - 2 + 1) / m = (k - 1) / m - i / m := by ring
    linarith

/-- Two points of the interval of `k` are close. -/
theorem abs_sub_cell_le {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m)) :
    |((k : ℝ) - 1) / m - s| ≤ 1 / m := by
  have h1 : (k : ℝ) / m = (k - 1) / m + 1 / m := by ring
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, (by positivity : (0 : ℝ) ≤ 1 / m)]

/-- An upper bound for a sum over the cells by an integral over `[0, 1]`. -/
theorem sum_le_integral_cells {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (c : ℕ → ℝ)
    (hc : ∀ i < m, ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m), c i ≤ f x) :
    (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, c i ≤ ∫ x in (0 : ℝ)..1, f x := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) / m) (n := m) fun j _ => hf _ _
  rw [Nat.cast_zero, zero_div, div_self hm'] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (IsPotential.cell_le (m := m) i)
    (intervalIntegrable_const (c := c i)) (hf _ _) (hc i (Finset.mem_range.1 hi))
  rwa [intervalIntegral.integral_const, smul_eq_mul, IsPotential.cell_length hm, one_div] at h2

variable {u v : ℝ → ℝ} {M : ℝ}

namespace IsPotential

variable (h : IsPotential u v M)
include h

/-- The integrand of the sum density is integrable. -/
theorem integrable_slice (s : ℝ) : Integrable fun x => prodDensity u v x (s - x) := by
  have h1 : (fun x => prodDensity u v x (s - x)) =
      (Set.Icc (0 : ℝ) 1 ∩ Set.Icc (s - 1) s).indicator fun x => smoothDensity u v x (s - x) := by
    funext x
    by_cases h2 : x ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Icc (s - 1) s
    · rw [Set.indicator_of_mem h2, prodDensity_of_mem h2.1 ⟨by linarith [h2.2.2], by linarith [h2.2.1]⟩]; rfl
    · rw [Set.indicator_of_notMem h2, prodDensity_of_notMem fun h3 => h2 ⟨h3.1, by linarith [h3.2.2], by linarith [h3.2.1]⟩]
  rw [h1]
  refine IntegrableOn.integrable_indicator ?_ (measurableSet_Icc.inter measurableSet_Icc)
  have h3 : Continuous fun x => smoothDensity u v x (s - x) :=
    h.continuous_smooth.comp (continuous_id.prodMk (continuous_const.sub continuous_id))
  exact (h3.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.inter_subset_left

theorem sumDensity_eq_integral (s : ℝ) :
    sumDensity (prodDensity u v) s = ∫ x in (0 : ℝ)..1, prodDensity u v x (s - x) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, sumDensity]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  exact prodDensity_of_notMem fun h' => hx h'.1

theorem sumDensity_eq_zero {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) 2) : sumDensity (prodDensity u v) s = 0 := by
  rw [sumDensity]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => prodDensity_of_notMem fun h' => hs ?_)
  exact ⟨by linarith [h'.1.1, h'.2.1], by linarith [h'.1.2, h'.2.2]⟩

/-- An upper bound, for large `m`, for the law of the sum of two labels with the grid density. -/
theorem grid_sum_le {η : ℝ} (hη : 0 < η) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → ∀ k : ℕ,
    ∀ s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m),
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (if (i : ℕ) + 1 + ((j : ℕ) + 1) = k then grid u v m i j else 0) ≤
        sumDensity (prodDensity u v) s + η := by
  obtain ⟨m₁, hm₁⟩ := h.grid_close (half_pos hη)
  obtain ⟨m₂, hm₂⟩ := uniform_of_support h.continuous_sumDensity 2 (fun s hs => h.sumDensity_eq_zero hs) (half_pos hη)
  refine ⟨m₁ + m₂, fun m hm hm1 k s hs => ?_⟩
  have h1 := hm₂ m (by omega) hm1 _ s (abs_sub_cell_le hm1 hs)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  have h2 := sum_le_integral_cells hm1 (f := fun x => prodDensity u v x (((k : ℝ) - 1) / m - x))
    (fun a b => (h.integrable_slice _).intervalIntegrable)
    (fun i => if i + 2 ≤ k ∧ k - i - 2 < m then cellMean u v m i (k - i - 2) - η / 2 else 0) fun i hi x hx => by
      split_ifs with h3
      · have h4 := mem_cell_sub hm1 h3.1 hx
        have h5 := hm₁ m (by omega) hm1 i (k - i - 2) hi h3.2 x hx _ h4
        rw [prodDensity_of_mem (cell_subset hm1 hi hx) (cell_subset hm1 h3.2 h4)]
        have := (abs_le.1 h5).2
        rw [smoothDensity] at this
        linarith
      · by_cases h6 : x ∈ Set.Icc (0 : ℝ) 1 ∧ ((k : ℝ) - 1) / m - x ∈ Set.Icc (0 : ℝ) 1
        · rw [prodDensity_of_mem h6.1 h6.2]; exact (Real.exp_pos _).le
        · rw [prodDensity_of_notMem h6]
  rw [← h.sumDensity_eq_integral] at h2
  have h3 : ∀ i : Fin m, (∑ j : Fin m, if (i : ℕ) + 1 + ((j : ℕ) + 1) = k then grid u v m i j else 0) ≤
      (if (i : ℕ) + 2 ≤ k ∧ k - i - 2 < m then cellMean u v m i (k - i - 2) - η / 2 else 0) + η / 2 := by
    intro i
    by_cases h4 : (i : ℕ) + 2 ≤ k ∧ k - i - 2 < m
    · rw [ite_eq_left h4, Finset.sum_eq_single (⟨k - i - 2, h4.2⟩ : Fin m)]
      · rw [ite_eq_left (by simp only; omega), grid]; linarith
      · intro j _ hj
        rw [ite_eq_right fun h5 => hj (Fin.ext (by simp only; omega))]
      · exact fun h5 => absurd (Finset.mem_univ _) h5
    · rw [ite_eq_right h4, Finset.sum_eq_zero fun j _ => ite_eq_right fun h5 => h4 ⟨by omega, by have := j.2; omega⟩]
      linarith
  have h4 : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (if (i : ℕ) + 1 + ((j : ℕ) + 1) = k then grid u v m i j else 0) ≤
      (m : ℝ)⁻¹ * (∑ i : Fin m, (if (i : ℕ) + 2 ≤ k ∧ k - i - 2 < m then cellMean u v m i (k - i - 2) - η / 2 else 0) +
        m * (η / 2)) := by
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => h3 i).trans_eq ?_) (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_range] at h2
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul] at h4
  linarith [(abs_le.1 h1).2]

end IsPotential

section Uniform

variable {I : Type*} [Fintype I] {m : ℕ}

/-- The expectation of a function of two labels. -/
theorem uE_two (hm : 1 ≤ m) {a b : I} (hab : a ≠ b) (f : Fin m → Fin m → ℝ) :
    uE (fun X : I → Fin m => f (X a) (X b)) = (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i, ∑ j, f i j) := by
  have hp := isProb_unif (I := I) hm
  have h1 : avg (fun (_ : I) (_ : Fin m) => (m : ℝ)⁻¹) b (fun X => f (X a) (X b)) = fun X =>
      (m : ℝ)⁻¹ * ∑ j, f (X a) j := by
    funext X
    simp only [avg, Function.update_self, Function.update_of_ne hab, ← Finset.mul_sum]
  have h2 : avg (fun (_ : I) (_ : Fin m) => (m : ℝ)⁻¹) a (fun X => (m : ℝ)⁻¹ * ∑ j, f (X a) j) = fun _ =>
      (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i, ∑ j, f i j) := by
    funext X
    simp only [avg, Function.update_self, ← Finset.mul_sum]
  rw [uE, ← pE_avg hp b, h1, ← pE_avg hp a, h2]
  exact pE_const hp _

/-- The recursion for the law of a sum. -/
theorem uE_val_succ (hm : 1 ≤ m) {S : Finset I} {c : I} (hc : c ∈ S) (k : ℕ) :
    uE (fun X : I → Fin m => if val S X = k then (1 : ℝ) else 0) = (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
      if i + 1 ≤ k then uE (fun X : I → Fin m => if val (S.erase c) X = k - (i + 1) then (1 : ℝ) else 0) else 0 := by
  have hp := isProb_unif (I := I) hm
  rw [uE, ← pE_avg hp c]
  have h1 : avg (fun (_ : I) (_ : Fin m) => (m : ℝ)⁻¹) c (fun X => if val S X = k then (1 : ℝ) else 0) = fun X =>
      (m : ℝ)⁻¹ * ∑ i : Fin m, if (i : ℕ) + 1 ≤ k then (if val (S.erase c) X = k - (i + 1) then (1 : ℝ) else 0) else 0 := by
    funext X
    rw [avg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_update_of_mem hc]
    congr 1
    by_cases h2 : (i : ℕ) + 1 ≤ k
    · rw [ite_eq_left h2]
      exact if_congr (by omega) rfl rfl
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  rw [h1]
  have h2 := uE_mul_left (I := I) (m := m) (m : ℝ)⁻¹ fun X => ∑ i : Fin m,
    if (i : ℕ) + 1 ≤ k then (if val (S.erase c) X = k - (i + 1) then (1 : ℝ) else 0) else 0
  rw [uE, uE] at h2
  rw [h2, Finset.sum_range]
  congr 1
  have h3 := uE_sum (I := I) (m := m) (Finset.univ : Finset (Fin m)) fun i X =>
    if (i : ℕ) + 1 ≤ k then (if val (S.erase c) X = k - (i + 1) then (1 : ℝ) else 0) else 0
  rw [uE] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h2 : (i : ℕ) + 1 ≤ k
  · simp only [h2, ite_true]
  · simp only [h2, ite_false]; exact uE_const hm 0

/-- An upper bound, for large `m`, for the law of the sum of `d + 1` independent uniform labels. -/
theorem uniform_sum_le (d : ℕ) {η : ℝ} (hη : 0 < η) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m →
    ∀ {I : Type} [Fintype I] (S : Finset I), S.card = d + 1 → ∀ k : ℕ,
    ∀ s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m),
      (m : ℝ) * uE (fun X : I → Fin m => if val S X = k then (1 : ℝ) else 0) ≤ uniformSum (d + 1) s + η := by
  induction d generalizing η with
  | zero =>
    refine ⟨0, fun m _ hm1 I _ S hS k s hs => ?_⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hS
    have h0 := (uniformSum_basic 0).2.1 s
    by_cases h1 : 1 ≤ k ∧ k ≤ m
    · have h2 := uE_val_le hm1 (Finset.singleton_nonempty c) k
      have h3 : uniformSum (0 + 1) s = 1 := by
        have h4 : s ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨le_trans ?_ hs.1, hs.2.trans ?_⟩
          · have : (1 : ℝ) ≤ k := by exact_mod_cast h1.1
            exact div_nonneg (by linarith) hm'.le
          · rw [div_le_one hm']; exact_mod_cast h1.2
        exact Set.indicator_of_mem h4 _
      have h4 := mul_le_mul_of_nonneg_left h2 hm'.le
      rw [mul_inv_cancel₀ hm'.ne'] at h4
      rw [h3]; linarith
    · have h2 : (fun X : I → Fin m => if val {c} X = k then (1 : ℝ) else 0) = fun _ => 0 := by
        funext X
        refine ite_eq_right fun h3 => h1 ?_
        rw [val, Finset.sum_singleton] at h3
        have := (X c).2
        omega
      rw [h2, uE_const hm1]
      linarith
  | succ d ih =>
    obtain ⟨m₁, hm₁⟩ := ih (half_pos hη)
    obtain ⟨h5, h6, -, h8, -⟩ := uniformSum_basic d
    obtain ⟨m₂, hm₂⟩ := uniform_of_support (continuous_uniformSum d) _ (uniformSum_basic (d + 1)).2.2.2.1 (half_pos hη)
    refine ⟨m₁ + m₂, fun m hm hm1 I _ S hS k s hs => ?_⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
    obtain ⟨c, hc⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hS' : (S.erase c).card = d + 1 := by rw [Finset.card_erase_of_mem hc]; omega
    have h1 := hm₂ m (by omega) hm1 _ s (abs_sub_cell_le hm1 hs)
    obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, U = fun k => uE (fun X : I → Fin m => if val (S.erase c) X = k then (1 : ℝ) else 0) :=
      ⟨_, rfl⟩
    have hU0 : ∀ k, 0 ≤ U k := fun k => by
      rw [hU]; exact uE_nonneg hm1 fun X => by split_ifs <;> norm_num
    have h2 := sum_le_integral_cells hm1 (f := fun x => uniformSum (d + 1) (((k : ℝ) - 1) / m - x))
      (fun a b => (h5.comp_sub_left _).intervalIntegrable)
      (fun i => if i + 1 ≤ k then m * U (k - (i + 1)) - η / 2 else 0) fun i hi x hx => by
        split_ifs with h3
        · by_cases h4 : i + 2 ≤ k
          · have h7 := mem_cell_sub hm1 h4 hx
            have h9 := hm₁ m (by omega) hm1 (S.erase c) hS' (k - (i + 1)) _ (by
              have e1 : ((k - (i + 1) : ℕ) : ℝ) - 1 = ((k - i - 2 : ℕ) : ℝ) := by
                rw [show k - (i + 1) = k - i - 2 + 1 by omega]; push_cast; ring
              have e2 : k - i - 2 + 1 = k - (i + 1) := by omega
              rw [e1, ← e2]
              exact h7)
            rw [hU]; linarith
          · have h7 : k - (i + 1) = 0 := by omega
            have h9 : U 0 = 0 := by
              rw [hU]
              have : (fun X : I → Fin m => if val (S.erase c) X = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
                funext X
                refine ite_eq_right fun h3 => ?_
                obtain ⟨c', hc'⟩ : (S.erase c).Nonempty := Finset.card_pos.1 (by omega)
                have := Finset.single_le_sum (f := fun c => (X c : ℕ) + 1) (fun _ _ => Nat.zero_le _) hc'
                rw [val] at h3
                omega
              simp only [this]
              exact uE_const hm1 0
            rw [h7, h9]
            linarith [h6 (((k : ℝ) - 1) / m - x)]
        · exact h6 _
    have h3 : ∫ x in (0 : ℝ)..1, uniformSum (d + 1) (((k : ℝ) - 1) / m - x) = uniformSum (d + 2) (((k : ℝ) - 1) / m) := rfl
    rw [h3] at h2
    rw [uE_val_succ hm1 hc k, ← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul]
    have h4 : ∑ i ∈ Finset.range m, (if i + 1 ≤ k then U (k - (i + 1)) else 0) ≤
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (if i + 1 ≤ k then m * U (k - (i + 1)) - η / 2 else 0) + η / 2 := by
      have h7 : ∑ i ∈ Finset.range m, (if i + 1 ≤ k then U (k - (i + 1)) else 0) ≤
          (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, ((if i + 1 ≤ k then m * U (k - (i + 1)) - η / 2 else 0) + η / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul]
        · positivity
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, ← mul_assoc _ (m : ℝ),
        inv_mul_cancel₀ hm'.ne', one_mul] at h7
      exact h7
    rw [hU] at h4 h2
    have h5 := (abs_le.1 h1).2
    have e : d + 1 + 1 = d + 2 := rfl
    rw [e]
    simp only at h2 h4 ⊢
    linarith

end Uniform

end AntimagicTrees
