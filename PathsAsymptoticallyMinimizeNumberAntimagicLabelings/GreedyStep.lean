/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# One step of the random greedy process

This is the calculation behind Lemma 3.1 of the written proof. Options are sets of vertices with weights. One
option is chosen with probability proportional to its weight, all options that meet it are removed, and the
weights of the others are multiplied by a factor. This factor would make up for the loss in the mean, up to a
quadratic error, if every vertex `u` were used with probability `drop u`. The true probability is `hit u`, and the
differences enter the error (`drift_term`).

The written proof controls the largest deviation of the degrees. Here the sum of the squares of the deviations
is controlled, which needs no stopping time.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The first two terms of the expansion of `∏ (1 + h u)`. -/
theorem one_add_sum_le_prod {V : Type*} (σ : Finset V) (h : V → ℝ) (h0 : ∀ u ∈ σ, 0 ≤ h u) :
    1 + ∑ u ∈ σ, h u ≤ ∏ u ∈ σ, (1 + h u) := by
  induction σ using Finset.induction_on with
  | empty => simp
  | insert u σ hu ih =>
    rw [Finset.sum_insert hu, Finset.prod_insert hu]
    have h1 := ih fun v hv => h0 v (Finset.mem_insert_of_mem hv)
    have h2 := h0 u (Finset.mem_insert_self _ _)
    have h3 : 0 ≤ ∑ v ∈ σ, h v := Finset.sum_nonneg fun v hv => h0 v (Finset.mem_insert_of_mem hv)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + h u), mul_nonneg h2 h3]

/-- The product of the factors `(1 - h u)⁻¹` differs from `1 + ∑ h u` by a quadratic error. -/
theorem prod_inv_bounds {V : Type*} (σ : Finset V) (h : V → ℝ) {a : ℝ} (h0 : ∀ u ∈ σ, 0 ≤ h u)
    (hsum : ∑ u ∈ σ, h u ≤ a) (ha : a ≤ 1 / 4) :
    1 + ∑ u ∈ σ, h u ≤ ∏ u ∈ σ, (1 - h u)⁻¹ ∧
      ∏ u ∈ σ, (1 - h u)⁻¹ ≤ 1 + ∑ u ∈ σ, h u + 5 * a ^ 2 := by
  have hle : ∀ u ∈ σ, h u ≤ a := fun u hu => (Finset.single_le_sum h0 hu).trans hsum
  have hs0 : 0 ≤ ∑ u ∈ σ, h u := Finset.sum_nonneg h0
  constructor
  · have h1 : ∀ u ∈ σ, 1 + h u ≤ (1 - h u)⁻¹ := fun u hu => by
      have := h0 u hu
      have := hle u hu
      rw [← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    exact (one_add_sum_le_prod σ h h0).trans
      (Finset.prod_le_prod₀ (fun u hu => by linarith [h0 u hu]) h1)
  · have h1 : ∀ u ∈ σ, (1 - h u)⁻¹ ≤ Real.exp (h u + 2 * h u ^ 2) := fun u hu => by
      have h2 := h0 u hu
      have h3 := hle u hu
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [mul_nonneg h2 h2, mul_nonneg (mul_nonneg h2 h2) (by linarith : 0 ≤ 1 / 4 - h u)]
    have h2 : ∏ u ∈ σ, (1 - h u)⁻¹ ≤ Real.exp (∑ u ∈ σ, (h u + 2 * h u ^ 2)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun u hu => inv_nonneg.2 (by linarith [hle u hu])) h1
    refine h2.trans ?_
    have h3 : ∑ u ∈ σ, h u ^ 2 ≤ (∑ u ∈ σ, h u) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum h0 hu) (h0 u hu)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    set H := ∑ u ∈ σ, h u
    set Q := ∑ u ∈ σ, h u ^ 2
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun u _ => sq_nonneg _
    have hHa : H ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hs0 hsum 2
    set x := H + 2 * Q with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 3 / 2 * a := by nlinarith
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; linarith))).2
    have h5 : x ^ 2 ≤ 9 / 4 * a ^ 2 := by nlinarith
    linarith

/-- The data of one step: the live options, the vertices they use, their weights, the availabilities, the target
degrees, the live vertices, and the constants. -/
structure StepData (V E : Type*) where
  /-- The live options. -/
  opts : Finset E
  /-- The vertices of an option. -/
  supp : E → Finset V
  /-- The weight of an option. -/
  wt : E → ℝ
  /-- The availability of a vertex, a number used to reweight the options. -/
  av : V → ℝ
  /-- The target degree of a vertex. -/
  tgt : V → ℝ
  /-- The live vertices. -/
  U : Finset V
  /-- The number of rows. -/
  R : ℝ
  /-- A bound for all local quantities. -/
  K : ℝ
  /-- A bound for the number of vertices of an option. -/
  r : ℝ

namespace StepData

variable {V E : Type*} (S : StepData V E)

/-- The total weight. -/
def W : ℝ := ∑ e ∈ S.opts, S.wt e

/-- The total weight of the options at a vertex. -/
def load (u : V) : ℝ := ∑ e ∈ S.opts, if u ∈ S.supp e then S.wt e else 0

/-- The normalized degree of a vertex. -/
def deg (u : V) : ℝ := S.av u * S.load u

/-- The relative change of the availability in this step. -/
def drop (u : V) : ℝ := S.tgt u / (S.R * S.av u)

/-- The probability that an option is chosen. -/
def prob (e : E) : ℝ := S.wt e / S.W

/-- The probability that a vertex is used in this step. -/
def hit (u : V) : ℝ := S.load u / S.W

/-- The factor by which the weight of a surviving set of vertices grows. -/
def growth (σ : Finset V) : ℝ := ∏ u ∈ σ, (1 - S.drop u)⁻¹

/-- The error scale `r K / R`. -/
def a : ℝ := S.r * S.K / S.R

/-- The bounds that hold as long as the process is in a good state. -/
structure Valid : Prop where
  wt_nonneg : ∀ e, 0 ≤ S.wt e
  one_le_R : 1 ≤ S.R
  two_le_K : 2 ≤ S.K
  one_le_r : 1 ≤ S.r
  av_pos : ∀ u, 0 < S.av u
  av_le : ∀ u, S.av u ≤ 1
  inv_av_le : ∀ u, (S.av u)⁻¹ ≤ S.K
  tgt_nonneg : ∀ u, 0 ≤ S.tgt u
  tgt_le : ∀ u, S.tgt u ≤ 1
  supp_sub : ∀ e ∈ S.opts, S.supp e ⊆ S.U
  card_supp : ∀ e, ((S.supp e).card : ℝ) ≤ S.r
  load_le : ∀ u, 2 * S.load u ≤ S.K
  pair_le : ∀ u v, u ≠ v →
    2 * ∑ e ∈ S.opts, (if u ∈ S.supp e ∧ v ∈ S.supp e then S.wt e else 0) ≤ S.K / S.R
  card_U : (S.U.card : ℝ) ≤ S.K * S.R
  W_ge : S.R ≤ 2 * S.W
  W_le : S.W ≤ 2 * S.R
  a_le : S.a ≤ 1 / 4

variable {S}

namespace Valid

variable (hS : S.Valid)
include hS

theorem R_pos : 0 < S.R := lt_of_lt_of_le one_pos hS.one_le_R

theorem K_pos : 0 < S.K := lt_of_lt_of_le two_pos hS.two_le_K

theorem r_pos : 0 < S.r := lt_of_lt_of_le one_pos hS.one_le_r

theorem W_pos : 0 < S.W := by linarith [hS.R_pos, hS.W_ge]

theorem a_nonneg : 0 ≤ S.a := div_nonneg (mul_nonneg hS.r_pos.le hS.K_pos.le) hS.R_pos.le

theorem prob_nonneg (e : E) : 0 ≤ S.prob e := div_nonneg (hS.wt_nonneg e) hS.W_pos.le

theorem sum_prob : ∑ e ∈ S.opts, S.prob e = 1 := by
  simp only [prob]
  rw [← Finset.sum_div]
  exact div_self hS.W_pos.ne'

theorem load_nonneg (u : V) : 0 ≤ S.load u :=
  Finset.sum_nonneg fun e _ => by split_ifs <;> [exact hS.wt_nonneg e; exact le_rfl]

theorem hit_nonneg (u : V) : 0 ≤ S.hit u := div_nonneg (hS.load_nonneg u) hS.W_pos.le

omit hS in
theorem hit_eq (u : V) : S.hit u = ∑ e ∈ S.opts, if u ∈ S.supp e then S.prob e else 0 := by
  rw [hit, load, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · exact zero_div _

theorem hit_le (u : V) : S.hit u ≤ S.K / S.R := by
  rw [hit, div_le_div_iff₀ hS.W_pos hS.R_pos]
  have h1 := hS.load_le u
  have h2 := hS.W_ge
  have h3 := hS.K_pos
  have h4 := hS.load_nonneg u
  have h5 := hS.W_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_le_mul_of_nonneg_right h1 h5.le]

theorem drop_nonneg (u : V) : 0 ≤ S.drop u :=
  div_nonneg (hS.tgt_nonneg u) (mul_nonneg hS.R_pos.le (hS.av_pos u).le)

theorem drop_le (u : V) : S.drop u ≤ S.K / S.R := by
  have h1 := hS.inv_av_le u
  have h2 : S.drop u = S.tgt u * (S.av u)⁻¹ / S.R := by
    have := (hS.av_pos u).ne'
    have := hS.R_pos.ne'
    rw [drop]
    field_simp
  rw [h2]
  refine div_le_div_of_nonneg_right ?_ hS.R_pos.le
  exact (mul_le_of_le_one_left (inv_nonneg.2 (hS.av_pos u).le) (hS.tgt_le u)).trans h1

theorem sum_le_a {σ : Finset V} (hσ : (σ.card : ℝ) ≤ S.r) {f : V → ℝ} (hf : ∀ u, f u ≤ S.K / S.R) :
    ∑ u ∈ σ, f u ≤ S.a := by
  refine (Finset.sum_le_sum fun u _ => hf u).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, a, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hσ (div_nonneg hS.K_pos.le hS.R_pos.le)

theorem growth_bounds {σ : Finset V} (hσ : (σ.card : ℝ) ≤ S.r) :
    1 + ∑ u ∈ σ, S.drop u ≤ S.growth σ ∧ S.growth σ ≤ 1 + ∑ u ∈ σ, S.drop u + 5 * S.a ^ 2 :=
  prod_inv_bounds σ _ (fun u _ => hS.drop_nonneg u) (hS.sum_le_a hσ hS.drop_le) hS.a_le

theorem one_le_growth {σ : Finset V} (hσ : (σ.card : ℝ) ≤ S.r) : 1 ≤ S.growth σ := by
  have h1 : 0 ≤ ∑ u ∈ σ, S.drop u := Finset.sum_nonneg fun u _ => hS.drop_nonneg u
  linarith [(hS.growth_bounds hσ).1]

theorem growth_le {σ : Finset V} (hσ : (σ.card : ℝ) ≤ S.r) : S.growth σ ≤ 1 + 3 * S.a := by
  have h1 := (hS.growth_bounds hσ).2
  have h2 := hS.sum_le_a hσ hS.drop_le
  have h3 := hS.a_le
  have h4 := hS.a_nonneg
  nlinarith

/-- The probability that a set of vertices survives, up to a quadratic error. -/
theorem survive_bounds {σ : Finset V} (hσ : (σ.card : ℝ) ≤ S.r) :
    1 - ∑ u ∈ σ, S.hit u ≤ ∑ e ∈ S.opts, (if Disjoint σ (S.supp e) then S.prob e else 0) ∧
      ∑ e ∈ S.opts, (if Disjoint σ (S.supp e) then S.prob e else 0) ≤ 1 - ∑ u ∈ σ, S.hit u + S.a ^ 2 := by
  have h1 : ∑ u ∈ σ, S.hit u = ∑ e ∈ S.opts, S.prob e * (σ.filter fun u => u ∈ S.supp e).card := by
    simp only [hit_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdis : ∀ e, Disjoint σ (S.supp e) ↔ (σ.filter fun u => u ∈ S.supp e).card = 0 := fun e => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.disjoint_left]
  constructor
  · rw [sub_le_iff_le_add, ← hS.sum_prob, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h2 := hS.prob_nonneg e
    split_ifs with h
    · have : (0 : ℝ) ≤ (σ.filter fun u => u ∈ S.supp e).card := by positivity
      nlinarith
    · have : (1 : ℝ) ≤ (σ.filter fun u => u ∈ S.supp e).card := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h' => h ((hdis e).2 h')
      nlinarith
  · -- the pairs of vertices that are used at the same time
    have h2 : ∑ e ∈ S.opts, ∑ u ∈ σ, ∑ v ∈ σ.erase u,
        (if u ∈ S.supp e ∧ v ∈ S.supp e then S.prob e else 0) ≤ S.a ^ 2 := by
      rw [Finset.sum_comm]
      have h3 : ∀ u ∈ σ, ∑ e ∈ S.opts, ∑ v ∈ σ.erase u,
          (if u ∈ S.supp e ∧ v ∈ S.supp e then S.prob e else 0) ≤ S.r * (S.K / S.R ^ 2) := by
        intro u _
        rw [Finset.sum_comm]
        have h4 : ∀ v ∈ σ.erase u, ∑ e ∈ S.opts,
            (if u ∈ S.supp e ∧ v ∈ S.supp e then S.prob e else 0) ≤ S.K / S.R ^ 2 := by
          intro v hv
          have h5 := hS.pair_le u v (Finset.ne_of_mem_erase hv).symm
          have h6 : ∑ e ∈ S.opts, (if u ∈ S.supp e ∧ v ∈ S.supp e then S.prob e else 0) =
              (∑ e ∈ S.opts, (if u ∈ S.supp e ∧ v ∈ S.supp e then S.wt e else 0)) / S.W := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs
            · rfl
            · exact (zero_div _).symm
          rw [h6, div_le_div_iff₀ hS.W_pos (by have := hS.R_pos; positivity)]
          have h7 := hS.R_pos
          rw [le_div_iff₀ h7] at h5
          have h8 := hS.W_ge
          have h9 := hS.K_pos
          nlinarith [mul_le_mul_of_nonneg_right h5 h7.le, mul_le_mul_of_nonneg_left h8 h9.le]
        refine (Finset.sum_le_sum h4).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hS.K_pos.le (sq_nonneg _))
        exact le_trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)) hσ
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h10 := hS.R_pos
      have h11 := hS.K_pos
      have h12 := hS.r_pos
      calc (σ.card : ℝ) * (S.r * (S.K / S.R ^ 2)) ≤ S.r * (S.r * (S.K / S.R ^ 2)) :=
            mul_le_mul_of_nonneg_right hσ (by positivity)
        _ = S.r ^ 2 * S.K * 1 / S.R ^ 2 := by ring
        _ ≤ S.r ^ 2 * S.K * S.K / S.R ^ 2 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            linarith [hS.two_le_K]
        _ = S.a ^ 2 := by rw [a]; ring
    have h13 : ∑ e ∈ S.opts, (if Disjoint σ (S.supp e) then S.prob e else 0) + ∑ u ∈ σ, S.hit u ≤
        ∑ e ∈ S.opts, S.prob e + ∑ e ∈ S.opts, ∑ u ∈ σ, ∑ v ∈ σ.erase u,
        (if u ∈ S.supp e ∧ v ∈ S.supp e then S.prob e else 0) := by
      rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      set c := (σ.filter fun u => u ∈ S.supp e).card with hc
      have h14 : ∑ u ∈ σ, ∑ v ∈ σ.erase u, (if u ∈ S.supp e ∧ v ∈ S.supp e then S.prob e else 0) =
          S.prob e * (c * (c - 1)) := by
        have h15 : ∀ u ∈ σ, ∑ v ∈ σ.erase u, (if u ∈ S.supp e ∧ v ∈ S.supp e then S.prob e else 0) =
            if u ∈ S.supp e then S.prob e * (c - 1) else 0 := by
          intro u hu
          by_cases h16 : u ∈ S.supp e
          · simp only [h16, true_and, ite_true]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_erase,
              Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hu, h16⟩), Nat.cast_sub, Nat.cast_one, mul_comm]
            exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, h16⟩⟩
          · simp [h16]
        rw [Finset.sum_congr rfl h15, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [h14]
      have h17 := hS.prob_nonneg e
      by_cases h18 : Disjoint σ (S.supp e)
      · rw [ite_eq_left h18]
        have h19 : c = 0 := (hdis e).1 h18
        rw [h19]
        simp
      · rw [ite_eq_right h18]
        have h19 : (0 : ℝ) ≤ ((c : ℝ) - 1) ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg h17 h19]
    rw [hS.sum_prob] at h13
    linarith

/-- **The drift of one term**: growth times survival probability is one, up to the differences between the
drops and the hitting probabilities and a quadratic error. -/
theorem drift_term {σ : Finset V} (hσ : (σ.card : ℝ) ≤ S.r) :
    |S.growth σ * ∑ e ∈ S.opts, (if Disjoint σ (S.supp e) then S.prob e else 0) - 1| ≤
      ∑ u ∈ σ, |S.drop u - S.hit u| + 9 * S.a ^ 2 := by
  obtain ⟨h1, h2⟩ := hS.growth_bounds hσ
  obtain ⟨h3, h4⟩ := hS.survive_bounds hσ
  have h5 := hS.sum_le_a hσ hS.drop_le
  have h6 := hS.sum_le_a hσ hS.hit_le
  have h7 : 0 ≤ ∑ u ∈ σ, S.drop u := Finset.sum_nonneg fun u _ => hS.drop_nonneg u
  have h8 : 0 ≤ ∑ u ∈ σ, S.hit u := Finset.sum_nonneg fun u _ => hS.hit_nonneg u
  have h9 : |∑ u ∈ σ, S.drop u - ∑ u ∈ σ, S.hit u| ≤ ∑ u ∈ σ, |S.drop u - S.hit u| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have ha := hS.a_nonneg
  have ha' := hS.a_le
  set G := S.growth σ
  set q := ∑ e ∈ S.opts, (if Disjoint σ (S.supp e) then S.prob e else 0)
  set H := ∑ u ∈ σ, S.drop u
  set P := ∑ u ∈ σ, S.hit u
  have hq0 : 0 ≤ q := by linarith
  have hHP : H * P ≤ S.a ^ 2 := by nlinarith
  have hHP0 : 0 ≤ H * P := mul_nonneg h7 h8
  have key : |G * q - 1 - (H - P)| ≤ 9 * S.a ^ 2 := by
    rw [abs_le]
    constructor
    · have h10 : (1 + H) * (1 - P) ≤ G * q := by
        calc (1 + H) * (1 - P) ≤ (1 + H) * q := mul_le_mul_of_nonneg_left h3 (by linarith)
          _ ≤ G * q := mul_le_mul_of_nonneg_right h1 hq0
      nlinarith [sq_nonneg S.a]
    · have h10 : G * q ≤ (1 + H + 5 * S.a ^ 2) * (1 - P + S.a ^ 2) := by
        calc G * q ≤ (1 + H + 5 * S.a ^ 2) * q := mul_le_mul_of_nonneg_right h2 hq0
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h11 : 0 ≤ S.a ^ 2 := sq_nonneg _
      have h12 : S.a ^ 2 ≤ 1 / 16 := by nlinarith
      have h13 : S.a ^ 2 * S.a ^ 2 ≤ 1 / 16 * S.a ^ 2 := mul_le_mul_of_nonneg_right h12 h11
      have h14 : H * S.a ^ 2 ≤ 1 / 4 * S.a ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h11
      have h15 : 0 ≤ P * S.a ^ 2 := mul_nonneg h8 h11
      nlinarith
  have h16 : G * q - 1 = (G * q - 1 - (H - P)) + (H - P) := by ring
  rw [h16]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The change of one term in one step. -/
theorem change_term {σ : Finset V} (hσ : (σ.card : ℝ) ≤ S.r) (e : E) :
    |S.growth σ * (if Disjoint σ (S.supp e) then 1 else 0) - 1| ≤
      3 * S.a + ∑ u ∈ S.supp e, if u ∈ σ then 1 else 0 := by
  have h1 := hS.one_le_growth hσ
  have h2 := hS.growth_le hσ
  have h3 := hS.a_nonneg
  have h4 : (0 : ℝ) ≤ ∑ u ∈ S.supp e, if u ∈ σ then 1 else 0 :=
    Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
  split_ifs with h
  · rw [mul_one, abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.1 h
    have h5 : (1 : ℝ) ≤ ∑ u ∈ S.supp e, if u ∈ σ then 1 else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun u => if u ∈ σ then (1 : ℝ) else 0)
        (fun u _ => by split_ifs <;> norm_num) hu2)
      rw [ite_eq_left hu1]
    rw [mul_zero, zero_sub, abs_neg, abs_one]
    linarith

end Valid

end StepData

end AntimagicTrees
