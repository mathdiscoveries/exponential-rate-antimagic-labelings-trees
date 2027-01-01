/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyStep
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The mean change of the degrees in one step

The sum `Y` of the squares of the deviations of the normalized degrees from their targets grows in the mean by
at most a factor `1 + O(1/R)` and a term `O(1/R)`. Weighted sums of a bounded function over the live options change in
the mean only by `O(√(Y/R) + 1/R)`. This replaces the estimates (3.1) and (3.2) in the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

namespace StepData

variable {V E : Type*} (S : StepData V E)

/-- The value of `∑ c e` after the option `x` was chosen: the terms whose set `σ e` meets `x` are lost, the
others grow. -/
def next (c : E → ℝ) (σ : E → Finset V) (x : E) : ℝ :=
  ∑ e ∈ S.opts, c e * (S.growth (σ e) * if Disjoint (σ e) (S.supp x) then 1 else 0)

/-- The deviation of a degree from its target. -/
def dev (u : V) : ℝ := |S.deg u - S.tgt u|

/-- The relative deviation of the total weight. -/
def wdev : ℝ := |S.W - S.R| / S.R

/-- The sum of the squares of the deviations over the live vertices. -/
def Y : ℝ := ∑ u ∈ S.U, (S.deg u - S.tgt u) ^ 2

/-- The scale of the mean errors. -/
def y : ℝ := √(S.Y / S.R)

variable {S}

namespace Valid

variable (hS : S.Valid)
include hS

omit hS in
theorem Y_nonneg : 0 ≤ S.Y := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit hS in
theorem dev_nonneg (u : V) : 0 ≤ S.dev u := abs_nonneg _

theorem wdev_nonneg : 0 ≤ S.wdev := div_nonneg (abs_nonneg _) hS.R_pos.le

theorem deg_nonneg (u : V) : 0 ≤ S.deg u := mul_nonneg (hS.av_pos u).le (hS.load_nonneg u)

theorem deg_le (u : V) : 2 * S.deg u ≤ S.K := by
  have h1 := hS.load_le u
  have h2 : S.deg u ≤ S.load u := mul_le_of_le_one_left (hS.load_nonneg u) (hS.av_le u)
  linarith

/-- The mean change of a weighted sum over the live options. -/
theorem mean_change (c : E → ℝ) (σ : E → Finset V) (hσ : ∀ e, ((σ e).card : ℝ) ≤ S.r) :
    |∑ x ∈ S.opts, S.prob x * S.next c σ x - ∑ e ∈ S.opts, c e| ≤
      ∑ e ∈ S.opts, |c e| * (∑ u ∈ σ e, |S.drop u - S.hit u| + 9 * S.a ^ 2) := by
  have h1 : ∑ x ∈ S.opts, S.prob x * S.next c σ x = ∑ e ∈ S.opts, c e *
      (S.growth (σ e) * ∑ x ∈ S.opts, if Disjoint (σ e) (S.supp x) then S.prob x else 0) := by
    simp only [next, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have h2 : c e * (S.growth (σ e) * ∑ x ∈ S.opts, if Disjoint (σ e) (S.supp x) then S.prob x else 0) - c e =
      c e * (S.growth (σ e) * (∑ x ∈ S.opts, if Disjoint (σ e) (S.supp x) then S.prob x else 0) - 1) := by ring
  rw [h2, abs_mul]
  exact mul_le_mul_of_nonneg_left (hS.drift_term (hσ e)) (abs_nonneg _)

/-- The change of a weighted sum over the live options for a given choice. -/
theorem abs_change (c : E → ℝ) (σ : E → Finset V) (hσ : ∀ e, ((σ e).card : ℝ) ≤ S.r) (x : E) :
    |S.next c σ x - ∑ e ∈ S.opts, c e| ≤
      3 * S.a * (∑ e ∈ S.opts, |c e|) + ∑ u ∈ S.supp x, ∑ e ∈ S.opts, if u ∈ σ e then |c e| else 0 := by
  rw [next, ← Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have h2 : c e * (S.growth (σ e) * if Disjoint (σ e) (S.supp x) then 1 else 0) - c e =
      c e * (S.growth (σ e) * (if Disjoint (σ e) (S.supp x) then 1 else 0) - 1) := by ring
  rw [h2, abs_mul]
  refine (mul_le_mul_of_nonneg_left (hS.change_term (hσ e) x) (abs_nonneg _)).trans (le_of_eq ?_)
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring

/-- The difference between the drop of the availability and the hitting probability. -/
theorem drop_sub_hit_le (u : V) : |S.drop u - S.hit u| ≤ S.K ^ 2 / S.R * (S.dev u + S.wdev) := by
  have hR := hS.R_pos
  have hW := hS.W_pos
  have hav := hS.av_pos u
  have hK := hS.two_le_K
  have h1 : S.drop u - S.hit u =
      (S.av u)⁻¹ * ((S.tgt u - S.deg u) / S.R + S.deg u * ((S.W - S.R) / (S.R * S.W))) := by
    rw [drop, hit, deg]
    field_simp
    ring
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hav)]
  have h2 : |(S.tgt u - S.deg u) / S.R| = S.dev u / S.R := by
    rw [abs_div, abs_of_pos hR, abs_sub_comm, dev]
  have h3 : |S.deg u * ((S.W - S.R) / (S.R * S.W))| ≤ S.K * S.wdev / S.R := by
    rw [abs_mul, abs_of_nonneg (hS.deg_nonneg u), abs_div, abs_of_pos (mul_pos hR hW), wdev,
      ← mul_div_assoc, ← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := hS.deg_le u
    have h5 := hS.W_ge
    have h6 := hS.deg_nonneg u
    have h7 : S.deg u * S.R ≤ S.K * S.W := by nlinarith
    calc S.deg u * |S.W - S.R| * (S.R * S.R) = (S.deg u * S.R) * (|S.W - S.R| * S.R) := by ring
      _ ≤ (S.K * S.W) * (|S.W - S.R| * S.R) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  have hd := dev_nonneg (S := S) u
  have hw := hS.wdev_nonneg
  calc (S.av u)⁻¹ * |(S.tgt u - S.deg u) / S.R + S.deg u * ((S.W - S.R) / (S.R * S.W))|
      ≤ S.K * (S.dev u / S.R + S.K * S.wdev / S.R) := by
        refine mul_le_mul (hS.inv_av_le u) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by linarith)
        rw [h2]
        exact add_le_add le_rfl h3
    _ = (S.K * S.dev u + S.K ^ 2 * S.wdev) / S.R := by ring
    _ ≤ (S.K ^ 2 * S.dev u + S.K ^ 2 * S.wdev) / S.R := by
        refine div_le_div_of_nonneg_right ?_ hR.le
        have h5 : S.K ≤ S.K ^ 2 := by nlinarith
        have h6 := mul_le_mul_of_nonneg_right h5 hd
        linarith
    _ = _ := by ring

/-- A weighted sum over the options and their vertices is a weighted sum over the live vertices. -/
theorem sum_wt_mul_sum (f : V → ℝ) :
    ∑ e ∈ S.opts, S.wt e * ∑ u ∈ S.supp e, f u = ∑ u ∈ S.U, S.load u * f u := by
  simp only [load, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := S.U)]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_subset (hS.supp_sub e he) fun u _ hu => by rw [ite_eq_right hu, zero_mul]]
  exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left hu]

variable (hq : S.wdev ^ 2 ≤ S.K ^ 2 * S.Y / S.R)
include hq

theorem sum_sq_le : ∑ u ∈ S.U, (S.dev u + S.wdev) ^ 2 ≤ 4 * S.K ^ 3 * S.Y := by
  have hK := hS.two_le_K
  have hY := Y_nonneg (S := S)
  have h1 : ∀ u ∈ S.U, (S.dev u + S.wdev) ^ 2 ≤ 2 * (S.deg u - S.tgt u) ^ 2 + 2 * S.wdev ^ 2 := fun u _ => by
    have : S.dev u ^ 2 = (S.deg u - S.tgt u) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (S.dev u - S.wdev)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h2 : (S.U.card : ℝ) * (2 * S.wdev ^ 2) ≤ S.K * S.R * (2 * (S.K ^ 2 * S.Y / S.R)) :=
    mul_le_mul hS.card_U (by linarith) (by positivity) (mul_nonneg hS.K_pos.le hS.R_pos.le)
  have h3 : S.K * S.R * (2 * (S.K ^ 2 * S.Y / S.R)) = 2 * S.K ^ 3 * S.Y := by
    have := hS.R_pos.ne'
    field_simp
  have h4 : 2 * S.Y ≤ 2 * S.K ^ 3 * S.Y := by
    refine mul_le_mul_of_nonneg_right ?_ hY
    have : (1 : ℝ) ≤ S.K ^ 3 := one_le_pow₀ (by linarith)
    linarith
  change 2 * S.Y + _ ≤ _
  linarith

theorem sum_dev_le : ∑ u ∈ S.U, (S.dev u + S.wdev) ≤ 2 * S.K ^ 2 * S.R * S.y := by
  have hR := hS.R_pos
  have hK := hS.K_pos
  have h0 : 0 ≤ ∑ u ∈ S.U, (S.dev u + S.wdev) :=
    Finset.sum_nonneg fun u _ => add_nonneg (dev_nonneg u) hS.wdev_nonneg
  refine abs_le_of_sq_le_sq' ?_ (by rw [y]; positivity) |>.2
  have h1 := sq_sum_le_card_mul_sum_sq (s := S.U) (f := fun u => S.dev u + S.wdev)
  have h2 : S.y ^ 2 = S.Y / S.R := Real.sq_sqrt (div_nonneg Y_nonneg hR.le)
  calc _ ≤ (S.U.card : ℝ) * ∑ u ∈ S.U, (S.dev u + S.wdev) ^ 2 := h1
    _ ≤ S.K * S.R * (4 * S.K ^ 3 * S.Y) := mul_le_mul hS.card_U (hS.sum_sq_le hq)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
        rw [mul_pow, h2]
        field_simp
        ring

/-- The total difference between the drops and the hitting probabilities. -/
theorem sum_drop_sub_hit_le : ∑ u ∈ S.U, |S.drop u - S.hit u| ≤ 2 * S.K ^ 4 * S.y := by
  have hR := hS.R_pos
  refine (Finset.sum_le_sum fun u _ => hS.drop_sub_hit_le u).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hS.sum_dev_le hq) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The mean change of `∑ w e * g e` for a function `g` bounded by `G`. -/
theorem mean_change_bounded (g : E → ℝ) {G : ℝ} (hg : ∀ e, |g e| ≤ G) :
    |∑ x ∈ S.opts, S.prob x * S.next (fun e => S.wt e * g e) S.supp x - ∑ e ∈ S.opts, S.wt e * g e| ≤
      G * (S.K ^ 5 * S.y + 18 * S.r ^ 2 * S.K ^ 2 / S.R) := by
  have hR := hS.R_pos
  have hK := hS.K_pos
  have hy : 0 ≤ S.y := Real.sqrt_nonneg _
  refine (hS.mean_change _ _ hS.card_supp).trans ?_
  have hG : ∀ e : E, 0 ≤ G := fun e => (abs_nonneg _).trans (hg e)
  have h1 : ∀ e ∈ S.opts, |S.wt e * g e| * (∑ u ∈ S.supp e, |S.drop u - S.hit u| + 9 * S.a ^ 2) ≤
      G * (S.wt e * ∑ u ∈ S.supp e, |S.drop u - S.hit u| + S.wt e * (9 * S.a ^ 2)) := by
    intro e _
    rw [abs_mul, abs_of_nonneg (hS.wt_nonneg e), ← mul_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hg e) (hS.wt_nonneg e)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hS.sum_wt_mul_sum, ← Finset.sum_mul]
  rcases S.opts.eq_empty_or_nonempty with he | ⟨e, _⟩
  · have := hS.W_pos
    rw [W, he] at this
    simp at this
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hG e)
  · have h2 : ∀ u ∈ S.U, S.load u * |S.drop u - S.hit u| ≤ S.K / 2 * |S.drop u - S.hit u| := fun u _ =>
      mul_le_mul_of_nonneg_right (by linarith [hS.load_le u]) (abs_nonneg _)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hS.sum_drop_sub_hit_le hq) (by positivity)).trans (le_of_eq ?_)
    ring
  · change S.W * _ ≤ _
    refine (mul_le_mul_of_nonneg_right hS.W_le (by positivity)).trans (le_of_eq ?_)
    rw [a]
    field_simp
    ring

omit hq in
/-- The change of `∑ w e * g e` for a given choice. -/
theorem abs_change_bounded (g : E → ℝ) {G : ℝ} (hg : ∀ e, |g e| ≤ G) (x : E) :
    |S.next (fun e => S.wt e * g e) S.supp x - ∑ e ∈ S.opts, S.wt e * g e| ≤ 7 * G * S.r * S.K := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg x)
  have hK := hS.K_pos
  have hr := hS.r_pos
  have hR := hS.R_pos
  refine (hS.abs_change _ _ hS.card_supp x).trans ?_
  have h1 : ∀ e, |S.wt e * g e| ≤ G * S.wt e := fun e => by
    rw [abs_mul, abs_of_nonneg (hS.wt_nonneg e), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg e) (hS.wt_nonneg e)
  have h2 : ∑ e ∈ S.opts, |S.wt e * g e| ≤ G * (2 * S.R) := by
    refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hS.W_le hG
  have h3 : ∀ u ∈ S.supp x, ∑ e ∈ S.opts, (if u ∈ S.supp e then |S.wt e * g e| else 0) ≤ G * (S.K / 2) := by
    intro u _
    refine le_trans (Finset.sum_le_sum fun e _ => (?_ : _ ≤ G * if u ∈ S.supp e then S.wt e else 0)) ?_
    · split_ifs
      · exact h1 e
      · simp
    · rw [← Finset.mul_sum]
      have h9 := hS.load_le u
      rw [load] at h9
      exact mul_le_mul_of_nonneg_left (by linarith) hG
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, nsmul_eq_mul] at h4
  have h5 : ((S.supp x).card : ℝ) * (G * (S.K / 2)) ≤ S.r * (G * (S.K / 2)) :=
    mul_le_mul_of_nonneg_right (hS.card_supp x) (by positivity)
  have h6 : 3 * S.a * ∑ e ∈ S.opts, |S.wt e * g e| ≤ 3 * S.a * (G * (2 * S.R)) :=
    mul_le_mul_of_nonneg_left h2 (by have := hS.a_nonneg; positivity)
  have h7 : 3 * S.a * (G * (2 * S.R)) = 6 * G * S.r * S.K := by
    rw [a]
    field_simp
    ring
  have h8 : 0 ≤ G * S.r * S.K := by positivity
  linarith

/-- The value of the degree of `v` after the choice of `x`, for a vertex `v` that is not used by `x`. -/
def _root_.AntimagicTrees.StepData.nextDeg (S : StepData V E) (v : V) (x : E) : ℝ :=
  S.next (fun e => if v ∈ S.supp e then S.av v * S.wt e else 0) (fun e => (S.supp e).erase v) x

omit hS hq in
theorem deg_eq (v : V) : S.deg v = ∑ e ∈ S.opts, if v ∈ S.supp e then S.av v * S.wt e else 0 := by
  rw [deg, load, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · exact mul_zero _

omit hq in
theorem card_erase_le (v : V) (e : E) : (((S.supp e).erase v).card : ℝ) ≤ S.r :=
  le_trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)) (hS.card_supp e)

omit hq in
theorem abs_nextDeg_sub_le (v : V) (x : E) : |S.nextDeg v x - S.deg v| ≤ 2 * S.a * S.K := by
  have hK := hS.K_pos
  have hr := hS.r_pos
  have hR := hS.R_pos
  have ha := hS.a_nonneg
  have h1 := hS.abs_change (fun e => if v ∈ S.supp e then S.av v * S.wt e else 0)
    (fun e => (S.supp e).erase v) (hS.card_erase_le v) x
  rw [← deg_eq v] at h1
  refine h1.trans ?_
  have h2 : ∀ e, |if v ∈ S.supp e then S.av v * S.wt e else 0| = if v ∈ S.supp e then S.av v * S.wt e else 0 :=
    fun e => abs_of_nonneg (by split_ifs; exacts [mul_nonneg (hS.av_pos v).le (hS.wt_nonneg e), le_rfl])
  simp only [h2]
  rw [← deg_eq v]
  have h3 : ∀ u ∈ S.supp x, ∑ e ∈ S.opts, (if u ∈ (S.supp e).erase v then
      (if v ∈ S.supp e then S.av v * S.wt e else 0) else 0) ≤ S.K / (2 * S.R) := by
    intro u _
    by_cases huv : u = v
    · refine (Finset.sum_nonpos fun e _ => ?_).trans (by positivity)
      rw [ite_eq_right (by simp [huv])]
    · refine le_trans (Finset.sum_le_sum fun e _ =>
        (?_ : _ ≤ if u ∈ S.supp e ∧ v ∈ S.supp e then S.wt e else 0)) ?_
      · by_cases h4 : u ∈ S.supp e <;> by_cases h5 : v ∈ S.supp e <;> simp [h4, h5, huv]
        exact mul_le_of_le_one_left (hS.wt_nonneg e) (hS.av_le v)
      · have h6 := hS.pair_le u v huv
        have h7 : S.K / (2 * S.R) = S.K / S.R / 2 := by rw [div_div, mul_comm]
        rw [h7]
        linarith
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, nsmul_eq_mul] at h4
  have h5 : ((S.supp x).card : ℝ) * (S.K / (2 * S.R)) ≤ S.r * (S.K / (2 * S.R)) :=
    mul_le_mul_of_nonneg_right (hS.card_supp x) (by positivity)
  have h6 : S.r * (S.K / (2 * S.R)) = S.a / 2 := by rw [a]; field_simp
  have h7 := hS.deg_le v
  have h8 := hS.two_le_K
  nlinarith [mul_le_mul_of_nonneg_left h7 ha, mul_le_mul_of_nonneg_left h8 ha]

/-- The mean change of one degree. -/
def _root_.AntimagicTrees.StepData.drift (S : StepData V E) (v : V) : ℝ :=
  |∑ x ∈ S.opts, S.prob x * S.nextDeg v x - S.deg v|

omit hq in
theorem mean_sq_le (v : V) : ∑ x ∈ S.opts, S.prob x * (S.nextDeg v x - S.tgt v) ^ 2 ≤
    (S.deg v - S.tgt v) ^ 2 + 2 * S.dev v * S.drift v + (2 * S.a * S.K) ^ 2 := by
  have h2 : ∑ x ∈ S.opts, S.prob x * (S.nextDeg v x - S.tgt v) ^ 2 =
      (S.deg v - S.tgt v) ^ 2 * ∑ x ∈ S.opts, S.prob x +
        2 * (S.deg v - S.tgt v) * (∑ x ∈ S.opts, S.prob x * S.nextDeg v x -
          S.deg v * ∑ x ∈ S.opts, S.prob x) +
        ∑ x ∈ S.opts, S.prob x * (S.nextDeg v x - S.deg v) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2, hS.sum_prob, mul_one, mul_one]
  have h3 : 2 * (S.deg v - S.tgt v) * (∑ x ∈ S.opts, S.prob x * S.nextDeg v x - S.deg v) ≤
      2 * S.dev v * S.drift v := by
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_two, drift, dev]
  have h4 : ∑ x ∈ S.opts, S.prob x * (S.nextDeg v x - S.deg v) ^ 2 ≤ (2 * S.a * S.K) ^ 2 := by
    calc _ ≤ ∑ x ∈ S.opts, S.prob x * (2 * S.a * S.K) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hS.prob_nonneg x)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS.abs_nextDeg_sub_le v x) 2
      _ = _ := by rw [← Finset.sum_mul, hS.sum_prob, one_mul]
  linarith

omit hq in
theorem drift_le (v : V) : S.drift v ≤ ∑ e ∈ S.opts, (if v ∈ S.supp e then S.wt e else 0) *
    (S.K ^ 2 / S.R * ∑ u ∈ S.supp e, (S.dev u + S.wdev) + 9 * S.a ^ 2) := by
  have hR := hS.R_pos
  have h6 := hS.mean_change (fun e => if v ∈ S.supp e then S.av v * S.wt e else 0)
    (fun e => (S.supp e).erase v) (hS.card_erase_le v)
  rw [← deg_eq v] at h6
  refine h6.trans (Finset.sum_le_sum fun e _ => ?_)
  have h7 : |if v ∈ S.supp e then S.av v * S.wt e else 0| ≤ if v ∈ S.supp e then S.wt e else 0 := by
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg (hS.av_pos v).le (hS.wt_nonneg e))]
      exact mul_le_of_le_one_left (hS.wt_nonneg e) (hS.av_le v)
    · simp
  have h8 : ∑ u ∈ (S.supp e).erase v, |S.drop u - S.hit u| ≤
      S.K ^ 2 / S.R * ∑ u ∈ S.supp e, (S.dev u + S.wdev) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    exact Finset.sum_le_sum fun u _ => hS.drop_sub_hit_le u
  refine mul_le_mul h7 (by linarith) ?_ ?_
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · split_ifs; exacts [hS.wt_nonneg e, le_rfl]

theorem sum_dev_mul_drift_le : ∑ v ∈ S.U, S.dev v * S.drift v ≤
    S.K ^ 2 / S.R * (2 * S.r * S.K ^ 4 * S.Y) + 9 * S.a ^ 2 * (S.K / 2 * (S.Y + S.K * S.R)) := by
  have hK := hS.K_pos
  have hr := hS.r_pos
  have hR := hS.R_pos
  have hY := Y_nonneg (S := S)
  have h10 : ∑ v ∈ S.U, S.dev v * S.drift v ≤ ∑ v ∈ S.U, ∑ e ∈ S.opts, (if v ∈ S.supp e then S.wt e else 0) *
      (S.dev v * (S.K ^ 2 / S.R * ∑ u ∈ S.supp e, (S.dev u + S.wdev) + 9 * S.a ^ 2)) := by
    refine Finset.sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left (hS.drift_le v) (dev_nonneg v)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  refine h10.trans ?_
  have h11 : ∑ v ∈ S.U, ∑ e ∈ S.opts, (if v ∈ S.supp e then S.wt e else 0) *
      (S.dev v * (S.K ^ 2 / S.R * ∑ u ∈ S.supp e, (S.dev u + S.wdev) + 9 * S.a ^ 2)) =
      S.K ^ 2 / S.R * (∑ e ∈ S.opts, S.wt e *
        ((∑ v ∈ S.supp e, S.dev v) * ∑ u ∈ S.supp e, (S.dev u + S.wdev))) +
      9 * S.a ^ 2 * ∑ e ∈ S.opts, S.wt e * ∑ v ∈ S.supp e, S.dev v := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_subset (hS.supp_sub e he) fun v _ hv => by rw [ite_eq_right hv, zero_mul]]
    have h12 : ∀ v ∈ S.supp e, (if v ∈ S.supp e then S.wt e else 0) *
        (S.dev v * (S.K ^ 2 / S.R * ∑ u ∈ S.supp e, (S.dev u + S.wdev) + 9 * S.a ^ 2)) =
        S.dev v * (S.wt e * (S.K ^ 2 / S.R * ∑ u ∈ S.supp e, (S.dev u + S.wdev) + 9 * S.a ^ 2)) :=
      fun v hv => by rw [ite_eq_left hv]; ring
    rw [Finset.sum_congr rfl h12, ← Finset.sum_mul]
    ring
  rw [h11]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · -- Cauchy-Schwarz on every option
    have h13 : ∀ e ∈ S.opts, S.wt e * ((∑ v ∈ S.supp e, S.dev v) * ∑ u ∈ S.supp e, (S.dev u + S.wdev)) ≤
        S.r * (S.wt e * ∑ u ∈ S.supp e, (S.dev u + S.wdev) ^ 2) := by
      intro e _
      have h14 : ∑ v ∈ S.supp e, S.dev v ≤ ∑ u ∈ S.supp e, (S.dev u + S.wdev) :=
        Finset.sum_le_sum fun u _ => by linarith [hS.wdev_nonneg]
      have h15 : 0 ≤ ∑ u ∈ S.supp e, (S.dev u + S.wdev) :=
        Finset.sum_nonneg fun u _ => add_nonneg (dev_nonneg u) hS.wdev_nonneg
      have h16 := sq_sum_le_card_mul_sum_sq (s := S.supp e) (f := fun u => S.dev u + S.wdev)
      have h17 : 0 ≤ ∑ u ∈ S.supp e, (S.dev u + S.wdev) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h18 := mul_le_mul_of_nonneg_right (hS.card_supp e) h17
      rw [mul_left_comm S.r]
      refine mul_le_mul_of_nonneg_left ?_ (hS.wt_nonneg e)
      nlinarith [mul_le_mul_of_nonneg_right h14 h15]
    refine (Finset.sum_le_sum h13).trans ?_
    rw [← Finset.mul_sum, hS.sum_wt_mul_sum]
    have h19 : ∀ u ∈ S.U, S.load u * (S.dev u + S.wdev) ^ 2 ≤ S.K / 2 * (S.dev u + S.wdev) ^ 2 := fun u _ =>
      mul_le_mul_of_nonneg_right (by linarith [hS.load_le u]) (sq_nonneg _)
    have h20 := Finset.sum_le_sum h19
    rw [← Finset.mul_sum] at h20
    have h21 := mul_le_mul_of_nonneg_left (hS.sum_sq_le hq) (by positivity : 0 ≤ S.K / 2)
    calc _ ≤ S.r * (S.K / 2 * (4 * S.K ^ 3 * S.Y)) := mul_le_mul_of_nonneg_left (h20.trans h21) hr.le
      _ = _ := by ring
  · rw [hS.sum_wt_mul_sum]
    have h22 : ∀ u ∈ S.U, S.load u * S.dev u ≤ S.K / 2 * ((S.deg u - S.tgt u) ^ 2 + 1) := fun u _ => by
      have h23 : S.dev u ^ 2 = (S.deg u - S.tgt u) ^ 2 := sq_abs _
      have h24 : S.dev u ≤ (S.deg u - S.tgt u) ^ 2 + 1 := by nlinarith [sq_nonneg (S.dev u - 1 / 2)]
      exact mul_le_mul (by linarith [hS.load_le u]) h24 (dev_nonneg u) (by positivity)
    refine (Finset.sum_le_sum h22).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hS.card_U
    change S.Y + _ ≤ _
    linarith

omit hS hq in
/-- The arithmetic behind `mean_Y_le`. -/
theorem drift_arith {r K R Y : ℝ} (hK2 : 2 ≤ K) (hr1 : 1 ≤ r) (hR1 : 1 ≤ R) (hY : 0 ≤ Y) :
    (4 * r * K ^ 6 * Y + 9 * r ^ 2 * K ^ 3 * (Y / R) + 9 * r ^ 2 * K ^ 4 +
        4 * r ^ 2 * K ^ 5) / R ≤ 10 * r ^ 2 * K ^ 6 / R * (Y + 1) := by
  have hK : 0 < K := by linarith
  have hr : 0 < r := by linarith
  have hR : 0 < R := by linarith
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hR.le
  have h30 : Y / R ≤ Y := div_le_self hY hR1
  have h31 : r ≤ r ^ 2 := by nlinarith
  have h32 : 0 ≤ r ^ 2 := by positivity
  have h33 : K ^ 3 * 8 ≤ K ^ 6 := by
    have : (8 : ℝ) ≤ K ^ 3 := by nlinarith [mul_self_nonneg (K - 2), sq_nonneg (K + 1)]
    have h34 : 0 < K ^ 3 := by positivity
    calc K ^ 3 * 8 ≤ K ^ 3 * K ^ 3 := mul_le_mul_of_nonneg_left this h34.le
      _ = _ := by ring
  have h35 : K ^ 4 * 4 ≤ K ^ 6 := by
    calc K ^ 4 * 4 ≤ K ^ 4 * K ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  have h36 : K ^ 5 * 2 ≤ K ^ 6 := by
    calc K ^ 5 * 2 ≤ K ^ 5 * K := mul_le_mul_of_nonneg_left hK2 (by positivity)
      _ = _ := by ring
  have h37 : 4 * r * K ^ 6 * Y ≤ 4 * (r ^ 2 * K ^ 6 * Y) := by
    have : 0 ≤ K ^ 6 * Y := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h31 this]
  have h38 : 9 * r ^ 2 * K ^ 3 * (Y / R) ≤ 2 * (r ^ 2 * K ^ 6 * Y) := by
    calc 9 * r ^ 2 * K ^ 3 * (Y / R) ≤ 9 * r ^ 2 * K ^ 3 * Y :=
          mul_le_mul_of_nonneg_left h30 (by positivity)
      _ = 9 * (r ^ 2 * Y) * K ^ 3 := by ring
      _ ≤ 9 * (r ^ 2 * Y) * (K ^ 6 / 8) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by nlinarith [(by positivity : 0 ≤ r ^ 2 * K ^ 6 * Y)]
  have h39 : 9 * r ^ 2 * K ^ 4 ≤ 3 * (r ^ 2 * K ^ 6) := by
    nlinarith [mul_le_mul_of_nonneg_left h35 h32, (by positivity : 0 ≤ r ^ 2 * K ^ 6)]
  have h40 : 4 * r ^ 2 * K ^ 5 ≤ 2 * (r ^ 2 * K ^ 6) := by
    nlinarith [mul_le_mul_of_nonneg_left h36 h32]
  have h41 : 0 ≤ r ^ 2 * K ^ 6 * Y := by positivity
  have h42 : 0 ≤ r ^ 2 * K ^ 6 := by positivity
  nlinarith

/-- **The drift of `Y`.** -/
theorem mean_Y_le : ∑ x ∈ S.opts, S.prob x * ∑ v ∈ S.U, (S.nextDeg v x - S.tgt v) ^ 2 ≤
    S.Y + 10 * S.r ^ 2 * S.K ^ 6 / S.R * (S.Y + 1) := by
  have hR := hS.R_pos
  have h9 := hS.sum_dev_mul_drift_le hq
  -- everything together
  have h25 : ∑ x ∈ S.opts, S.prob x * ∑ v ∈ S.U, (S.nextDeg v x - S.tgt v) ^ 2 =
      ∑ v ∈ S.U, ∑ x ∈ S.opts, S.prob x * (S.nextDeg v x - S.tgt v) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  rw [h25]
  refine (Finset.sum_le_sum fun v _ => hS.mean_sq_le v).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h26 : ∑ v ∈ S.U, 2 * S.dev v * S.drift v = 2 * ∑ v ∈ S.U, S.dev v * S.drift v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h26]
  have h27 : (S.U.card : ℝ) * (2 * S.a * S.K) ^ 2 ≤ S.K * S.R * (2 * S.a * S.K) ^ 2 :=
    mul_le_mul_of_nonneg_right hS.card_U (sq_nonneg _)
  change S.Y + _ + _ ≤ _
  have h28 : 2 * (S.K ^ 2 / S.R * (2 * S.r * S.K ^ 4 * S.Y) + 9 * S.a ^ 2 * (S.K / 2 * (S.Y + S.K * S.R))) +
      S.K * S.R * (2 * S.a * S.K) ^ 2 =
      (4 * S.r * S.K ^ 6 * S.Y + 9 * S.r ^ 2 * S.K ^ 3 * (S.Y / S.R) + 9 * S.r ^ 2 * S.K ^ 4 +
        4 * S.r ^ 2 * S.K ^ 5) / S.R := by
    rw [a]
    field_simp
    ring
  have h29 := drift_arith hS.two_le_K hS.one_le_r hS.one_le_R (Y_nonneg (S := S))
  linarith

end Valid

end StepData

end AntimagicTrees
