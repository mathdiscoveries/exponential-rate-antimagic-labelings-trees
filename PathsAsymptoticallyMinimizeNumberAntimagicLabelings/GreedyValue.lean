/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyModel

/-!
# The mean change of the quantities that are tracked

For a bounded function `g` on the options, `track g H` is the sum of `g` over the chosen options plus a
prediction for the remaining steps, `(L - |H|) / R` times the weighted sum of `g` over the live options. Its mean
change in one step is small if `R` is large and the sum of the squared deviations is small compared with `R`
(`mean_track_le`). The function `kap` is a prediction from the target degree alone for the logarithm of the
availability of a vertex at the time when it is used. It is not an expectation for the single vertex, which may lie
in no option. Only the sum of `kap` over the live vertices is compared with the process (`mean_kap_ge` in
`GreedyJensen.lean`). These replace the statement (3.2) and the evaluation of `-log p` for a history in Section 6 of
the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

namespace GreedyModel

variable {V E : Type*} [Fintype V] [Fintype E] (G : GreedyModel V E)

/-- The weighted sum of `g` over the live options. -/
def liveSum (g : E → ℝ) (H : Finset E) : ℝ := ∑ e ∈ G.live H, G.w H.card e * g e

/-- The sum of `g` over the chosen options plus the predicted sum over the remaining steps. -/
def track (L : ℕ) (g : E → ℝ) (H : Finset E) : ℝ :=
  ∑ e ∈ H, g e + (L - H.card) / G.R * G.liveSum g H

/-- The predicted value of the logarithm of the availability of `v` at the time when `v` is used, or `0` if it is
not used, for a vertex that is free after `i` steps. The prediction takes `d v / (R * av i v)` as the probability
that `v` is used at step `j`, for each `j` with `i ≤ j < L`. -/
def kap (L i : ℕ) (v : V) : ℝ :=
  (G.av i v)⁻¹ * ∑ j ∈ Finset.Ico i L, G.d v / G.R * Real.log (G.av j v)

variable {G}

namespace Ok

variable {C T : ℝ} {r L : ℕ} (hG : G.Ok C r) (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L))
include hG hT hL

theorem L_le : (L : ℝ) ≤ G.R := by
  have hR := hG.R_pos
  by_contra h
  push Not at h
  nlinarith

variable {H : Finset E} (hi : H.card + 1 ≤ L) (hS : (G.step C T r H).Valid)
  (hq : (G.step C T r H).wdev ^ 2 ≤ (G.step C T r H).K ^ 2 * (G.step C T r H).Y / (G.step C T r H).R)
include hi hS

theorem ratio_mem : 0 ≤ ((L : ℝ) - (H.card + 1)) / G.R ∧ ((L : ℝ) - (H.card + 1)) / G.R ≤ 1 := by
  have hR := hG.R_pos
  have h1 : ((H.card : ℝ) + 1) ≤ L := by exact_mod_cast hi
  have h2 := hG.L_le hT hL
  have h3 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  exact ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).2 (by linarith)⟩

theorem track_insert (g : E → ℝ) {x : E} (hx : x ∈ G.live H) :
    G.track L g (insert x H) - G.track L g H = g x - G.liveSum g H / G.R +
      (L - (H.card + 1)) / G.R * (G.liveSum g (insert x H) - G.liveSum g H) := by
  rw [track, track, Finset.sum_insert (hG.notMem_of_live hx), hG.card_insert_live hx]
  push_cast
  ring

theorem abs_liveSum_le {g : E → ℝ} (hg : ∀ e, |g e| ≤ C) :
    |G.liveSum g H| ≤ C * (G.step C T r H).W := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [StepData.W, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [abs_mul, abs_of_nonneg (hG.w_nonneg hT hL (by omega) e), mul_comm]
  exact mul_le_mul_of_nonneg_right (hg e) (hG.w_nonneg hT hL (by omega) e)

theorem abs_track_insert_le {g : E → ℝ} (hg : ∀ e, |g e| ≤ C) {x : E} (hx : x ∈ G.live H) :
    |G.track L g (insert x H) - G.track L g H| ≤ 10 * C * r * (2 * C * T ^ r) := by
  have hR := hG.R_pos
  have hC := hG.one_le_C
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hG.one_le_r
  have hK2 : 2 ≤ 2 * C * T ^ r := hS.two_le_K
  obtain ⟨h1, h2⟩ := hG.ratio_mem hT hL hi hS
  have h3 : |G.liveSum g (insert x H) - G.liveSum g H| ≤ 7 * C * r * (2 * C * T ^ r) := by
    have h4 := hS.abs_change_bounded g hg x
    rw [liveSum, hG.sum_live_insert hT hL (by omega) hx (C := C) (T := T) (r := r)]
    exact h4
  have h5 : |G.liveSum g H / G.R| ≤ 2 * C := by
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    refine (hG.abs_liveSum_le hT hL hi hS hg).trans ?_
    have h6 : (G.step C T r H).W ≤ 2 * G.R := hS.W_le
    nlinarith
  rw [hG.track_insert hT hL hi hS g hx]
  have h7 : |(L - (H.card + 1)) / G.R * (G.liveSum g (insert x H) - G.liveSum g H)| ≤
      7 * C * r * (2 * C * T ^ r) := by
    rw [abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans h3
  have h8 : |g x - G.liveSum g H / G.R| ≤ 3 * C := by
    refine (abs_sub _ _).trans ?_
    linarith [hg x]
  refine (abs_add_le _ _).trans ?_
  have h9 : C ≤ C * r * (2 * C * T ^ r) := by
    have : 1 ≤ (r : ℝ) * (2 * C * T ^ r) := by nlinarith
    calc C ≤ C * (r * (2 * C * T ^ r)) := le_mul_of_one_le_right (by linarith) this
      _ = _ := by ring
  linarith

include hq

omit hG hT hL hi in
theorem wdev_le : (G.step C T r H).wdev ≤ 2 * C * T ^ r * (G.step C T r H).y := by
  have h1 := hS.R_pos
  have hK := hS.K_pos
  have hY := StepData.Valid.Y_nonneg (S := G.step C T r H)
  refine abs_le_of_sq_le_sq' (hq.trans (le_of_eq ?_)) ?_ |>.2
  · rw [mul_pow, StepData.y, Real.sq_sqrt (div_nonneg hY h1.le), mul_div_assoc]
    rfl
  · exact mul_nonneg hK.le (Real.sqrt_nonneg _)

theorem mean_track_le {g : E → ℝ} (hg : ∀ e, |g e| ≤ C) :
    |∑ x ∈ G.live H, (G.step C T r H).prob x * (G.track L g (insert x H) - G.track L g H)| ≤
      C * (2 * (2 * C * T ^ r) ^ 5 * (G.step C T r H).y + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) := by
  have hR := hG.R_pos
  have hC := hG.one_le_C
  obtain ⟨h1, h2⟩ := hG.ratio_mem hT hL hi hS
  set S := G.step C T r H with hSdef
  have hW := hS.W_pos
  have hsum : ∑ x ∈ G.live H, S.prob x = 1 := hS.sum_prob
  have h3 := hS.mean_change_bounded hq g hg
  have h4 : ∑ x ∈ G.live H, S.prob x * (G.track L g (insert x H) - G.track L g H) =
      (G.liveSum g H / S.W - G.liveSum g H / G.R) + (L - (H.card + 1)) / G.R *
        (∑ x ∈ G.live H, S.prob x * S.next (fun e => S.wt e * g e) S.supp x - G.liveSum g H) := by
    have h5 : ∀ x ∈ G.live H, S.prob x * (G.track L g (insert x H) - G.track L g H) =
        S.prob x * g x - S.prob x * (G.liveSum g H / G.R) + (L - (H.card + 1)) / G.R *
          (S.prob x * S.next (fun e => S.wt e * g e) S.supp x - S.prob x * G.liveSum g H) := by
      intro x hx
      rw [hG.track_insert hT hL hi hS g hx]
      have h6 : G.liveSum g (insert x H) = S.next (fun e => S.wt e * g e) S.supp x := by
        rw [liveSum, hG.sum_live_insert hT hL (by omega) hx (C := C) (T := T) (r := r)]
        rfl
      rw [h6]
      ring
    rw [Finset.sum_congr rfl h5, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul, one_mul]
    congr 2
    rw [liveSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    change G.w H.card x / S.W * g x = _
    ring
  rw [h4]
  have h7 : |G.liveSum g H / S.W - G.liveSum g H / G.R| ≤ C * S.wdev := by
    have h8 : G.liveSum g H / S.W - G.liveSum g H / G.R = G.liveSum g H / S.W * -((S.W - G.R) / G.R) := by
      field_simp
      ring
    rw [h8, abs_mul, abs_neg, abs_div (S.W - G.R), abs_of_pos hR]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (abs_nonneg _) hR.le)
    rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
    exact hG.abs_liveSum_le hT hL hi hS hg
  have h9 := wdev_le hS hq
  have hK2 : 2 ≤ 2 * C * T ^ r := hS.two_le_K
  have hy : 0 ≤ S.y := Real.sqrt_nonneg _
  have h10 : S.wdev ≤ (2 * C * T ^ r) ^ 5 * S.y := by
    refine h9.trans (mul_le_mul_of_nonneg_right ?_ hy)
    exact le_self_pow₀ (by linarith) (by norm_num)
  have h11 : |(L - (H.card + 1)) / G.R *
      (∑ x ∈ G.live H, S.prob x * S.next (fun e => S.wt e * g e) S.supp x - G.liveSum g H)| ≤
      C * ((2 * C * T ^ r) ^ 5 * S.y + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) := by
    rw [abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans h3
  refine (abs_add_le _ _).trans ?_
  have h12 : C * S.wdev ≤ C * ((2 * C * T ^ r) ^ 5 * S.y) := mul_le_mul_of_nonneg_left h10 (by linarith)
  linarith

/-- The exponential test function does not grow in the mean. -/
theorem mean_exp_le {g : E → ℝ} (hg : ∀ e, |g e| ≤ C) {μ θ : ℝ} (hμ : 0 ≤ μ)
    (h1 : μ * (10 * C * r * (2 * C * T ^ r)) ≤ G.R)
    (h2 : C * (2 * (2 * C * T ^ r) ^ 5 * (G.step C T r H).y + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) +
      μ * (10 * C * r * (2 * C * T ^ r)) ^ 2 / G.R ≤ θ) (c : ℝ) :
    ∑ x ∈ G.live H, (G.step C T r H).prob x *
        Real.exp (μ * ((c - G.track L g (insert x H)) / G.R - θ * ((H.card + 1 : ℕ) : ℝ) / G.R)) ≤
      Real.exp (μ * ((c - G.track L g H) / G.R - θ * H.card / G.R)) := by
  have hR := hG.R_pos
  set S := G.step C T r H with hSdef
  set B := 10 * C * r * (2 * C * T ^ r) with hB
  have hmean := hG.mean_track_le hT hL hi hS hq hg
  set A := C * (2 * (2 * C * T ^ r) ^ 5 * S.y + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) with hA
  have hsum : ∑ x ∈ G.live H, S.prob x = 1 := hS.sum_prob
  set D : E → ℝ := fun x => G.track L g (insert x H) - G.track L g H with hD
  have h3 : ∀ x ∈ G.live H,
      Real.exp (μ * ((c - G.track L g (insert x H)) / G.R - θ * ((H.card + 1 : ℕ) : ℝ) / G.R)) ≤
      Real.exp (μ * ((c - G.track L g H) / G.R - θ * H.card / G.R)) * Real.exp (-(μ * θ / G.R)) *
        (1 - μ / G.R * D x + μ ^ 2 * B ^ 2 / G.R ^ 2) := by
    intro x hx
    have h4 : μ * ((c - G.track L g (insert x H)) / G.R - θ * ((H.card + 1 : ℕ) : ℝ) / G.R) =
        μ * ((c - G.track L g H) / G.R - θ * H.card / G.R) + -(μ * θ / G.R) + -(μ / G.R * D x) := by
      rw [hD]
      push_cast
      ring
    rw [h4, Real.exp_add, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 : |D x| ≤ B := hG.abs_track_insert_le hT hL hi hS hg hx
    have h6 : |-(μ / G.R * D x)| ≤ μ * B / G.R := by
      rw [abs_neg, abs_mul, abs_of_nonneg (div_nonneg hμ hR.le), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hμ) hR.le
    have h7 : μ * B / G.R ≤ 1 := (div_le_one hR).2 h1
    have h8 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h6.trans h7))).2
    have h9 : (-(μ / G.R * D x)) ^ 2 ≤ (μ * B / G.R) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h6 2
    have h10 : (μ * B / G.R) ^ 2 = μ ^ 2 * B ^ 2 / G.R ^ 2 := by ring
    linarith
  have h11 := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h3 x hx) (hS.prob_nonneg x)
  refine h11.trans ?_
  set F := Real.exp (μ * ((c - G.track L g H) / G.R - θ * H.card / G.R)) with hF
  have h12 : ∑ x ∈ G.live H, S.prob x * (F * Real.exp (-(μ * θ / G.R)) *
      (1 - μ / G.R * D x + μ ^ 2 * B ^ 2 / G.R ^ 2)) = F * (Real.exp (-(μ * θ / G.R)) *
      (1 - μ / G.R * ∑ x ∈ G.live H, S.prob x * D x + μ ^ 2 * B ^ 2 / G.R ^ 2)) := by
    have h13 : ∀ x ∈ G.live H, S.prob x * (F * Real.exp (-(μ * θ / G.R)) *
        (1 - μ / G.R * D x + μ ^ 2 * B ^ 2 / G.R ^ 2)) = F * Real.exp (-(μ * θ / G.R)) *
        ((1 + μ ^ 2 * B ^ 2 / G.R ^ 2) * S.prob x - μ / G.R * (S.prob x * D x)) := fun x _ => by ring
    rw [Finset.sum_congr rfl h13, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum]
    ring
  rw [h12]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  have h14 : 1 - μ / G.R * ∑ x ∈ G.live H, S.prob x * D x + μ ^ 2 * B ^ 2 / G.R ^ 2 ≤
      Real.exp (μ * θ / G.R) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h15 := (abs_le.1 hmean).1
    have h16 : -(μ / G.R * ∑ x ∈ G.live H, S.prob x * D x) ≤ μ / G.R * A := by
      have := mul_le_mul_of_nonneg_left h15 (div_nonneg hμ hR.le)
      linarith
    have h17 : μ / G.R * (A + μ * B ^ 2 / G.R) ≤ μ / G.R * θ :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg hμ hR.le)
    have h18 : μ / G.R * (A + μ * B ^ 2 / G.R) = μ / G.R * A + μ ^ 2 * B ^ 2 / G.R ^ 2 := by
      field_simp
    have h19 : μ / G.R * θ = μ * θ / G.R := by ring
    linarith
  calc _ ≤ Real.exp (-(μ * θ / G.R)) * Real.exp (μ * θ / G.R) :=
        mul_le_mul_of_nonneg_left h14 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

end Ok

end GreedyModel

end AntimagicTrees
