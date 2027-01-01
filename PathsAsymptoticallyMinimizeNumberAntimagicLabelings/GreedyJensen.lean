/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen

/-!
# One step of the count

The count of the histories in Section 6 of the written proof uses the probability of a history. Here the
count is bounded from below by a recursion: `main` is a prediction for the logarithm of the remaining count, without
a term `log R` for each step, and one step of the recursion (`exp_main_le`) is Jensen's inequality with the
probabilities of the process. A multiple of the potential `pot` is subtracted from `main` to absorb the errors.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The arithmetic of one step: the errors of size `y = √(Y/R)` are absorbed by the potential `P`. -/
theorem step_arith {K C r R y Y P lam lam' c₁ l a kapS B A1 A2 A4 lW : ℝ} (hK2 : 2 ≤ K) (hC : 1 ≤ C)
    (hCK : 2 * C ≤ K) (hR : 0 < R) (hy : 0 ≤ y) (hY : 0 ≤ Y) (hyY : y ^ 2 = Y / R) (hYP : Y ≤ P)
    (hlam : 0 ≤ lam) (hc₁ : 0 < c₁)
    (hl : l ≤ Real.log R - c₁ - (18 * C * r ^ 2 * K ^ 2 + lam * (10 * r ^ 2 * K ^ 6)) / R)
    (hlam' : lam + (lam * (10 * r ^ 2 * K ^ 6) + 4 * K ^ 12 / c₁) / R ≤ lam')
    (h8 : kapS - 2 * K ^ 6 * y ≤ A1) (h9 : -(C * (2 * K ^ 5 * y + 18 * r ^ 2 * K ^ 2 / R)) ≤ A2)
    (h10 : A4 ≤ P + 10 * r ^ 2 * K ^ 6 / R * (Y + 1)) (h11 : Real.log R - 2 * (K * y) ≤ lW) :
    a + l + (kapS + B) - lam' * P ≤ A1 + A2 + (lW + a + B) - lam * A4 := by
  have hK : 0 < K := by linarith
  have hpow : K ≤ K ^ 6 / 32 := by
    have : (32 : ℝ) ≤ K ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ K ^ 5 := pow_le_pow_left₀ (by norm_num) hK2 5
    nlinarith
  have hCK' : C * (2 * K ^ 5 * y) ≤ K ^ 6 * y := by
    have h13 : 0 ≤ K ^ 5 * y := by positivity
    nlinarith
  have h19 : 4 * K ^ 6 * y ≤ c₁ + 4 * K ^ 12 / c₁ / R * Y := by
    have h21 : 4 * K ^ 12 / c₁ / R * Y = 4 * K ^ 12 * y ^ 2 / c₁ := by rw [hyY]; ring
    rw [h21, ← sub_nonneg]
    have h22 : c₁ + 4 * K ^ 12 * y ^ 2 / c₁ - 4 * K ^ 6 * y = (c₁ - 2 * K ^ 6 * y) ^ 2 / c₁ := by
      field_simp
      ring
    rw [h22]
    positivity
  have h23 : (lam + (lam * (10 * r ^ 2 * K ^ 6) + 4 * K ^ 12 / c₁) / R) * P ≤ lam' * P :=
    mul_le_mul_of_nonneg_right hlam' (hY.trans hYP)
  have h24 : 4 * K ^ 12 / c₁ / R * Y ≤ 4 * K ^ 12 / c₁ / R * P :=
    mul_le_mul_of_nonneg_left hYP (by positivity)
  have h25 : lam * (10 * r ^ 2 * K ^ 6) / R * Y ≤ lam * (10 * r ^ 2 * K ^ 6) / R * P :=
    mul_le_mul_of_nonneg_left hYP (by positivity)
  have h30 := mul_le_mul_of_nonneg_left h10 hlam
  have h26 : lam * (P + 10 * r ^ 2 * K ^ 6 / R * (Y + 1)) =
      lam * P + lam * (10 * r ^ 2 * K ^ 6) / R * Y + lam * (10 * r ^ 2 * K ^ 6) / R := by ring
  have h27 : (18 * C * r ^ 2 * K ^ 2 + lam * (10 * r ^ 2 * K ^ 6)) / R =
      C * (18 * r ^ 2 * K ^ 2 / R) + lam * (10 * r ^ 2 * K ^ 6) / R := by ring
  have h28 : (lam + (lam * (10 * r ^ 2 * K ^ 6) + 4 * K ^ 12 / c₁) / R) * P =
      lam * P + lam * (10 * r ^ 2 * K ^ 6) / R * P + 4 * K ^ 12 / c₁ / R * P := by ring
  rw [h27] at hl
  rw [h28] at h23
  rw [h26] at h30
  rw [mul_add] at h9
  have h29 : 2 * (K * y) ≤ K ^ 6 * y := by nlinarith
  linarith

namespace GreedyModel

variable {V E : Type*} [Fintype V] [Fintype E] (G : GreedyModel V E)

/-- The logarithm of the ratio of the base weight and the weight. -/
def ratio (e : E) : ℝ := Real.log (G.β e / G.b e)

/-- The potential: the squared deviations of the degrees plus the exponential test functions. -/
def pot {J : Type*} [Fintype J] (C T : ℝ) (r L : ℕ) (ψ : J → E → ℝ) (c : J → ℝ) (μ θ : ℝ) (H : Finset E) : ℝ :=
  (G.step C T r H).Y +
    ∑ j, Real.exp (μ * ((c j - G.track L (ψ j) H) / G.R - θ * H.card / G.R))

/-- The predicted logarithm of the remaining count, without a term `log R` for each step and without the
potential. -/
def main (L : ℕ) (H : Finset E) : ℝ :=
  ∑ v ∈ G.liveV H, G.kap L H.card v + (G.track L G.ratio H - ∑ e ∈ H, G.ratio e)

variable {G}

namespace Ok

variable {C T : ℝ} {r L : ℕ} (hG : G.Ok C r) (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L))
include hG hT hL

theorem log_av_mem {i : ℕ} (hi : i ≤ L) (v : V) : -T ≤ Real.log (G.av i v) ∧ Real.log (G.av i v) ≤ 0 := by
  have h1 := hG.av_ge hT hL hi v
  have h0 : 0 < T⁻¹ := inv_pos.2 (by linarith)
  refine ⟨?_, Real.log_nonpos (h0.le.trans h1) (hG.av_le i v)⟩
  have h2 := Real.log_le_log h0 h1
  rw [Real.log_inv] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < T by linarith)
  linarith

theorem kap_mem {i : ℕ} (hi : i ≤ L) (v : V) : -T ^ 2 ≤ G.kap L i v ∧ G.kap L i v ≤ 0 := by
  have hR := hG.R_pos
  have h0 : 0 < T⁻¹ := inv_pos.2 (by linarith)
  have h1 := hG.av_ge hT hL hi v
  have h2 : (G.av i v)⁻¹ ≤ T := inv_le_of_inv_le₀ (by linarith) h1
  have h3 : 0 ≤ (G.av i v)⁻¹ := inv_nonneg.2 (h0.le.trans h1)
  have h4 : ∑ j ∈ Finset.Ico i L, G.d v / G.R * Real.log (G.av j v) ≤ 0 :=
    Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hG.d_nonneg v) hR.le)
      (hG.log_av_mem hT hL (Finset.mem_Ico.1 hj).2.le v).2
  have h5 : -T ≤ ∑ j ∈ Finset.Ico i L, G.d v / G.R * Real.log (G.av j v) := by
    have h6 : ∀ j ∈ Finset.Ico i L, -(T / G.R) ≤ G.d v / G.R * Real.log (G.av j v) := by
      intro j hj
      have h7 := (hG.log_av_mem hT hL (Finset.mem_Ico.1 hj).2.le v)
      have h8 := hG.d_nonneg v
      have h9 := hG.d_le v
      rw [div_mul_eq_mul_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hR.le
    refine le_trans ?_ (Finset.sum_le_sum h6)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h10 : ((L - i : ℕ) : ℝ) ≤ G.R := le_trans (by exact_mod_cast Nat.sub_le _ _) (hG.L_le hT hL)
    have h11 : (0 : ℝ) ≤ (L - i : ℕ) := Nat.cast_nonneg _
    have h12 : ((L - i : ℕ) : ℝ) * (T / G.R) ≤ G.R * (T / G.R) :=
      mul_le_mul_of_nonneg_right h10 (div_nonneg (by linarith) hR.le)
    have h13 : G.R * (T / G.R) = T := by field_simp
    linarith
  rw [kap]
  constructor
  · nlinarith
  · exact mul_nonpos_of_nonneg_of_nonpos h3 h4

variable {H : Finset E} (hi : H.card + 1 ≤ L)
include hi

/-- The recursion for `kap`. -/
theorem kap_eq (v : V) : G.kap L H.card v = (G.step C T r H).drop v * Real.log (G.av H.card v) +
    (1 - (G.step C T r H).drop v) * G.kap L (H.card + 1) v := by
  have hR := hG.R_pos.ne'
  have h0 : 0 < T⁻¹ := inv_pos.2 (by linarith)
  have h1 : G.av H.card v ≠ 0 := (h0.trans_le (hG.av_ge hT hL (by omega) v)).ne'
  have h2 : G.av (H.card + 1) v ≠ 0 := (h0.trans_le (hG.av_ge hT hL hi v)).ne'
  have h3 := hG.av_succ hT hL (H := H) (by omega) v
  have h4 : 1 - (G.step C T r H).drop v ≠ 0 := fun h => h2 (by rw [h3, h, mul_zero])
  rw [kap, kap, Finset.sum_eq_sum_Ico_succ_bot (by omega), h3]
  have h5 : (G.step C T r H).drop v = (G.av H.card v)⁻¹ * (G.d v / G.R) := by
    change G.d v / (G.R * G.av H.card v) = _
    field_simp
  rw [mul_add, ← mul_assoc, ← h5]
  congr 1
  field_simp

variable (hS : (G.step C T r H).Valid)
  (hq : (G.step C T r H).wdev ^ 2 ≤ (G.step C T r H).K ^ 2 * (G.step C T r H).Y / (G.step C T r H).R)
include hS hq

/-- A lower bound for the mean, over the next choice, of the logarithms of the availabilities of the vertices that
are used now plus the sum of `kap` over the vertices that stay live. -/
theorem mean_kap_ge : ∑ v ∈ G.liveV H, G.kap L H.card v - 2 * (2 * C * T ^ r) ^ 6 * (G.step C T r H).y ≤
    ∑ x ∈ G.live H, (G.step C T r H).prob x * (∑ u ∈ G.vs x, Real.log (G.av H.card u) +
      ∑ v ∈ G.liveV (insert x H), G.kap L (H.card + 1) v) := by
  set S := G.step C T r H with hSdef
  have hW := hS.W_pos
  have hy : 0 ≤ S.y := Real.sqrt_nonneg _
  have hsum : ∑ x ∈ G.live H, S.prob x = 1 := hS.sum_prob
  have h1 : ∀ f : V → ℝ, ∑ x ∈ G.live H, S.prob x * ∑ u ∈ G.vs x, f u = ∑ u ∈ G.liveV H, S.hit u * f u := by
    intro f
    have h2 := hS.sum_wt_mul_sum f
    have h3 : ∀ x ∈ G.live H, S.prob x * ∑ u ∈ G.vs x, f u = (S.wt x * ∑ u ∈ G.vs x, f u) / S.W :=
      fun x _ => by rw [StepData.prob]; ring
    have h4 : ∀ u ∈ G.liveV H, S.hit u * f u = (S.load u * f u) / S.W := fun u _ => by rw [StepData.hit]; ring
    rw [Finset.sum_congr rfl h3, Finset.sum_congr rfl h4, ← Finset.sum_div, ← Finset.sum_div]
    exact congrArg (· / S.W) h2
  set f : V → ℝ := G.kap L (H.card + 1) with hf
  have h5 : ∀ x ∈ G.live H, ∑ v ∈ G.liveV (insert x H), f v = ∑ v ∈ G.liveV H, f v - ∑ v ∈ G.vs x, f v := by
    intro x hx
    have h6 : G.liveV (insert x H) = G.liveV H \ G.vs x := by
      ext v
      rw [mem_liveV_insert, Finset.mem_sdiff]
    rw [h6, eq_sub_iff_add_eq]
    exact Finset.sum_sdiff (hS.supp_sub x hx)
  have h7 : ∑ x ∈ G.live H, S.prob x * (∑ u ∈ G.vs x, Real.log (G.av H.card u) +
      ∑ v ∈ G.liveV (insert x H), f v) = ∑ v ∈ G.liveV H, f v +
      ∑ v ∈ G.liveV H, S.hit v * (Real.log (G.av H.card v) - f v) := by
    rw [← h1, Finset.sum_congr rfl fun x hx => by rw [h5 x hx]]
    have h8 : ∀ x ∈ G.live H, S.prob x * (∑ u ∈ G.vs x, Real.log (G.av H.card u) +
        (∑ v ∈ G.liveV H, f v - ∑ v ∈ G.vs x, f v)) = S.prob x * ∑ v ∈ G.liveV H, f v +
        S.prob x * ∑ u ∈ G.vs x, (Real.log (G.av H.card u) - f u) := fun x _ => by
      rw [Finset.sum_sub_distrib]
      ring
    rw [Finset.sum_congr rfl h8, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [h7]
  have h9 : ∑ v ∈ G.liveV H, G.kap L H.card v = ∑ v ∈ G.liveV H, f v +
      ∑ v ∈ G.liveV H, S.drop v * (Real.log (G.av H.card v) - f v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hG.kap_eq hT hL hi v]
    ring
  rw [h9]
  have h10 : ∑ v ∈ G.liveV H, S.drop v * (Real.log (G.av H.card v) - f v) -
      ∑ v ∈ G.liveV H, S.hit v * (Real.log (G.av H.card v) - f v) ≤ 2 * (2 * C * T ^ r) ^ 6 * S.y := by
    rw [← Finset.sum_sub_distrib]
    have hK : T ^ 2 ≤ (2 * C * T ^ r) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [hG.T_le_K hT]) 2
    have h11 : ∀ v ∈ G.liveV H, S.drop v * (Real.log (G.av H.card v) - f v) -
        S.hit v * (Real.log (G.av H.card v) - f v) ≤ (2 * C * T ^ r) ^ 2 * |S.drop v - S.hit v| := by
      intro v _
      have h12 := hG.log_av_mem hT hL (show H.card ≤ L by omega) v
      have h13 := hG.kap_mem hT hL hi v
      have h14 : |Real.log (G.av H.card v) - f v| ≤ T ^ 2 := by
        have h15 : T ≤ T ^ 2 := by nlinarith
        rw [abs_le]
        constructor <;> linarith [h12.1, h12.2, h13.1, h13.2]
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h14.trans hK) (abs_nonneg _)
    refine (Finset.sum_le_sum h11).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hS.sum_drop_sub_hit_le hq) (sq_nonneg _)).trans (le_of_eq ?_)
    change (2 * C * T ^ r) ^ 2 * (2 * (2 * C * T ^ r) ^ 4 * S.y) = _
    ring
  linarith

/-- The mean change of the potential. -/
theorem mean_pot_le {J : Type*} [Fintype J] {ψ : J → E → ℝ} (hψ : ∀ j e, |ψ j e| ≤ C) {μ θ : ℝ} (hμ : 0 ≤ μ)
    (h1 : μ * (10 * C * r * (2 * C * T ^ r)) ≤ G.R)
    (h2 : C * (2 * (2 * C * T ^ r) ^ 5 * (G.step C T r H).y + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) +
      μ * (10 * C * r * (2 * C * T ^ r)) ^ 2 / G.R ≤ θ) (c : J → ℝ) :
    ∑ x ∈ G.live H, (G.step C T r H).prob x * G.pot C T r L ψ c μ θ (insert x H) ≤
      G.pot C T r L ψ c μ θ H +
        10 * r ^ 2 * (2 * C * T ^ r) ^ 6 / G.R * ((G.step C T r H).Y + 1) := by
  set S := G.step C T r H with hSdef
  have h3 : ∑ x ∈ G.live H, S.prob x * (G.step C T r (insert x H)).Y ≤
      S.Y + 10 * r ^ 2 * (2 * C * T ^ r) ^ 6 / G.R * (S.Y + 1) := by
    refine le_trans (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hG.Y_insert_le hT hL hi hx)
      (hS.prob_nonneg x)) ?_
    exact hS.mean_Y_le hq
  have h4 : ∀ x ∈ G.live H, S.prob x * G.pot C T r L ψ c μ θ (insert x H) =
      S.prob x * (G.step C T r (insert x H)).Y + ∑ j, S.prob x *
        Real.exp (μ * ((c j - G.track L (ψ j) (insert x H)) / G.R - θ * ((H.card + 1 : ℕ) : ℝ) / G.R)) := by
    intro x hx
    rw [pot, hG.card_insert_live hx, mul_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, Finset.sum_comm, pot]
  have h5 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    hG.mean_exp_le hT hL hi hS hq (hψ j) hμ h1 h2 (c j)
  linarith

omit hq in
theorem log_ratio_prob (x : E) : Real.log (G.β x / (G.step C T r H).prob x) =
    G.ratio x + ∑ u ∈ G.vs x, Real.log (G.av H.card u) + Real.log (G.step C T r H).W := by
  have hb := hG.b_pos x
  have hβ := hG.β_pos x
  have hW := hS.W_pos
  have hav : ∀ u ∈ G.vs x, G.av H.card u ≠ 0 := fun u _ =>
    ((inv_pos.2 (by linarith)).trans_le (hG.av_ge hT hL (by omega) u)).ne'
  have h0 := Finset.prod_ne_zero_iff.2 hav
  have h6 : (G.step C T r H).prob x = G.b x * (∏ u ∈ G.vs x, G.av H.card u)⁻¹ / (G.step C T r H).W := by
    rw [← Finset.prod_inv_distrib]
    rfl
  have h7 : G.β x / (G.step C T r H).prob x =
      G.β x / G.b x * (∏ u ∈ G.vs x, G.av H.card u) * (G.step C T r H).W := by
    rw [h6]
    field_simp
  rw [h7, Real.log_mul (mul_ne_zero (by positivity) h0) hW.ne', Real.log_mul (by positivity) h0,
    Real.log_prod hav, ratio]

omit hT hL hi in
theorem log_W_ge : Real.log G.R - 2 * (2 * C * T ^ r * (G.step C T r H).y) ≤ Real.log (G.step C T r H).W := by
  set S := G.step C T r H with hSdef
  have hR := hG.R_pos
  have hW := hS.W_pos
  have h12 := wdev_le hS hq
  have h13 := Real.log_le_sub_one_of_pos (div_pos hR hW)
  rw [Real.log_div hR.ne' hW.ne'] at h13
  have h14 : G.R / S.W - 1 ≤ 2 * S.wdev := by
    have h15 : S.wdev = |S.W - G.R| / G.R := rfl
    have h16 : G.R ≤ 2 * S.W := hS.W_ge
    have h17 := neg_abs_le (S.W - G.R)
    rw [h15, div_sub_one hW.ne', ← mul_div_assoc, div_le_div_iff₀ hW hR]
    have h18 : 0 ≤ |S.W - G.R| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h16 h18]
  linarith

/-- **One step of the count.** -/
theorem exp_main_le {J : Type*} [Fintype J] {ψ : J → E → ℝ} (hψ : ∀ j e, |ψ j e| ≤ C) {μ θ : ℝ} (hμ : 0 ≤ μ)
    (h1 : μ * (10 * C * r * (2 * C * T ^ r)) ≤ G.R)
    (h2 : C * (2 * (2 * C * T ^ r) ^ 5 * (G.step C T r H).y + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) +
      μ * (10 * C * r * (2 * C * T ^ r)) ^ 2 / G.R ≤ θ) (c : J → ℝ)
    {l lam lam' c₁ a a' : ℝ} (hlam : 0 ≤ lam) (hc₁ : 0 < c₁)
    (hl : l ≤ Real.log G.R - c₁ - (18 * C * r ^ 2 * (2 * C * T ^ r) ^ 2 +
      lam * (10 * r ^ 2 * (2 * C * T ^ r) ^ 6)) / G.R)
    (hlam' : lam + (lam * (10 * r ^ 2 * (2 * C * T ^ r) ^ 6) + 4 * (2 * C * T ^ r) ^ 12 / c₁) / G.R ≤ lam')
    (ha : a' = a + l) :
    Real.exp (a' + G.main L H - lam' * G.pot C T r L ψ c μ θ H) ≤
      ∑ x ∈ G.live H, G.β x *
        Real.exp (a + G.main L (insert x H) - lam * G.pot C T r L ψ c μ θ (insert x H)) := by
  set S := G.step C T r H with hSdef
  have hR := hG.R_pos
  have hC := hG.one_le_C
  have hW := hS.W_pos
  set K := 2 * C * T ^ r with hK
  have hK2 : 2 ≤ K := hS.two_le_K
  have hy : 0 ≤ S.y := Real.sqrt_nonneg _
  have hY : 0 ≤ S.Y := StepData.Valid.Y_nonneg
  have hsum : ∑ x ∈ G.live H, S.prob x = 1 := hS.sum_prob
  have hprob : ∀ x, 0 < S.prob x := fun x => div_pos (hG.w_pos hT hL (by omega) x) hW
  set v : E → ℝ := fun x => a + G.main L (insert x H) - lam * G.pot C T r L ψ c μ θ (insert x H) with hv
  -- Jensen's inequality
  have h3 : ∀ x ∈ G.live H, G.β x * Real.exp (v x) = S.prob x * Real.exp (Real.log (G.β x / S.prob x) + v x) := by
    intro x _
    have hβ := hG.β_pos x
    have := hprob x
    rw [Real.exp_add, Real.exp_log (by positivity)]
    field_simp
  rw [Finset.sum_congr rfl h3]
  have h4 := convexOn_exp.map_sum_le (t := G.live H) (w := S.prob)
    (p := fun x => Real.log (G.β x / S.prob x) + v x) (fun x _ => (hprob x).le) hsum fun x _ => Set.mem_univ _
  simp only [smul_eq_mul] at h4
  refine le_trans (Real.exp_le_exp.2 ?_) h4
  -- the logarithm of the choice probabilities
  have h5 : ∀ x ∈ G.live H, S.prob x * (Real.log (G.β x / S.prob x) + v x) =
      S.prob x * (∑ u ∈ G.vs x, Real.log (G.av H.card u) + ∑ v ∈ G.liveV (insert x H), G.kap L (H.card + 1) v) +
      S.prob x * (G.track L G.ratio (insert x H) - G.track L G.ratio H) +
      S.prob x * (Real.log S.W + a + (G.track L G.ratio H - ∑ e ∈ H, G.ratio e)) -
      lam * (S.prob x * G.pot C T r L ψ c μ θ (insert x H)) := by
    intro x hx
    have h6 := hG.log_ratio_prob hT hL hi hS x
    rw [h6, hv]
    simp only [main]
    rw [hG.card_insert_live hx, Finset.sum_insert (hG.notMem_of_live hx)]
    ring
  rw [Finset.sum_congr rfl h5, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, one_mul, ← Finset.mul_sum]
  have h8 := hG.mean_kap_ge hT hL hi hS hq
  have h9 := (abs_le.1 (hG.mean_track_le hT hL hi hS hq (g := G.ratio) hG.log_le)).1
  have h10 := hG.mean_pot_le hT hL hi hS hq hψ hμ h1 h2 c
  have h11 := hG.log_W_ge hS hq
  have h12 : 2 * C ≤ K := by
    have := one_le_pow₀ (n := r) hT
    rw [hK]
    nlinarith
  have hpotY : S.Y ≤ G.pot C T r L ψ c μ θ H :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [ha, main]
  exact step_arith hK2 hC h12 hR hy hY (Real.sq_sqrt (div_nonneg hY hR.le)) hpotY hlam hc₁ hl hlam' h8 h9 h10 h11

end Ok

end GreedyModel

end AntimagicTrees
