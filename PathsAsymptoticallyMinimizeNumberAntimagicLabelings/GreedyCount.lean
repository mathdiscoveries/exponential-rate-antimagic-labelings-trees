/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyJensen
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The count of the matchings

The one-step inequality is iterated. The states with a large potential are dropped; their contribution is
bounded by the trivial bound for the total weight. The result is a lower bound for the weighted number of
families of `L` pairwise disjoint options whose test sums are not too small. It takes the place of the count
of the histories in Section 6 of the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

namespace GreedyModel

variable {V E : Type*} [Fintype V] [Fintype E] (G : GreedyModel V E)

/-- The weighted number of ways to make `n` more steps from the state `H` through states with potential at
most `B`. -/
def ways (pt : Finset E → ℝ) (B : ℝ) : ℕ → Finset E → ℝ
  | 0, H => if pt H ≤ B then 1 else 0
  | n + 1, H => if pt H ≤ B then ∑ x ∈ G.live H, G.β x * ways pt B n (insert x H) else 0

/-- The matchings that consist of `H` and `n` more options and have potential at most `B`. -/
def extensions (pt : Finset E → ℝ) (B : ℝ) (n : ℕ) (H : Finset E) : Finset (Finset E) :=
  Finset.univ.filter fun K => H ⊆ K ∧ K.card = H.card + n ∧ G.IsMatching K ∧ pt K ≤ B

variable {G}

namespace Ok

variable {C T : ℝ} {r L : ℕ} (hG : G.Ok C r)
include hG

theorem ways_nonneg (pt : Finset E → ℝ) (B : ℝ) (n : ℕ) (H : Finset E) : 0 ≤ G.ways pt B n H := by
  induction n generalizing H with
  | zero => rw [ways]; split_ifs <;> norm_num
  | succ n ih =>
    rw [ways]
    split_ifs
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (hG.β_pos x).le (ih _)
    · exact le_rfl

/-- Every family of `n` options is found in at most `n!` orders. -/
theorem ways_le (pt : Finset E → ℝ) (B : ℝ) (n : ℕ) (H : Finset E) (hH : G.IsMatching H) :
    G.ways pt B n H ≤ n.factorial * ∑ K ∈ G.extensions pt B n H, ∏ e ∈ K \ H, G.β e := by
  induction n generalizing H with
  | zero =>
    rw [ways]
    split_ifs with h
    · have h1 : H ∈ G.extensions pt B 0 H := Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.Subset.refl _, rfl, hH, h⟩
      have h2 := Finset.single_le_sum (f := fun K => ∏ e ∈ K \ H, G.β e)
        (fun K _ => Finset.prod_nonneg fun e _ => (hG.β_pos e).le) h1
      simpa using h2
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun K _ =>
        Finset.prod_nonneg fun e _ => (hG.β_pos e).le)
  | succ n ih =>
    have hnn : 0 ≤ ∑ K ∈ G.extensions pt B (n + 1) H, ∏ e ∈ K \ H, G.β e :=
      Finset.sum_nonneg fun K _ => Finset.prod_nonneg fun e _ => (hG.β_pos e).le
    rw [ways]
    split_ifs with h
    · have h1 : ∀ x ∈ G.live H, G.β x * G.ways pt B n (insert x H) ≤
          n.factorial * ∑ K ∈ G.extensions pt B n (insert x H), ∏ e ∈ K \ H, G.β e := by
        intro x hx
        have hxH := hG.notMem_of_live hx
        refine (mul_le_mul_of_nonneg_left (ih _ (isMatching_insert hH hx)) (hG.β_pos x).le).trans (le_of_eq ?_)
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun K hK => ?_
        have hxK : x ∈ K := (Finset.mem_filter.1 hK).2.1 (Finset.mem_insert_self _ _)
        rw [← Finset.mul_prod_erase (K \ H) _ (Finset.mem_sdiff.2 ⟨hxK, hxH⟩), Finset.sdiff_insert]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      -- count the pairs of a family and one of its new members
      have h2 : ∑ x ∈ G.live H, ∑ K ∈ G.extensions pt B n (insert x H), ∏ e ∈ K \ H, G.β e ≤
          ∑ x, ∑ K ∈ G.extensions pt B (n + 1) H, if x ∈ K \ H then ∏ e ∈ K \ H, G.β e else 0 := by
        refine le_trans (Finset.sum_le_sum fun x hx => ?_) (Finset.sum_le_univ_sum_of_nonneg fun x =>
          Finset.sum_nonneg fun K _ => by
            split_ifs
            · exact Finset.prod_nonneg fun e _ => (hG.β_pos e).le
            · exact le_rfl)
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) fun K _ _ =>
          Finset.prod_nonneg fun e _ => (hG.β_pos e).le
        obtain ⟨-, h3, h4, h5, h6⟩ := Finset.mem_filter.1 hK
        rw [hG.card_insert_live hx] at h4
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.subset_insert _ _).trans h3, by omega, h5, h6⟩, Finset.mem_sdiff.2
          ⟨h3 (Finset.mem_insert_self _ _), hG.notMem_of_live hx⟩⟩
      refine h2.trans (le_of_eq ?_)
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      obtain ⟨-, h3, h4, -, -⟩ := Finset.mem_filter.1 hK
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset h3]
      congr 2
      omega
    · exact mul_nonneg (Nat.cast_nonneg _) hnn

variable (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L))
include hT hL

theorem main_le {H : Finset E} (hi : H.card ≤ L) :
    G.main L H ≤ (L - H.card) / G.R * (C * (2 * C * T ^ r) * G.R) := by
  have hR := hG.R_pos
  have hC := hG.one_le_C
  have hi' : (H.card : ℝ) ≤ L := by exact_mod_cast hi
  have h1 : ∑ v ∈ G.liveV H, G.kap L H.card v ≤ 0 :=
    Finset.sum_nonpos fun v _ => (hG.kap_mem hT hL hi v).2
  have h2 : G.track L G.ratio H - ∑ e ∈ H, G.ratio e = (L - H.card) / G.R * G.liveSum G.ratio H := by
    rw [track]; ring
  have h3 : G.liveSum G.ratio H ≤ C * (2 * C * T ^ r) * G.R := by
    have h4 : ∀ e ∈ G.live H, G.w H.card e * G.ratio e ≤ C * ∑ ρ ∈ G.rows, if ρ ∈ G.vs e then G.w H.card e else 0 := by
      intro e _
      have h5 : ∑ ρ ∈ G.rows, (if ρ ∈ G.vs e then G.w H.card e else 0) = G.w H.card e := by
        obtain ⟨ρ, hρ⟩ := hG.exists_row e
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm, hρ, Finset.sum_singleton]
      rw [h5, mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hG.log_le e)) (hG.w_nonneg hT hL hi e)
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h6 : ∀ ρ ∈ G.rows, ∑ e ∈ G.live H, (if ρ ∈ G.vs e then G.w H.card e else 0) ≤ T ^ r * C := fun ρ _ =>
      hG.sum_live_le hT hL hi H (fun e => ρ ∈ G.vs e) (hG.degree ρ)
    refine (Finset.sum_le_sum h6).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    change T ^ r * C * G.R ≤ _
    refine mul_le_mul_of_nonneg_right ?_ hR.le
    have : 0 ≤ C * T ^ r := by positivity
    linarith
  rw [main, h2]
  have h7 : (0 : ℝ) ≤ (L - H.card) / G.R := div_nonneg (by linarith) hR.le
  linarith [mul_le_mul_of_nonneg_left h3 h7]

omit hT hL in
theorem sum_β_le (H : Finset E) : ∑ x ∈ G.live H, G.β x ≤ C * Real.exp C * G.R := by
  have h1 : ∀ x, G.β x ≤ Real.exp C * G.b x := fun x => by
    have hb := hG.b_pos x
    have h2 := (Real.log_le_iff_le_exp (div_pos (hG.β_pos x) hb)).1 ((le_abs_self _).trans (hG.log_le x))
    rwa [div_le_iff₀ hb] at h2
  have h3 : ∑ x, G.b x = ∑ ρ ∈ G.rows, ∑ e, if ρ ∈ G.vs e then G.b e else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨ρ, hρ⟩ := hG.exists_row e
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm, hρ, Finset.sum_singleton]
  calc ∑ x ∈ G.live H, G.β x ≤ ∑ x, G.β x := Finset.sum_le_univ_sum_of_nonneg fun x => (hG.β_pos x).le
    _ ≤ ∑ x, Real.exp C * G.b x := Finset.sum_le_sum fun x _ => h1 x
    _ = Real.exp C * ∑ x, G.b x := by rw [Finset.mul_sum]
    _ ≤ Real.exp C * ∑ _ρ ∈ G.rows, C := by
        rw [h3]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ => hG.degree ρ) (Real.exp_pos _).le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, R]; ring

/-- **The recursion.** -/
theorem exp_le_ways {J : Type*} [Fintype J] {ψ : J → E → ℝ} (hψ : ∀ j e, |ψ j e| ≤ C) {μ θ : ℝ} (hμ : 0 ≤ μ)
    (c : J → ℝ) {l lam c₁ ε₁ : ℝ} (hlam : 0 ≤ lam) (hc₁ : 0 < c₁) (hε₁ : 0 ≤ ε₁)
    (hR1 : 4 * r * (2 * C * T ^ r) ≤ G.R) (hε₁K : 4 * (2 * C * T ^ r) ^ 2 * ε₁ ≤ 1)
    (h1 : μ * (10 * C * r * (2 * C * T ^ r)) ≤ G.R)
    (h2 : C * (2 * (2 * C * T ^ r) ^ 5 * √ε₁ + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) +
      μ * (10 * C * r * (2 * C * T ^ r)) ^ 2 / G.R ≤ θ)
    (hlam1 : 4 * (2 * C * T ^ r) ^ 12 / c₁ ≤ lam)
    (hl : l ≤ Real.log G.R - c₁ - (18 * C * r ^ 2 * (2 * C * T ^ r) ^ 2 +
      lam * Real.exp (10 * r ^ 2 * (2 * C * T ^ r) ^ 6 + 1) * (10 * r ^ 2 * (2 * C * T ^ r) ^ 6)) / G.R)
    (n : ℕ) (H : Finset E) (hH : G.IsMatching H) (hn : H.card + n = L) :
    Real.exp (n * l + G.main L H -
        lam * (1 + (10 * r ^ 2 * (2 * C * T ^ r) ^ 6 + 1) / G.R) ^ n * G.pot C T r L ψ c μ θ H) ≤
      G.ways (G.pot C T r L ψ c μ θ) (ε₁ * G.R) n H +
        (C * Real.exp C * G.R) ^ n * Real.exp ((C * (2 * C * T ^ r) - lam * ε₁) * G.R) := by
  have hR := hG.R_pos
  have hC := hG.one_le_C
  have hK2 := hG.T_le_K hT
  set K := 2 * C * T ^ r with hK
  set D := 10 * (r : ℝ) ^ 2 * K ^ 6 + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  set F := G.pot C T r L ψ c μ θ with hF
  have hF0 : ∀ H, 0 ≤ F H := fun H => add_nonneg StepData.Valid.Y_nonneg
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hCe : 1 ≤ C * Real.exp C := by
    have := Real.add_one_le_exp C
    nlinarith
  have hpow1 : ∀ n : ℕ, 1 ≤ (1 + D / G.R) ^ n := fun n => one_le_pow₀ (by
    have := div_nonneg hD0 hR.le
    linarith)
  have hlogR : l ≤ Real.log G.R := by
    have : 0 ≤ (18 * C * r ^ 2 * K ^ 2 + lam * Real.exp D * (10 * r ^ 2 * K ^ 6)) / G.R := by positivity
    linarith
  -- states with a large potential
  have hbad : ∀ n : ℕ, ∀ H : Finset E, H.card + n = L → ¬ F H ≤ ε₁ * G.R →
      Real.exp (n * l + G.main L H - lam * (1 + D / G.R) ^ n * F H) ≤
        (C * Real.exp C * G.R) ^ n * Real.exp ((C * K - lam * ε₁) * G.R) := by
    intro n H hn hb
    push Not at hb
    have h3 : G.main L H ≤ C * K * G.R := by
      refine (hG.main_le hT hL (by omega)).trans (mul_le_of_le_one_left (by positivity) ?_)
      rw [div_le_one hR]
      have := hG.L_le hT hL
      have h4 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
      linarith
    have h4 : lam * (ε₁ * G.R) ≤ lam * (1 + D / G.R) ^ n * F H := by
      have h5 : lam * 1 ≤ lam * (1 + D / G.R) ^ n := mul_le_mul_of_nonneg_left (hpow1 n) hlam
      calc lam * (ε₁ * G.R) ≤ lam * F H := mul_le_mul_of_nonneg_left hb.le hlam
        _ ≤ lam * (1 + D / G.R) ^ n * F H := mul_le_mul_of_nonneg_right (by linarith) (hF0 H)
    have h5 : (n : ℝ) * l ≤ n * Real.log G.R := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg n)
    calc Real.exp _ ≤ Real.exp (n * Real.log G.R + (C * K - lam * ε₁) * G.R) := Real.exp_le_exp.2 (by linarith)
      _ = G.R ^ n * Real.exp ((C * K - lam * ε₁) * G.R) := by
          rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le ?_ n) (Real.exp_pos _).le
          exact le_mul_of_one_le_left hR.le hCe
  induction n generalizing H with
  | zero =>
    by_cases h : F H ≤ ε₁ * G.R
    · rw [ways, ite_eq_left h]
      have h3 := hG.main_le hT hL (H := H) (by omega)
      have h4 : (H.card : ℝ) = L := by exact_mod_cast hn
      rw [h4, sub_self, zero_div, zero_mul] at h3
      have h5 : 0 ≤ lam * (1 + D / G.R) ^ 0 * F H := by
        have := hF0 H
        positivity
      have h6 : Real.exp (((0 : ℕ) : ℝ) * l + G.main L H - lam * (1 + D / G.R) ^ 0 * F H) ≤ 1 :=
        Real.exp_le_one_iff.2 (by push_cast; linarith)
      have h7 : 0 ≤ (C * Real.exp C * G.R) ^ 0 * Real.exp ((C * K - lam * ε₁) * G.R) := by positivity
      linarith
    · have := hbad 0 H hn h
      have h3 := hG.ways_nonneg F (ε₁ * G.R) 0 H
      linarith
  | succ n ih =>
    by_cases h : F H ≤ ε₁ * G.R
    · have hY : (G.step C T r H).Y ≤ ε₁ * G.R :=
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).trans h
      have hY0 := StepData.Valid.Y_nonneg (S := G.step C T r H)
      have hi : H.card + 1 ≤ L := by omega
      have hS := hG.valid hT hL hR1 hH (by omega) (by
        have : 0 ≤ 4 * K ^ 2 := by positivity
        have h3 := mul_le_mul_of_nonneg_left hY this
        have h4 := mul_le_mul_of_nonneg_right hε₁K hR.le
        linarith)
      have hq := hG.wdev_sq_le hT hL hH (H := H) (by omega)
      have hy : (G.step C T r H).y ≤ √ε₁ := Real.sqrt_le_sqrt ((div_le_iff₀ hR).2 hY)
      have h2' : C * (2 * K ^ 5 * (G.step C T r H).y + 18 * r ^ 2 * K ^ 2 / G.R) +
          μ * (10 * C * r * K) ^ 2 / G.R ≤ θ := by
        refine le_trans ?_ h2
        have : 0 ≤ 2 * K ^ 5 := by positivity
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy this) (by linarith : 0 ≤ C)
        rw [mul_add, mul_add]
        linarith
      set lam1 := lam * (1 + D / G.R) ^ n with hlam1'
      have hl1 : lam ≤ lam1 := le_mul_of_one_le_right hlam (hpow1 n)
      have hl2 : lam1 ≤ lam * Real.exp D := by
        refine mul_le_mul_of_nonneg_left ?_ hlam
        have h3 : 1 + D / G.R ≤ Real.exp (D / G.R) := by
          have := Real.add_one_le_exp (D / G.R)
          linarith
        refine (pow_le_pow_left₀ (by have := div_nonneg hD0 hR.le; linarith) h3 n).trans ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have h4 : (n : ℝ) ≤ G.R := le_trans (by exact_mod_cast (by omega : n ≤ L)) (hG.L_le hT hL)
        rw [← mul_div_assoc, div_le_iff₀ hR]
        nlinarith
      have h3 := hG.exp_main_le hT hL hi hS hq hψ hμ h1 h2' c (l := l) (lam := lam1)
        (lam' := lam * (1 + D / G.R) ^ (n + 1)) (c₁ := c₁) (a := n * l) (a' := ((n + 1 : ℕ) : ℝ) * l)
        (hlam.trans hl1) hc₁ (by
          refine hl.trans ?_
          have h4 : lam1 * (10 * r ^ 2 * K ^ 6) ≤ lam * Real.exp D * (10 * r ^ 2 * K ^ 6) :=
            mul_le_mul_of_nonneg_right hl2 (by positivity)
          have h5 : (18 * C * r ^ 2 * K ^ 2 + lam1 * (10 * r ^ 2 * K ^ 6)) / G.R ≤
              (18 * C * r ^ 2 * K ^ 2 + lam * Real.exp D * (10 * r ^ 2 * K ^ 6)) / G.R :=
            div_le_div_of_nonneg_right (by linarith) hR.le
          linarith) (by
          have h4 : lam * (1 + D / G.R) ^ (n + 1) = lam1 + lam1 * D / G.R := by
            rw [pow_succ, hlam1']; ring
          rw [h4]
          have h5 : lam1 * (10 * r ^ 2 * K ^ 6) + 4 * K ^ 12 / c₁ ≤ lam1 * D := by
            rw [hD, mul_add, mul_one]
            linarith
          have h6 := div_le_div_of_nonneg_right h5 hR.le
          linarith) (by push_cast; ring)
      refine h3.trans ?_
      rw [ways, ite_eq_left h]
      have h7 : ∀ x ∈ G.live H, G.β x * Real.exp (n * l + G.main L (insert x H) - lam1 * F (insert x H)) ≤
          G.β x * G.ways F (ε₁ * G.R) n (insert x H) +
            G.β x * ((C * Real.exp C * G.R) ^ n * Real.exp ((C * K - lam * ε₁) * G.R)) := by
        intro x hx
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left (ih _ (isMatching_insert hH hx) ?_) (hG.β_pos x).le
        rw [hG.card_insert_live hx]
        omega
      refine (Finset.sum_le_sum h7).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have h8 := mul_le_mul_of_nonneg_right (hG.sum_β_le H)
        (by positivity : 0 ≤ (C * Real.exp C * G.R) ^ n * Real.exp ((C * K - lam * ε₁) * G.R))
      have h9 : (C * Real.exp C * G.R) ^ (n + 1) * Real.exp ((C * K - lam * ε₁) * G.R) =
          C * Real.exp C * G.R * ((C * Real.exp C * G.R) ^ n * Real.exp ((C * K - lam * ε₁) * G.R)) := by
        rw [pow_succ]; ring
      rw [h9]
      linarith
    · have := hbad (n + 1) H hn h
      have h3 := hG.ways_nonneg F (ε₁ * G.R) (n + 1) H
      linarith

end Ok

end GreedyModel

end AntimagicTrees
