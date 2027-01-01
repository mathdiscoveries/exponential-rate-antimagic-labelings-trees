/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyCount
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.RateBound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The random greedy theorem

The final form of the count that replaces Lemma 3.1 and the count of the histories in Section 6 of the written
proof. Let `1 ≤ C`, `1 ≤ T`, `0 < δ` and `0 < e₂`. There are `ε > 0` and `R₀`, which depend only on `C`, `T`, `δ`,
`e₂`, `r` and `q`, with the following property. Let `G` be a model with `G.Ok C r` and with `R ≥ R₀` rows, let
`R ≤ T (R - L)`, and let `ψ j` be at most `R ^ q` test functions with `|ψ j e| ≤ C`. If the sum of the squared
deviations of the degrees from their targets is at most `ε R`, then the number of families `H` of `L` pairwise disjoint
options with `∑ e ∈ H, ψ j e ≥ (L / R) ∑ e, b e * ψ j e - e₂ R` for all `j`, where `H` has the weight `∏ e ∈ H, β e`,
is at least `(R ^ L / L!) exp (- ∑ D (d v) + (L / R) ∑ b log (β / b) - δ R)`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical
open Filter Topology

/-- The convexity of `D`: a chord lies above the tangent at the left end. -/
theorem D_sub_ge {x y : ℝ} (hxy : x ≤ y) (hx : x < 1) (hy : y ≤ 1) :
    -((y - x) * Real.log (1 - x)) ≤ D y - D x := by
  have hx' : 0 < 1 - x := by linarith
  have key : -(y - x) ≤ (1 - y) * (Real.log (1 - y) - Real.log (1 - x)) := by
    rcases eq_or_lt_of_le hy with rfl | hy'
    · simp only [sub_self, zero_mul]; linarith
    · have hy0 : 0 < 1 - y := by linarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx' hy0)
      rw [Real.log_div hx'.ne' hy0.ne'] at h1
      have h2 : (1 - y) * ((1 - x) / (1 - y) - 1) = y - x := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left h1 hy0.le]
  rw [D, D]
  linarith

/-- The sum of the logarithms of the availabilities, each with the weight `d / R`, is at least `-D d`. -/
theorem sum_log_ge {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hR : 0 < R) (L : ℕ) (hL : (L : ℝ) < R) :
    -D d ≤ ∑ j ∈ Finset.range L, d / R * Real.log (1 - d * j / R) := by
  have h1 : ∀ n : ℕ, (n : ℝ) ≤ L → -D (d * n / R) ≤ ∑ j ∈ Finset.range n, d / R * Real.log (1 - d * j / R) := by
    intro n
    induction n with
    | zero => intro _; simp [D]
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [Finset.sum_range_succ]
      have h2 := ih (by linarith)
      have h3 : d * n / R < 1 := by
        rw [div_lt_one hR]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have h4 : d * (n + 1) / R ≤ 1 := by
        rw [div_le_one hR]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have h5 := D_sub_ge (x := d * n / R) (y := d * (n + 1) / R)
        (div_le_div_of_nonneg_right (by nlinarith) hR.le) h3 h4
      have h6 : d * (n + 1) / R - d * n / R = d / R := by ring
      rw [h6] at h5
      linarith
  refine le_trans ?_ (h1 L le_rfl)
  rw [neg_le_neg_iff]
  have h2 : d * L / R ≤ d := by
    rw [div_le_iff₀ hR]
    exact mul_le_mul_of_nonneg_left hL.le hd0
  exact D_mono (div_nonneg (mul_nonneg hd0 (Nat.cast_nonneg L)) hR.le) h2 hd1

namespace GreedyModel

variable {V E : Type*} [Fintype V] [Fintype E] {G : GreedyModel V E}

theorem live_empty : G.live ∅ = Finset.univ := by simp [live]

theorem liveV_empty : G.liveV ∅ = Finset.univ := by simp [liveV]

theorem w_zero (e : E) : G.w 0 e = G.b e := by simp [w, av]

theorem track_empty (L : ℕ) (g : E → ℝ) : G.track L g ∅ = L / G.R * ∑ e, G.b e * g e := by
  simp [track, liveSum, live_empty, w_zero]

theorem main_empty_ge {C T : ℝ} {r L : ℕ} (hG : G.Ok C r) (hL : (L : ℝ) < G.R) :
    -(∑ v, D (G.d v)) + L / G.R * ∑ e, G.b e * G.ratio e ≤ G.main L ∅ := by
  have hR := hG.R_pos
  rw [main, track_empty, liveV_empty, Finset.sum_empty, sub_zero]
  have h1 : ∀ v ∈ Finset.univ, -D (G.d v) ≤ G.kap L (∅ : Finset E).card v := by
    intro v _
    have h2 := sum_log_ge (hG.d_nonneg v) (hG.d_le v) hR L hL
    rw [Finset.card_empty, kap]
    have h3 : (G.av 0 v)⁻¹ = 1 := by simp [av]
    rw [h3, one_mul, ← Finset.range_eq_Ico]
    exact h2
  have h4 := Finset.sum_le_sum h1
  rw [Finset.sum_neg_distrib] at h4
  linarith

theorem Y_empty (C T : ℝ) (r : ℕ) :
    (G.step C T r ∅).Y = ∑ v, (∑ e, (if v ∈ G.vs e then G.b e else 0) - G.d v) ^ 2 := by
  have h1 : ∀ v, (G.step C T r ∅).deg v = ∑ e, if v ∈ G.vs e then G.b e else 0 := by
    intro v
    change G.av 0 v * ∑ e ∈ G.live ∅, (if v ∈ G.vs e then G.w 0 e else 0) = _
    have h3 : G.av 0 v = 1 := by simp [av]
    rw [h3, one_mul, live_empty]
    simp only [w_zero]
  change ∑ v ∈ G.liveV ∅, ((G.step C T r ∅).deg v - G.d v) ^ 2 = _
  rw [liveV_empty]
  simp only [h1]

/-- A crude lower bound for the main term. -/
theorem main_empty_ge' {C T : ℝ} {r L : ℕ} (hG : G.Ok C r) (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) :
    -((C * T ^ 2 + C * C) * G.R) ≤ G.main L ∅ := by
  have hR := hG.R_pos
  have hC := hG.one_le_C
  have hLR := hG.L_le hT hL
  rw [main, track_empty, liveV_empty, Finset.sum_empty, sub_zero]
  have h1 : ∀ v ∈ Finset.univ, -T ^ 2 ≤ G.kap L (∅ : Finset E).card v := fun v _ =>
    (hG.kap_mem hT hL (by simp) v).1
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : (Fintype.card V : ℝ) * T ^ 2 ≤ C * G.R * T ^ 2 :=
    mul_le_mul_of_nonneg_right hG.card_V (sq_nonneg _)
  have h4 : ∑ e, G.b e ≤ C * G.R := by
    have h5 : ∑ x, G.b x = ∑ ρ ∈ G.rows, ∑ e, if ρ ∈ G.vs e then G.b e else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨ρ, hρ⟩ := hG.exists_row e
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm, hρ, Finset.sum_singleton]
    rw [h5]
    refine (Finset.sum_le_sum fun ρ _ => hG.degree ρ).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, R, mul_comm]
  have h6 : -(C * (C * G.R)) ≤ ∑ e, G.b e * G.ratio e := by
    have h7 : ∀ e ∈ Finset.univ, -(C * G.b e) ≤ G.b e * G.ratio e := fun e _ => by
      have h8 := (abs_le.1 (hG.log_le e)).1
      have h9 := mul_le_mul_of_nonneg_left h8 (hG.b_pos e).le
      rw [ratio]
      linarith
    refine le_trans ?_ (Finset.sum_le_sum h7)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left h4 (by linarith)
  have h7 : -(C * (C * G.R)) ≤ L / G.R * ∑ e, G.b e * G.ratio e := by
    have h8 : (0 : ℝ) ≤ L / G.R := div_nonneg (Nat.cast_nonneg _) hR.le
    have h9 : L / G.R ≤ 1 := (div_le_one hR).2 hLR
    have h10 := mul_le_mul_of_nonneg_left h6 h8
    have h11 : 0 ≤ C * (C * G.R) := by positivity
    nlinarith
  linarith

end GreedyModel

namespace GreedyModel

variable {V E J : Type*} [Fintype V] [Fintype E] [Fintype J] {G : GreedyModel V E}

/-- The potential of the empty state: the thresholds of the tests lie below the starting values, so that the
exponential terms together are at most one. -/
theorem pot_empty_le {C T e₂ ε κ : ℝ} {r L q : ℕ} (hG : G.Ok C r) (hR1 : 1 ≤ G.R) (he₂ : 0 < e₂)
    (hκ : κ = 4 * ((q : ℝ) + 1) / e₂) (ψ : J → E → ℝ) (hJ : (Fintype.card J : ℝ) ≤ G.R ^ q)
    (hY : ∑ v, (∑ e, (if v ∈ G.vs e then G.b e else 0) - G.d v) ^ 2 ≤ ε * G.R) :
    G.pot C T r L ψ (fun j => G.track L (ψ j) ∅ - e₂ / 4 * G.R) (κ * Real.log G.R) (e₂ / 4) ∅ ≤
      ε * G.R + 1 := by
  have hR := hG.R_pos
  rw [pot, Y_empty]
  refine add_le_add hY ?_
  have h3 : ∀ j, Real.exp (κ * Real.log G.R * ((G.track L (ψ j) ∅ - e₂ / 4 * G.R - G.track L (ψ j) ∅) / G.R -
      e₂ / 4 * ((∅ : Finset E).card : ℝ) / G.R)) = Real.exp (-((q + 1) * Real.log G.R)) := by
    intro j
    congr 1
    rw [Finset.card_empty, hκ]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : Real.exp (-((q + 1) * Real.log G.R)) = (G.R ^ (q + 1))⁻¹ := by
    rw [Real.exp_neg, ← Nat.cast_succ, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h4]
  calc (Fintype.card J : ℝ) * (G.R ^ (q + 1))⁻¹ ≤ G.R ^ q * (G.R ^ (q + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = G.R⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ 1 := inv_le_one_of_one_le₀ hR1

/-- A final state with a small potential passes every test. -/
theorem test_of_pot_le {C T e₂ κ : ℝ} {r L q : ℕ} (hG : G.Ok C r) (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L))
    (hR1 : 1 ≤ G.R) (he₂ : 0 < e₂) (hκ : κ = 4 * ((q : ℝ) + 1) / e₂) (ψ : J → E → ℝ) {H : Finset E}
    (h4 : H.card = L) (hY0 : 0 ≤ (G.step C T r H).Y)
    (h6 : G.pot C T r L ψ (fun j => G.track L (ψ j) ∅ - e₂ / 4 * G.R) (κ * Real.log G.R) (e₂ / 4) H ≤ G.R)
    (j : J) : L / G.R * ∑ e, G.b e * ψ j e - e₂ * G.R ≤ ∑ e ∈ H, ψ j e := by
  have hR := hG.R_pos
  have hLR := hG.L_le hT hL
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  set a := G.track L (ψ j) ∅ - e₂ / 4 * G.R with ha
  have h7 : Real.exp (κ * Real.log G.R * ((a - G.track L (ψ j) H) / G.R - e₂ / 4 * H.card / G.R)) ≤ G.R := by
    have h8 := Finset.single_le_sum
      (f := fun j => Real.exp (κ * Real.log G.R *
        ((G.track L (ψ j) ∅ - e₂ / 4 * G.R - G.track L (ψ j) H) / G.R - e₂ / 4 * H.card / G.R)))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    rw [pot] at h6
    exact h8.trans (by linarith)
  have h13 : G.track L (ψ j) H = ∑ e ∈ H, ψ j e := by
    rw [track, h4, sub_self, zero_div, zero_mul, add_zero]
  rw [← Real.le_log_iff_exp_le hR, h13, h4] at h7
  rw [← track_empty]
  have hlogR : 0 ≤ Real.log G.R := Real.log_nonneg hR1
  by_cases hlog0 : Real.log G.R = 0
  · -- then `R = 1` and `L = 0`
    have h14 : G.R = 1 := by
      rcases Real.log_eq_zero.1 hlog0 with h | h | h <;> linarith
    have h15 : L = 0 := by
      have h16 : (L : ℝ) < 1 := by
        by_contra h
        push Not at h
        have h17 : T * (G.R - L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      exact Nat.lt_one_iff.1 (by exact_mod_cast h16)
    have h16 : H = ∅ := Finset.card_eq_zero.1 (h4.trans h15)
    rw [track_empty, h15, h16]
    simp only [Nat.cast_zero, zero_div, zero_mul, Finset.sum_empty]
    nlinarith
  · have hlogpos : 0 < Real.log G.R := lt_of_le_of_ne hlogR (Ne.symm hlog0)
    have h14 : κ * ((a - ∑ e ∈ H, ψ j e) / G.R - e₂ / 4 * L / G.R) ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hlogpos
      linarith
    have h15 : (a - ∑ e ∈ H, ψ j e) / G.R - e₂ / 4 * L / G.R ≤ e₂ / 4 := by
      have h16 : 1 / κ ≤ e₂ / 4 := by
        rw [hκ, one_div_div]
        refine div_le_div_of_nonneg_left he₂.le (by norm_num) ?_
        have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        linarith
      refine le_trans ?_ h16
      rw [le_div_iff₀ hκ0]
      linarith
    rw [← sub_div, div_le_iff₀ hR] at h15
    have h17 : e₂ / 4 * L ≤ e₂ / 4 * G.R := mul_le_mul_of_nonneg_left hLR (by positivity)
    have h18 : 0 < e₂ * G.R := by positivity
    linarith

end GreedyModel

/-- The two largeness conditions on `R` that contain a logarithm. -/
theorem exists_log_small (κ B θ : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B) (hθ : 0 < θ) :
    ∃ R₁ : ℝ, ∀ R ≥ R₁, 1 ≤ R → κ * Real.log R * B ≤ R ∧ κ * Real.log R * B ^ 2 / R ≤ θ := by
  have hlim : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ev1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (κ * B + 1) by positivity))
  have ev2 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < θ / (κ * B ^ 2 + 1) by positivity))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨R₁, fun R hR h1 => ?_⟩
  obtain ⟨hlog1, hlog2⟩ := hR₁ R hR
  have hR0 : 0 < R := by linarith
  have hl : 0 ≤ Real.log R := Real.log_nonneg h1
  constructor
  · rw [div_lt_iff₀ hR0, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at hlog1
    linarith
  · rw [div_lt_iff₀ hR0, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hlog2
    rw [div_le_iff₀ hR0]
    linarith

/-- The threshold for the potential lies below `R`. -/
theorem eps_mul_le {K ε R : ℝ} (hK : 2 ≤ K) (h0 : 0 ≤ ε) (h : 4 * K ^ 2 * ε ≤ 1) (hR : 0 ≤ R) : ε * R ≤ R := by
  have h1 : 4 ≤ K ^ 2 := by nlinarith
  have h2 : 4 * ε ≤ K ^ 2 * ε := mul_le_mul_of_nonneg_right h1 h0
  have h3 : ε ≤ 1 := by linarith
  calc ε * R ≤ 1 * R := mul_le_mul_of_nonneg_right h3 hR
    _ = R := one_mul R

/-- The growth factors of the recursion stay bounded. -/
theorem pow_le_exp {x R : ℝ} {L : ℕ} (hR : 0 < R) (hx : 0 ≤ x) (hL : (L : ℝ) ≤ R) :
    (1 + x / R) ^ L ≤ Real.exp x := by
  have h3 : 1 + x / R ≤ Real.exp (x / R) := by
    have := Real.add_one_le_exp (x / R)
    linarith
  refine (pow_le_pow_left₀ (by positivity) h3 L).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  rw [← mul_div_assoc, div_le_iff₀ hR, mul_comm x]
  exact mul_le_mul_of_nonneg_right hL hx

/-- The arithmetic at the end of the proof of the random greedy theorem. -/
theorem greedy_arith {L R l X M P δ lam lamE cR c₁ ε₁ lR a A K : ℝ} (hR : 0 < R) (hL0 : 0 ≤ L) (hLR : L ≤ R)
    (hX : X = L * l + M - P) (hl : l = lR - c₁ - cR / R) (hc₁ : c₁ = δ / 4) (hδ : 0 < δ) (hcR : 0 ≤ cR)
    (hP : P ≤ δ / 4 * R + lamE) (hRe : 2 * (cR + lamE + 1) ≤ R * δ) (hM : -(A * R) ≤ M) (ha0 : 0 ≤ a)
    (ha : a + K + A + 2 * δ + 1 ≤ lam * ε₁) (hlamE : 0 ≤ lamE) :
    L * lR + M - δ * R ≤ X - 1 ∧ L * (a + lR) + (K - lam * ε₁) * R ≤ X - 1 := by
  have h3 : L * c₁ ≤ R * c₁ := mul_le_mul_of_nonneg_right hLR (by linarith)
  have h4 : L * (cR / R) ≤ cR := by
    rw [← mul_div_assoc, div_le_iff₀ hR]
    nlinarith
  have h5 : L * l = L * lR - L * c₁ - L * (cR / R) := by rw [hl]; ring
  have h7 := mul_le_mul_of_nonneg_right ha hR.le
  have h8 : L * a ≤ R * a := mul_le_mul_of_nonneg_right hLR ha0
  have h9 : 0 < R * δ := mul_pos hR hδ
  rw [hc₁] at h3 h5
  constructor
  · rw [hX, h5]; linarith
  · rw [hX, h5]; linarith

open GreedyModel in
/-- The random greedy theorem with explicit constants. -/
theorem greedy_core {C T δ e₂ K θ ε₁ c₁ D₀ lam cR lamE ε κ B : ℝ} {r q : ℕ} (hC : 1 ≤ C) (hT : 1 ≤ T) (hδ : 0 < δ)
    (he₂ : 0 < e₂) (hK : K = 2 * C * T ^ r) (hK2 : 2 ≤ K) (hθ : θ = e₂ / 4) (hε₁0 : 0 < ε₁)
    (hε₁K : 4 * K ^ 2 * ε₁ ≤ 1) (hε₁b : ε₁ ≤ (θ / (6 * C * K ^ 5)) ^ 2) (hc₁ : c₁ = δ / 4)
    (hD₀ : D₀ = 10 * (r : ℝ) ^ 2 * K ^ 6) (hlam0 : 0 < lam) (hlam1 : 4 * K ^ 12 / c₁ ≤ lam)
    (hlam2 : C * Real.exp C + C * K + (C * T ^ 2 + C * C) + 2 * δ + 1 ≤ lam * ε₁)
    (hlamE : lamE = lam * Real.exp (D₀ + 1)) (hcR : cR = 18 * C * r ^ 2 * K ^ 2 + lamE * D₀)
    (hε : ε = δ / (4 * lamE)) (hκ : κ = 4 * ((q : ℝ) + 1) / e₂) (hB : B = 10 * C * r * K)
    {V E J : Type*} [Fintype V] [Fintype E] [Fintype J] {G : GreedyModel V E}
    (hG : G.Ok C r) {L : ℕ} (hL : G.R ≤ T * (G.R - L)) {ψ : J → E → ℝ} (hψ : ∀ j e, |ψ j e| ≤ C)
    (hJ : (Fintype.card J : ℝ) ≤ G.R ^ q)
    (hY : ∑ v, (∑ e, (if v ∈ G.vs e then G.b e else 0) - G.d v) ^ 2 ≤ ε * G.R)
    (hRb : 1 ≤ G.R) (hRc : 4 * r * K ≤ G.R) (hRd : C * (18 * r ^ 2 * K ^ 2) / (θ / 3) ≤ G.R)
    (hRe : 2 * (cR + lamE + 1) / δ ≤ G.R)
    (hlog1 : κ * Real.log G.R * B ≤ G.R) (hlog2 : κ * Real.log G.R * B ^ 2 / G.R ≤ θ / 3) :
    Real.exp (L * Real.log G.R - ∑ v, D (G.d v) + L / G.R * ∑ e, G.b e * Real.log (G.β e / G.b e) - δ * G.R) ≤
      L.factorial * ∑ H ∈ Finset.univ.filter (fun H : Finset E => G.IsMatching H ∧ H.card = L ∧
        ∀ j, L / G.R * ∑ e, G.b e * ψ j e - e₂ * G.R ≤ ∑ e ∈ H, ψ j e), ∏ e ∈ H, G.β e := by
  have hK0 : 0 < K := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hD₀0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  have hlamE0 : 0 < lamE := by rw [hlamE]; positivity
  have hcR0 : 0 ≤ cR := by rw [hcR]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hR := hG.R_pos
  have hLR := hG.L_le hT hL
  have hLlt : (L : ℝ) < G.R := by
    by_contra h
    push Not at h
    nlinarith
  have hlogR : 0 ≤ Real.log G.R := Real.log_nonneg hRb
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = κ * Real.log G.R := ⟨_, rfl⟩
  rw [← hμ] at hlog1 hlog2
  have hμ0 : 0 ≤ μ := hμ ▸ mul_nonneg hκ0.le hlogR
  -- the hypotheses of the recursion
  have h1 : μ * (10 * C * r * (2 * C * T ^ r)) ≤ G.R := by
    rw [← hK, ← hB]
    exact hlog1
  have h2 : C * (2 * (2 * C * T ^ r) ^ 5 * √ε₁ + 18 * r ^ 2 * (2 * C * T ^ r) ^ 2 / G.R) +
      μ * (10 * C * r * (2 * C * T ^ r)) ^ 2 / G.R ≤ θ := by
    have h3 : √ε₁ ≤ θ / (6 * C * K ^ 5) := by
      rw [← Real.sqrt_sq (show 0 ≤ θ / (6 * C * K ^ 5) by positivity)]
      exact Real.sqrt_le_sqrt hε₁b
    have h4 : C * (2 * K ^ 5 * √ε₁) ≤ θ / 3 := by
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C * (2 * K ^ 5))
      have h6 : C * (2 * K ^ 5) * (θ / (6 * C * K ^ 5)) = θ / 3 := by field_simp; ring
      linarith
    have h7 : C * (18 * r ^ 2 * K ^ 2 / G.R) ≤ θ / 3 := by
      rw [← mul_div_assoc, div_le_iff₀ hR]
      rw [div_le_iff₀ (by positivity)] at hRd
      linarith
    have h8 : μ * B ^ 2 / G.R ≤ θ / 3 := hlog2
    rw [← hK, ← hB, mul_add]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : J → ℝ, c = fun j => G.track L (ψ j) ∅ - e₂ / 4 * G.R := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log G.R - c₁ - cR / G.R := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = G.pot C T r L ψ c μ θ := ⟨_, rfl⟩
  have hrec := hG.exp_le_ways hT hL hψ hμ0 c (l := l) (lam := lam) (c₁ := c₁) (ε₁ := ε₁) hlam0.le
    (by rw [hc₁]; positivity) hε₁0.le (by rw [← hK]; exact hRc) (by rw [← hK]; exact hε₁K) h1 h2
    (by rw [← hK]; exact hlam1) (by rw [← hK, ← hD₀, ← hlamE, ← hcR]; exact hl.le) L ∅
    (by simp [IsMatching]) (by simp)
  rw [← hK, ← hD₀, ← hF] at hrec
  -- the potential of the empty state
  have hpot : F ∅ ≤ ε * G.R + 1 := by
    rw [hF, hc, hμ, hθ]
    exact pot_empty_le hG hRb he₂ hκ ψ hJ hY
  have hF0 : 0 ≤ F ∅ := by
    rw [hF]
    exact add_nonneg StepData.Valid.Y_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hgrow : (1 + (D₀ + 1) / G.R) ^ L ≤ Real.exp (D₀ + 1) := pow_le_exp hR (by linarith) hLR
  have hpot2 : lam * (1 + (D₀ + 1) / G.R) ^ L * F ∅ ≤ δ / 4 * G.R + lamE := by
    calc _ ≤ lamE * F ∅ := by
          rw [hlamE]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrow hlam0.le) hF0
      _ ≤ lamE * (ε * G.R + 1) := mul_le_mul_of_nonneg_left hpot hlamE0.le
      _ = _ := by rw [hε]; field_simp
  have hRe' : 2 * (cR + lamE + 1) ≤ G.R * δ := (div_le_iff₀ hδ).1 hRe
  obtain ⟨X, hX⟩ : ∃ X, X = (L : ℝ) * l + G.main L ∅ - lam * (1 + (D₀ + 1) / G.R) ^ L * F ∅ := ⟨_, rfl⟩
  rw [← hX] at hrec
  obtain ⟨hX1, hX2⟩ := greedy_arith (a := C * Real.exp C) (A := C * T ^ 2 + C * C) (K := C * K) hR
    (Nat.cast_nonneg L) hLR hX hl hc₁ hδ hcR0 hpot2 hRe' (main_empty_ge' hG hT hL) (by positivity) hlam2 hlamE0.le
  -- the contribution of the states with a large potential
  have hfail : (C * Real.exp C * G.R) ^ L * Real.exp ((C * K - lam * ε₁) * G.R) ≤ Real.exp (X - 1) := by
    have hCe : 0 < C * Real.exp C := by positivity
    have h3 : (C * Real.exp C * G.R) ^ L = Real.exp (L * (Real.log (C * Real.exp C) + Real.log G.R)) := by
      rw [← Real.log_mul hCe.ne' hR.ne', ← Real.log_pow, Real.exp_log (by positivity)]
    rw [h3, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    refine le_trans ?_ hX2
    have h5 := Real.log_le_sub_one_of_pos hCe
    have h6 : (L : ℝ) * (Real.log (C * Real.exp C) + Real.log G.R) ≤ L * (C * Real.exp C + Real.log G.R) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have hways : Real.exp (X - 1) ≤ G.ways F (ε₁ * G.R) L ∅ := by
    have h3 : 2 * Real.exp (X - 1) ≤ Real.exp X := by
      rw [show X = 1 + (X - 1) by ring, Real.exp_add, add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : Real.exp X ≤ G.ways F (ε₁ * G.R) L ∅ +
        (C * Real.exp C * G.R) ^ L * Real.exp ((C * K - lam * ε₁) * G.R) := hrec
    linarith
  refine le_trans ?_ (hways.trans ((hG.ways_le F (ε₁ * G.R) L ∅ (by simp [IsMatching])).trans ?_))
  · refine Real.exp_le_exp.2 ?_
    have h3 := main_empty_ge (T := T) hG hLlt
    simp only [ratio] at h3
    refine le_trans ?_ hX1
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [Finset.sdiff_empty]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun H hH => ?_) fun H _ _ =>
      Finset.prod_nonneg fun e _ => (hG.β_pos e).le
    obtain ⟨-, -, h4, h5, h6⟩ := Finset.mem_filter.1 hH
    rw [Finset.card_empty, zero_add] at h4
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h5, h4, fun j => ?_⟩
    refine test_of_pot_le hG hT hL hRb he₂ hκ ψ h4 StepData.Valid.Y_nonneg ?_ j
    rw [← hc, ← hθ, ← hμ, ← hF]
    exact h6.trans (eps_mul_le hK2 hε₁0.le hε₁K hR.le)

/-- **The random greedy theorem.** -/
theorem greedy_count (C T δ e₂ : ℝ) (r q : ℕ) (hC : 1 ≤ C) (hT : 1 ≤ T) (hδ : 0 < δ) (he₂ : 0 < e₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℝ, ∀ {V E J : Type} [Fintype V] [Fintype E] [Fintype J] (G : GreedyModel V E),
      G.Ok C r → R₀ ≤ G.R → ∀ L : ℕ, G.R ≤ T * (G.R - L) → ∀ ψ : J → E → ℝ, (∀ j e, |ψ j e| ≤ C) →
      (Fintype.card J : ℝ) ≤ G.R ^ q →
      ∑ v, (∑ e, (if v ∈ G.vs e then G.b e else 0) - G.d v) ^ 2 ≤ ε * G.R →
      Real.exp (L * Real.log G.R - ∑ v, D (G.d v) + L / G.R * ∑ e, G.b e * Real.log (G.β e / G.b e) - δ * G.R) ≤
        L.factorial * ∑ H ∈ Finset.univ.filter (fun H : Finset E => G.IsMatching H ∧ H.card = L ∧
          ∀ j, L / G.R * ∑ e, G.b e * ψ j e - e₂ * G.R ≤ ∑ e ∈ H, ψ j e), ∏ e ∈ H, G.β e := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C * T ^ r := ⟨_, rfl⟩
  have hTr : 1 ≤ T ^ r := one_le_pow₀ hT
  have hK2 : 2 ≤ K := by rw [hK]; nlinarith
  have hK0 : 0 < K := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = e₂ / 4 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = min (1 / (4 * K ^ 2)) ((θ / (6 * C * K ^ 5)) ^ 2) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁K : 4 * K ^ 2 * ε₁ ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_left (min_le_left (1 / (4 * K ^ 2)) ((θ / (6 * C * K ^ 5)) ^ 2))
      (by positivity : 0 ≤ 4 * K ^ 2)
    have h4 : 4 * K ^ 2 * (1 / (4 * K ^ 2)) = 1 := by field_simp
    rw [hε₁]
    linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = δ / 4 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = 10 * (r : ℝ) ^ 2 * K ^ 6 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = C * Real.exp C + C * K + (C * T ^ 2 + C * C) + 2 * δ + 1 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 4 * K ^ 12 / c₁ + P / ε₁ := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : 4 * K ^ 12 / c₁ ≤ lam := by
    have : 0 < P / ε₁ := by positivity
    rw [hlam]
    linarith
  have hlam2 : P ≤ lam * ε₁ := by
    have h : 0 ≤ 4 * K ^ 12 / c₁ * ε₁ := by positivity
    rw [hlam, add_mul, div_mul_cancel₀ _ hε₁0.ne']
    linarith
  obtain ⟨lamE, hlamE⟩ : ∃ lamE, lamE = lam * Real.exp (D₀ + 1) := ⟨_, rfl⟩
  have hlamE0 : 0 < lamE := by rw [hlamE]; positivity
  obtain ⟨cR, hcR⟩ : ∃ cR, cR = 18 * C * r ^ 2 * K ^ 2 + lamE * D₀ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 4 * ((q : ℝ) + 1) / e₂ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 10 * C * r * K := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ := exists_log_small κ B (θ / 3) (by rw [hκ]; positivity) (by rw [hB]; positivity) (by positivity)
  refine ⟨δ / (4 * lamE), by positivity, max R₁ (max 1 (max (4 * r * K) (max (C * (18 * r ^ 2 * K ^ 2) / (θ / 3))
    (2 * (cR + lamE + 1) / δ)))), ?_⟩
  intro V E J _ _ _ G hG hR₀ L hL ψ hψ hJ hY
  simp only [max_le_iff] at hR₀
  obtain ⟨hRa, hRb, hRc, hRd, hRe⟩ := hR₀
  obtain ⟨hlog1, hlog2⟩ := hR₁ G.R hRa hRb
  exact greedy_core hC hT hδ he₂ hK hK2 hθ hε₁0 hε₁K (hε₁ ▸ min_le_right _ _) hc₁ hD₀ hlam0 hlam1 (hP ▸ hlam2)
    hlamE hcR rfl hκ hB hG hL hψ hJ hY hRb hRc hRd hRe hlog1 hlog2

end AntimagicTrees
