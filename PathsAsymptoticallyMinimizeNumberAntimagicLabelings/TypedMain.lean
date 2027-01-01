/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedFam
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.RiemannSums

/-!
# The number of initial labelings

The count (6.2) of the written proof for the typed model. Let `G.Ok N C θ r` with `θ ≤ 1`, let there be at most `m ^ n₀`
tests, and for every place `c` let the probability that an integer from `1` to `m` has a type accepted by the label at
`c` be the same for all these integers. For every `δ > 0` and every `m` that is large in terms of `C`, `r`, `n₀` and `δ`
there is a set `Qs` of rows that contains all but at most `δ m` places, such that at least
`m! exp (- costE - ent + logU - δ m)` bijections are valid in these rows for some types and pass every test with at
least `θ |Dn| - δ m` donors. For small `m` the bound can fail.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The quotient of two factorials when almost all factors are present. -/
theorem exists_log_factorial_sub (η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ M : ℕ, ∀ n i : ℕ, M ≤ n → i ≤ n → (i : ℝ) ≤ ρ * n →
      Real.log n.factorial - Real.log i.factorial ≤ (n - i : ℝ) * Real.log n - n + η * n := by
  obtain ⟨R₁, hR₁⟩ := exists_log_small (6 / η) 1 1 (by positivity) zero_le_one one_pos
  obtain ⟨M, hM⟩ := exists_nat_ge (max R₁ (max 1 (12 / η)))
  refine ⟨min (η / 6) ((η / 12) ^ 2), by positivity, M, fun n i hn hi hρ => ?_⟩
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast hn
  simp only [max_le_iff] at hM
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := (hR₁ n (by linarith) hn1).1
  have h2 : Real.log n ≤ η * n / 6 := by
    rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ hη] at h1
    linarith
  have h3 : 2 ≤ η * n / 6 := by
    have h4 : 12 / η ≤ n := by linarith
    rw [div_le_iff₀ hη] at h4
    linarith
  have h5 := log_factorial_le n
  have h6 := log_factorial_ge i
  have h7 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have h8 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at h8
    have h9 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have h8 : ((n : ℝ) + 1) * Real.log (n + 1) ≤ (n + 1) * (Real.log n + 1 / n) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : ((n : ℝ) + 1) * (Real.log n + 1 / n) ≤ n * Real.log n + Real.log n + 2 := by
    have h10 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn0).2 hn1
    have h11 : (n : ℝ) * (1 / n) = 1 := by field_simp
    nlinarith
  have hi1 : (i : ℝ) ≤ η * n / 6 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (η / 6) ((η / 12) ^ 2)) hn0.le
    linarith
  have h10 : (i : ℝ) * (Real.log n - Real.log i) ≤ η * n / 6 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Nat.cast_zero, zero_mul]; positivity
    · have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
      have hsq : (i : ℝ) ≤ (η / 12) ^ 2 * n := hρ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le)
      set x := √((n : ℝ) / i) with hx
      have hx0 : 0 < x := Real.sqrt_pos.2 (by positivity)
      have hx2 : x ^ 2 = n / i := Real.sq_sqrt (by positivity)
      have h11 : Real.log n - Real.log i = 2 * Real.log x := by
        rw [← Real.log_div hn0.ne' hi0'.ne', ← hx2, Real.log_pow]
        push_cast
        ring
      have h12 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      have h13 : (i : ℝ) * x ^ 2 = n := by rw [hx2]; field_simp
      have h14 : (i : ℝ) * x ≤ η / 12 * n := by
        refine le_of_sq_le_sq ?_ (by positivity)
        calc ((i : ℝ) * x) ^ 2 = (i : ℝ) * ((i : ℝ) * x ^ 2) := by ring
          _ = (i : ℝ) * n := by rw [h13]
          _ ≤ (η / 12) ^ 2 * n * n := mul_le_mul_of_nonneg_right hsq hn0.le
          _ = (η / 12 * n) ^ 2 := by ring
      rw [h11]
      have h15 := mul_le_mul_of_nonneg_left h12 hi0'.le
      linarith
  have h11 : (i : ℝ) * (Real.log n - Real.log i) = i * Real.log n - i * Real.log i := by ring
  have h12 : ((n : ℝ) - i) * Real.log n = n * Real.log n - i * Real.log n := by ring
  linarith

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] [Fintype J] {m N : ℕ} {G : TModel I Q Dn J m}

omit [Fintype I] [Fintype Q] [Fintype J] in
theorem Init.mono [Fintype I] {ω : Fin N → Ty} {Qs : Finset Q} {a a' : ℝ} (h : a' ≤ a) {x : I → Fin m}
    (hx : G.Init ω Qs a x) : G.Init ω Qs a' x := ⟨hx.vld, hx.sep, fun j => h.trans (hx.many j)⟩

namespace Ok

variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

omit [Fintype J] in
/-- The exponent of the greedy theorem in terms of the entropy and the types. -/
theorem sum_g0_eq {pc : I → ℝ} (hpc : ∀ c, ∀ k, 1 ≤ k → k ≤ m → G.pi N ({c}, 0) k = pc c) :
    ∑ q, uE (fun X => G.Φ q X * G.g0 N q X) = -G.ent + ∑ c, Real.log (pc c) + G.logU N := by
  have h1 : ∀ q, uE (fun X => G.Φ q X * G.g0 N q X) = -uE (fun X => G.Φ q X * Real.log (G.Φ q X)) +
      (∑ c ∈ Finset.univ.filter (fun c => G.row c = q), Real.log (pc c) +
        ∑ p ∈ (G.forms q).filter (fun p => G.lab p = false),
          uE fun X => G.Φ q X * Real.log (G.pi N p (pv p X))) := by
    intro q
    have h2 : ∀ X, G.Φ q X * G.g0 N q X = (-1) * (G.Φ q X * Real.log (G.Φ q X)) +
        ∑ p ∈ G.forms q, G.Φ q X * Real.log (G.pi N p (pv p X)) := by
      intro X
      have h3 : ∀ p ∈ G.forms q, (G.pi N p (pv p X))⁻¹ ≠ 0 := fun p hp => (hG.pi_inv_mem hp X).1.ne'
      rw [g0, wv, Real.log_mul (hG.Φ_pos q X).ne' (Finset.prod_ne_zero_iff.2 h3), Real.log_prod h3]
      simp only [Real.log_inv, Finset.sum_neg_distrib]
      rw [← Finset.mul_sum]
      ring
    simp only [h2]
    rw [uE_add, uE_mul_left, neg_one_mul, uE_sum, ← Finset.sum_filter_add_sum_filter_not (G.forms q)
      (fun p => G.lab p = true)]
    congr 2
    · have h4 : (G.forms q).filter (fun p => G.lab p = true) =
          (Finset.univ.filter fun c => G.row c = q).image fun c => ({c}, 0) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp, hl⟩
          obtain ⟨c, rfl⟩ := (hG.lab_iff q p hp).1 hl
          exact ⟨c, hG.forms_sub q _ hp c (Finset.mem_singleton_self c), rfl⟩
        · rintro ⟨c, rfl, rfl⟩
          exact ⟨hG.lab_mem c, (hG.lab_iff _ _ (hG.lab_mem c)).2 ⟨c, rfl⟩⟩
      rw [h4, Finset.sum_image fun c _ c' _ h => Finset.singleton_injective (Prod.ext_iff.1 h).1]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h5 : (fun X : I → Fin m => G.Φ q X * Real.log (G.pi N ({c}, 0) (pv ({c}, 0) X))) =
          fun X => Real.log (pc c) * G.Φ q X := by
        funext X
        have h6 : pv (({c}, 0) : Finset I × ℕ) X = (X c : ℕ) + 1 := by simp [pv, val]
        rw [hpc c _ (by omega) (by rw [h6]; exact (X c).2), mul_comm]
      rw [h5, uE_mul_left, hG.Φ_one, mul_one]
  rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ent, logU]
  have h2 : ∑ q, ∑ c ∈ Finset.univ.filter (fun c => G.row c = q), Real.log (pc c) = ∑ c, Real.log (pc c) :=
    Finset.sum_fiberwise_of_maps_to (fun c _ => Finset.mem_univ _) _
  linarith

omit [Fintype J] in
/-- Few places are outside a large set of rows. -/
theorem places_compl_le (Qs : Finset Q) :
    (m : ℝ) - (G.places Qs).card ≤ r * (Fintype.card Q - Qs.card) := by
  have h1 : (Finset.univ.filter fun c => ¬ G.row c ∈ Qs).card ≤ ∑ q ∈ Qsᶜ, (G.forms q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := G.row) (t := Qsᶜ) fun c hc => by simpa using hc]
    refine Finset.sum_le_sum fun q _ => ?_
    refine Finset.card_le_card_of_injOn (fun c => ({c}, 0)) (fun c hc => ?_) fun c _ c' _ h =>
      Finset.singleton_injective (Prod.ext_iff.1 h).1
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    have h2 := hG.lab_mem c
    rw [hc.2] at h2
    exact h2
  have h2 : ∑ q ∈ Qsᶜ, (G.forms q).card ≤ Qsᶜ.card * r := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun q _ => hG.card_forms q
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I)) (fun c => G.row c ∈ Qs)
  rw [Finset.card_univ, hG.card_I] at h3
  have h4 : (G.places Qs).card = (Finset.univ.filter fun c => G.row c ∈ Qs).card := rfl
  have h5 : (m : ℝ) - (G.places Qs).card = (Finset.univ.filter fun c => ¬ G.row c ∈ Qs).card := by
    have h7 : (((Finset.univ.filter fun c => G.row c ∈ Qs).card : ℕ) : ℝ) +
        ((Finset.univ.filter fun c => ¬ G.row c ∈ Qs).card : ℕ) = m := by exact_mod_cast h3
    rw [h4]
    linarith
  have h6 : (Qsᶜ.card : ℝ) = Fintype.card Q - Qs.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
  rw [h5, ← h6, mul_comm]
  exact_mod_cast h1.trans h2

omit [Fintype J] in
/-- The mean number of families, one set of rows after the other. -/
theorem pE_fam_le {pc : I → ℝ} (hpc : ∀ c, ∀ k, 1 ≤ k → k ≤ m → G.pi N ({c}, 0) k = pc c) (L : ℕ) (a : ℝ) :
    ((m : ℝ)⁻¹ ^ m) ^ L * pE (fun i : Fin N => G.pr i) (fun ω => ((G.fam ω L a).card : ℝ)) ≤
      ∑ Qs ∈ Finset.univ.powersetCard L, (inits G N Qs a).card * (∏ c ∈ G.places Qs, pc c) *
        (((m - (G.places Qs).card).factorial : ℝ) * (m : ℝ) ^ (G.places Qs).card)⁻¹ := by
  have hm := hG.m_pos
  have h1 : ∀ ω : Fin N → Ty, ((G.fam ω L a).card : ℝ) =
      ∑ Qs ∈ Finset.univ.powersetCard L, (((G.fam ω L a).filter fun H => rowsOf H = Qs).card : ℝ) := by
    intro ω
    rw [← Nat.cast_sum]
    congr 1
    refine Finset.card_eq_sum_card_fiberwise fun H hH => ?_
    obtain ⟨hM, hL, -⟩ := mem_fam.1 (Finset.mem_coe.1 hH)
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [rowsOf, Finset.card_image_of_injOn fun e he e' he' h => eq_of_row hM he he' h, hL]
  simp only [h1]
  rw [pE_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun Qs hQs => ?_
  have hL := (Finset.mem_powersetCard.1 hQs).2
  set f : ℝ := ((m - (G.places Qs).card).factorial : ℝ) * (m : ℝ) ^ (G.places Qs).card with hf
  have hf0 : 0 < f := by
    have : (0 : ℝ) < (m - (G.places Qs).card).factorial := by exact_mod_cast Nat.factorial_pos _
    positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hf0]
  rw [mul_assoc, ← pE_mul_right, ← pE_mul_left]
  refine le_trans ?_ (hG.pE_card_init_le hpc Qs a)
  · refine pE_mono hG.isProb fun ω => ?_
    have h2 : (((G.fam ω L a).filter fun H => rowsOf H = Qs).card : ℝ) * f ≤ (m : ℝ) ^ (m * L) *
        (Finset.univ.filter fun σ : I ≃ Fin m => G.Init ω Qs a σ).card := by
      rw [hf]
      exact_mod_cast hG.card_fam_le ω hL
    have h3 : ((m : ℝ)⁻¹ ^ m) ^ L * (m : ℝ) ^ (m * L) = 1 := by
      rw [← pow_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
    calc _ ≤ ((m : ℝ)⁻¹ ^ m) ^ L * ((m : ℝ) ^ (m * L) *
          (Finset.univ.filter fun σ : I ≃ Fin m => G.Init ω Qs a σ).card) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [← mul_assoc, h3, one_mul]

end Ok

/-- The logarithms in the last step of the count. -/
theorem count_arith {lR R m cE en lU sp η η₁ δ c r C T : ℝ} (hRm : R ≤ m) (hη₁ : 0 ≤ η₁) (hηη₁ : η ≤ η₁)
    (hc : 0 ≤ c) (hδ : (c + 3 + 2 * r * C + 2 * r) * η₁ ≤ δ) (hr : 0 ≤ r) (hm : 0 ≤ m) (h1 : 1 ≤ η₁ * m) :
    (lR - R + η₁ * R) + ((T - cE - en + lU - δ * m) + (sp + C * (2 * r * η₁ * m)) - (T + m - η₁ * m)) ≤
      lR - R - m - cE + (-en + sp + lU) - c * η * m - 1 := by
  have h2 := mul_le_mul_of_nonneg_right hδ hm
  have h3 := mul_le_mul_of_nonneg_left hRm hη₁
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηη₁ hc) hm
  have h5 : 0 ≤ 2 * r * η₁ * m := by positivity
  linarith

omit [Fintype J] in
/-- The contribution of one set of rows. -/
theorem Ok.set_bound {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r) {pc : I → ℝ}
    (hpc0 : ∀ c, 0 < pc c ∧ -C ≤ Real.log (pc c)) {Qs : Finset Q} {a X Z t f : ℝ}
    (hpl : (m : ℝ) - (G.places Qs).card ≤ t) (hX : ((Ok.inits G N Qs a).card : ℝ) ≤ Real.exp X)
    (hf : f ≤ Real.log (m - (G.places Qs).card).factorial + (G.places Qs).card * Real.log m)
    (hZ : X + (∑ c, Real.log (pc c) + C * t) - f ≤ Z) :
    (Ok.inits G N Qs a).card * (∏ c ∈ G.places Qs, pc c) *
      (((m - (G.places Qs).card).factorial : ℝ) * (m : ℝ) ^ (G.places Qs).card)⁻¹ ≤ Real.exp Z := by
  have hm0 := hG.m_pos
  have h1 : ∏ c ∈ G.places Qs, pc c = Real.exp (∑ c ∈ G.places Qs, Real.log (pc c)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun c _ => (Real.exp_log (hpc0 c).1).symm
  have h5 : ∑ c ∈ G.places Qs, Real.log (pc c) ≤ ∑ c, Real.log (pc c) + C * t := by
    have h6 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (fun c => G.row c ∈ Qs)
      fun c => Real.log (pc c)
    have h7 : ∑ c ∈ Finset.univ.filter (fun c => ¬ G.row c ∈ Qs), -C ≤
        ∑ c ∈ Finset.univ.filter (fun c => ¬ G.row c ∈ Qs), Real.log (pc c) :=
      Finset.sum_le_sum fun c _ => (hpc0 c).2
    have h8 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I)) (fun c => G.row c ∈ Qs)
    rw [Finset.card_univ, hG.card_I] at h8
    have h9 : ((G.places Qs).card : ℝ) + (Finset.univ.filter fun c => ¬ G.row c ∈ Qs).card = m := by
      rw [places]
      exact_mod_cast h8
    rw [Finset.sum_const, nsmul_eq_mul] at h7
    have h10 : ((Finset.univ.filter fun c => ¬ G.row c ∈ Qs).card : ℝ) ≤ t := by linarith
    have h13 := mul_le_mul_of_nonneg_left h10 hG.C_pos.le
    rw [places]
    linarith
  generalize (G.places Qs).card = e at *
  have hfac : (0 : ℝ) < (m - e).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (((m - e).factorial : ℝ) * (m : ℝ) ^ e)⁻¹ =
      Real.exp (-(Real.log (m - e).factorial + e * Real.log m)) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hfac, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc _ ≤ Real.exp X * Real.exp (∑ c ∈ G.places Qs, Real.log (pc c)) *
        Real.exp (-(Real.log (m - e).factorial + e * Real.log m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp Z := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

omit [Fintype J] in
/-- The count is contradictory if every set of rows contributes little. -/
theorem Ok.count_false {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r) {pc : I → ℝ}
    (hpc : ∀ c, ∀ k, 1 ≤ k → k ≤ m → G.pi N ({c}, 0) k = pc c) {L : ℕ} {a Y Z : ℝ} (hLR : L ≤ Fintype.card Q)
    (k1 : Real.exp Y * (1 / 2) ≤ L.factorial * (((m : ℝ)⁻¹ ^ m) ^ L *
      pE (fun i : Fin N => G.pr i) fun ω => ((G.fam ω L a).card : ℝ)))
    (k3 : ∀ Qs ∈ (Finset.univ : Finset Q).powersetCard L, (Ok.inits G N Qs a).card *
      (∏ c ∈ G.places Qs, pc c) *
      (((m - (G.places Qs).card).factorial : ℝ) * (m : ℝ) ^ (G.places Qs).card)⁻¹ ≤ Real.exp Z)
    (k7 : Real.log (Fintype.card Q).factorial - Real.log (Fintype.card Q - L).factorial + Z ≤ Y - 1) :
    False := by
  have k4 := (hG.pE_fam_le hpc L a).trans (Finset.sum_le_card_nsmul _ _ _ k3)
  rw [Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul] at k4
  have k5 : (L.factorial : ℝ) * ((Fintype.card Q).choose L) = Real.exp (Real.log (Fintype.card Q).factorial -
      Real.log (Fintype.card Q - L).factorial) := by
    have f1 : (0 : ℝ) < (Fintype.card Q).factorial := by exact_mod_cast Nat.factorial_pos _
    have f2 : (0 : ℝ) < (Fintype.card Q - L).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [Real.exp_sub, Real.exp_log f1, Real.exp_log f2, eq_div_iff f2.ne']
    have h5 := Nat.choose_mul_factorial_mul_factorial hLR
    rw [mul_comm (L.factorial : ℝ)]
    exact_mod_cast h5
  have k6 := k1.trans (mul_le_mul_of_nonneg_left k4 (Nat.cast_nonneg _))
  rw [← mul_assoc, k5, ← Real.exp_add] at k6
  have k8 := k6.trans (Real.exp_le_exp.2 k7)
  have k9 : Real.exp Y = Real.exp 1 * Real.exp (Y - 1) := by rw [← Real.exp_add]; congr 1; ring
  rw [k9] at k8
  have k10 := Real.exp_pos (Y - 1)
  have k11 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

/-- **The number of initial labelings.** -/
theorem typed_main (C : ℝ) (r n₀ : ℕ) (δ : ℝ) (hC : 1 ≤ C) (hr : 1 ≤ r) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ {I Q Dn J : Type} [Fintype I] [Fintype Q] [Fintype Dn]
      [Fintype J] {N : ℕ} {G : TModel I Q Dn J m} {θ : ℝ}, G.Ok N C θ r → θ ≤ 1 →
      (Fintype.card J : ℝ) ≤ (m : ℝ) ^ n₀ → ∀ pc : I → ℝ,
      (∀ c, ∀ k, 1 ≤ k → k ≤ m → G.pi N ({c}, 0) k = pc c) →
      ∃ Qs : Finset Q, (m : ℝ) - (G.places Qs).card ≤ δ * m ∧
        Real.exp (Real.log m.factorial - G.costE N - G.ent + G.logU N - δ * m) ≤
          (Ok.inits G N Qs (θ * Fintype.card Dn - δ * m)).card := by
  have hC0 : 0 < C := by linarith
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hc : 0 < eC C r := by rw [eC]; positivity
  -- the small parameters
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = min 1 (δ / (eC C r + 3 + 2 * r * C + 2 * r)) := ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by rw [hη₁]; positivity
  have hη₁δ : (eC C r + 3 + 2 * r * C + 2 * r) * η₁ ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity), hη₁]
    exact min_le_right _ _
  obtain ⟨ρ, hρ, M₁, hM₁⟩ := exists_log_factorial_sub η₁ hη₁0
  obtain ⟨η, hη⟩ : ∃ η, η = min η₁ (min (ρ / (2 * r)) (1 / 2)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηη₁ : η ≤ η₁ := by rw [hη]; exact min_le_left _ _
  have hηρ : 2 * r * η ≤ ρ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity), hη]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ 1 / 2 := by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hs0, M₂, hM₂⟩ := exists_fam C r n₀ η hC hη0 hη2
  obtain ⟨M₃, hM₃⟩ := exists_good C r n₀ s hC hs0
  obtain ⟨M₄, hM₄⟩ := exists_mul_ge (C * (1 / η + M₁) + 1 / η₁) 1 one_pos
  refine ⟨M₁ + M₂ + M₃ + M₄, fun m hm {I Q Dn J} _ _ _ _ {N G θ} hG hθ hJ pc hpc => ?_⟩
  have hm0 := hG.m_pos
  have hR := hG.R_pos'
  have hRm := hG.card_Q
  have hmR := hG.card_row
  have k₄ := hM₄ m (by exact_mod_cast (show M₄ ≤ m by omega))
  rw [one_mul] at k₄
  set R : ℝ := ((Fintype.card Q : ℕ) : ℝ) with hRdef
  have hR1 : 1 / η + M₁ ≤ R := by
    have h1 : 0 < 1 / η₁ := by positivity
    exact le_of_mul_le_mul_left (by linarith) hC0
  have hRM₁ : M₁ ≤ Fintype.card Q := by
    have h1 : 0 < 1 / η := by positivity
    have h2 : (M₁ : ℝ) ≤ Fintype.card Q := by linarith
    exact_mod_cast h2
  have hηR : 1 ≤ η * R := by
    have h1 : 1 / η ≤ R := by have : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _; linarith
    rw [div_le_iff₀ hη0] at h1
    linarith
  have hη₁m : 1 ≤ η₁ * m := by
    have h1 : 0 ≤ C * (1 / η + M₁) := by positivity
    have h2 : 1 / η₁ ≤ m := by linarith
    rw [div_le_iff₀ hη₁0] at h2
    linarith
  -- the number of steps
  obtain ⟨L, hL⟩ : ∃ L, L = ⌊(1 - η) * R⌋₊ := ⟨_, rfl⟩
  have hLnn : 0 ≤ (1 - η) * R := mul_nonneg (by linarith) hR.le
  have hL1 : (L : ℝ) ≤ (1 - η) * R := by rw [hL]; exact Nat.floor_le hLnn
  have hL2 : (1 - η) * R - 1 ≤ L := by rw [hL]; linarith [Nat.lt_floor_add_one ((1 - η) * R)]
  have hLR : L ≤ Fintype.card Q := by
    have h1 : (L : ℝ) ≤ Fintype.card Q := hL1.trans (by rw [← hRdef]; nlinarith)
    exact_mod_cast h1
  have hRL : R - L ≤ 2 * η * R := by linarith
  set a := θ * Fintype.card Dn - eC C r * η * m with ha
  -- the exponent
  set Y := L * Real.log R - R - m - G.costE N + ∑ q, uE (fun X => G.Φ q X * G.g0 N q X) - eC C r * η * m with hY
  set P := fun i : Fin N => G.pr i with hP
  have hprob : IsProb P := hG.isProb
  set β := ((m : ℝ)⁻¹ ^ m) ^ L with hβ
  have hβ0 : 0 < β := by positivity
  have k1 : Real.exp Y * (1 / 2) ≤ L.factorial * (β * pE P fun ω => ((G.fam ω L a).card : ℝ)) := by
    have h1 := hM₃ m (by omega) hG hJ
    calc _ ≤ Real.exp Y * pE P (fun ω => if ∀ i, |G.stat N i ω - pE P (G.stat N i)| ≤ s then 1 else 0) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = pE P (fun ω => Real.exp Y * if ∀ i, |G.stat N i ω - pE P (G.stat N i)| ≤ s then 1 else 0) :=
          (pE_mul_left _ _).symm
      _ ≤ pE P (fun ω => (L.factorial * β) * (G.fam ω L a).card) := by
          refine pE_mono hprob fun ω => ?_
          split_ifs with h2
          · rw [mul_one, mul_assoc]
            exact hM₂ m (by omega) hG hθ hJ ω h2 L hL1 hL2
          · rw [mul_zero]
            positivity
      _ = _ := by rw [pE_mul_left, mul_assoc]
  -- all sets of rows are almost complete
  have hplaces : ∀ Qs : Finset Q, Qs.card = L → (m : ℝ) - (G.places Qs).card ≤ 2 * r * η * m := by
    intro Qs hQs
    refine (hG.places_compl_le Qs).trans ?_
    rw [hQs, ← hRdef]
    have h1 := mul_le_mul_of_nonneg_left hRL (show (0 : ℝ) ≤ r by positivity)
    have h2 := mul_le_mul_of_nonneg_left hRm (show 0 ≤ 2 * r * η by positivity)
    linarith
  have hpl : ∀ Qs : Finset Q, (G.places Qs).card ≤ m := fun Qs =>
    (Finset.card_le_univ _).trans hG.card_I.le
  -- suppose that all sets are small
  by_contra hcon
  push Not at hcon
  set X := Real.log m.factorial - G.costE N - G.ent + G.logU N - δ * m with hX
  have hsmall : ∀ Qs : Finset Q, Qs.card = L → ((Ok.inits G N Qs a).card : ℝ) ≤ Real.exp X := by
    intro Qs hQs
    have h1 := hplaces Qs hQs
    have h2 : 2 * r * η * m ≤ δ * m := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hη₁δ) hm0.le
      have h3 := mul_le_mul_of_nonneg_left hηη₁ (show (0 : ℝ) ≤ 2 * r by positivity)
      have h4 : 0 ≤ (eC C r + 3 + 2 * r * C) * η₁ := by positivity
      linarith
    refine le_trans ?_ (hcon Qs (h1.trans h2)).le
    refine Nat.cast_le.2 (Finset.card_le_card fun σ hσ => ?_)
    obtain ⟨-, ω, h3⟩ := Finset.mem_filter.1 hσ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, h3.mono ?_⟩
    have h4 : eC C r * η ≤ δ := by
      have h5 := mul_le_mul_of_nonneg_left hηη₁ hc.le
      have h6 : 0 ≤ (3 + 2 * r * C + 2 * r) * η₁ := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hm0.le
    linarith
  have hpc0 : ∀ c, 0 < pc c ∧ -C ≤ Real.log (pc c) := by
    intro c
    have h1 := hG.pi_inv_mem (hG.lab_mem c) fun _ => ⟨0, hG.one_le_m⟩
    have h2 : pv (({c}, 0) : Finset I × ℕ) (fun _ : I => (⟨0, hG.one_le_m⟩ : Fin m)) = 1 := by simp [pv, val]
    rw [h2, hpc c 1 le_rfl hG.one_le_m] at h1
    refine ⟨inv_pos.1 h1.1, ?_⟩
    have h3 := (Real.log_le_sub_one_of_pos h1.1).trans (by linarith [h1.2] : _ ≤ C)
    rw [Real.log_inv] at h3
    linarith
  have h3 := hM₁ (Fintype.card Q) (Fintype.card Q - L) hRM₁ (Nat.sub_le _ _) (by
    rw [Nat.cast_sub hLR, ← hRdef]
    refine hRL.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hηρ) hR.le)
    have := mul_le_mul_of_nonneg_right hr0 (show 0 ≤ 2 * η by positivity)
    linarith)
  rw [Nat.cast_sub hLR, ← hRdef, sub_sub_cancel] at h3
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X + (∑ c, Real.log (pc c) + C * (2 * r * η₁ * m)) -
    (Real.log m.factorial + m - η₁ * m) := ⟨_, rfl⟩
  have k3 : ∀ Qs ∈ (Finset.univ : Finset Q).powersetCard L, (Ok.inits G N Qs a).card *
      (∏ c ∈ G.places Qs, pc c) *
      (((m - (G.places Qs).card).factorial : ℝ) * (m : ℝ) ^ (G.places Qs).card)⁻¹ ≤ Real.exp Z := by
    intro Qs hQs
    have hQL := (Finset.mem_powersetCard.1 hQs).2
    have h4 := hM₁ m (m - (G.places Qs).card) (by omega) (Nat.sub_le _ _) (by
      rw [Nat.cast_sub (hpl Qs)]
      exact (hplaces Qs hQL).trans (mul_le_mul_of_nonneg_right hηρ hm0.le))
    rw [Nat.cast_sub (hpl Qs), sub_sub_cancel] at h4
    refine hG.set_bound hpc0 ((hplaces Qs hQL).trans ?_) (hsmall Qs hQL) (f := Real.log m.factorial + m - η₁ * m)
      (by linarith) hZ.ge
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηη₁ (by positivity)) hm0.le
  have k7 : Real.log (Fintype.card Q).factorial - Real.log (Fintype.card Q - L).factorial + Z ≤ Y - 1 := by
    have h5 := count_arith (lR := L * Real.log R) (cE := G.costE N) (en := G.ent) (lU := G.logU N)
      (sp := ∑ c, Real.log (pc c)) (T := Real.log m.factorial) (C := C) hRm hη₁0.le hηη₁ hc.le hη₁δ
      (Nat.cast_nonneg r) hm0.le hη₁m
    rw [hZ, hX, hY, hG.sum_g0_eq hpc]
    linarith
  exact hG.count_false hpc hLR k1 k3 k7

end TModel

end AntimagicTrees
