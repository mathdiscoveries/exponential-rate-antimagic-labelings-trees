/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.ArrayBound

/-!
# The number of successor maps

The estimate for `n(rec)` in Section 11 of the written proof: (11.1), (11.2) and the two mean values `-2` and
`-1` give the bound for the number of successor maps with given rows `R` and columns, if there are any and `m` is
large, with the errors `2 (m - |R|) M` and `η m`. Here `M` bounds `|u|` and `|v|`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory
open scoped Classical

/-- The bound for `log n(rec)` in Section 11, before the binomial coefficients and factorials are combined. -/
theorem log_card_succMaps_le {u v : ℝ → ℝ} {M : ℝ} (hp : IsPotential u v M) {η : ℝ} (hη : 0 < η) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ R K : Finset (Fin m), R.card = K.card → (succMaps R K).Nonempty →
      Real.log (succMaps R K).card + Real.log (2 * m - R.card).factorial ≤
        R.card * (Real.log m - 2) + (2 * m - R.card) * (Real.log m - 1) - m * (gamma - 1) +
          2 * (m - R.card) * M + η * m := by
  set ε := η / 11 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Q, hQ, hmean⟩ := exists_mean_log hε0
  have hcu := hp.continuous_u
  have hcv := hp.continuous_v
  obtain ⟨m₁, hm₁, h1⟩ := riemann_one u hcu 1 hε0
  obtain ⟨m₂, hm₂, h2⟩ := riemann_one v hcv 2 hε0
  obtain ⟨m₃, hm₃, h3⟩ := riemann_uniform (fun x y => Real.exp (u x + u y + v (x + y)))
    (by fun_prop) 1 hε0
  obtain ⟨m₄, hm₄, h4⟩ := riemann_one (fun s => Real.exp (v s)) (by fun_prop) 2 hε0
  obtain ⟨m₅, hm₅⟩ := exists_nat_gt (Real.exp (3 * M) * Q ^ 2 / ε)
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅, by omega, fun m hm R K hRK hne => ?_⟩
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  specialize h1 m (by omega)
  specialize h2 m (by omega)
  specialize h3 m (by omega)
  specialize h4 m (by omega)
  have hbig : Real.exp (3 * M) * Q ^ 2 ≤ ε * m := by
    have h5 : (m₅ : ℝ) ≤ m := by exact_mod_cast (by omega : m₅ ≤ m)
    have h6 := (div_lt_iff₀ hε0).1 (hm₅.trans_le h5)
    linarith
  have hRm : R.card ≤ m := by simpa using Finset.card_le_univ R
  have hRm' : (R.card : ℝ) ≤ m := by exact_mod_cast hRm
  set n := 2 * m - R.card with hn
  have hn' : R.card + n = 2 * m := by omega
  have hnR : (n : ℝ) = 2 * m - R.card := by
    have : (R.card : ℝ) + n = 2 * m := by exact_mod_cast hn'
    linarith
  have hM := hp.M_nonneg
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3 h4
  -- the integrals
  have hrow : ∀ x, ∫ y in (0 : ℝ)..1, Real.exp (u x + u y + v (x + y)) = 1 := fun x => by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, hp.row x]
  have hhalf : ∫ s in (0 : ℝ)..2, Real.exp (v s) = 1 := by
    have h5 : ∀ s, Real.exp (v s) = 1 - sumDensity (prodDensity u v) s := fun s => by rw [hp.sumDensity_eq]; ring
    simp only [h5]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hp.continuous_sumDensity.intervalIntegrable _ _),
      intervalIntegral.integral_const, ← intervalIntegral.integral_add_adjacent_intervals
        (hp.continuous_sumDensity.intervalIntegrable 0 1) (hp.continuous_sumDensity.intervalIntegrable 1 2),
      hp.integral_sumDensity_half]
    have h6 : ∫ s in (1 : ℝ)..2, sumDensity (prodDensity u v) s = 1 / 2 := by
      have h7 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (fun s => sumDensity (prodDensity u v) s) 2
      simp only [hp.sumDensity_symm] at h7
      rw [hp.integral_sumDensity_half] at h7
      norm_num at h7
      linarith
    rw [h6]
    norm_num
  have hgam : gamma - 1 = 2 * (∫ x in (0 : ℝ)..1, u x) + ∫ s in (0 : ℝ)..2, v s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), hp.gamma_eq]
    ring
  rw [hhalf] at h4
  -- the entropy bound
  have hent := entropy_bound_unordered hQ (arrays R K n) (rowSym R K n) (rowConf R n) (rowWeight u v R n)
    (fun r s => by rcases r with i | a <;> exact Real.exp_pos _)
    (fun x hx r => mem_rowSym hx r) (fun x hx r r' h => not_rowConf hx r r' h) (rowMult R n)
    (fun x hx r s hs hsx => exists_conf hRK hx r s hs hsx)
  have hlow : ∀ x ∈ arrays R K n, m * (gamma - 1) - 3 * ε * m - 2 * (m - R.card) * M ≤
      ∑ r, Real.log (rowWeight u v R n r (x r)) := by
    intro x hx
    have h5 := sum_log_weight_ge (v := v) hp.abs_u_le hRK hx
    have h6 := (abs_le.1 h1).1
    have h7 := (abs_le.1 h2).1
    rw [hgam]
    linarith
  have hup : ∀ x ∈ arrays R K n, ∑ r, (∑ q : Fin Q,
        Real.log (rowWeight u v R n r (x r) + (((Q - q : ℕ) : ℝ) / Q) ^ rowMult R n r *
          ∑ s ∈ rowSym R K n r, rowWeight u v R n r s)) / Q ≤
      R.card * (Real.log m + 2 * ε + 2 * (-1 + ε)) + n * (Real.log m + 2 * ε + 1 * (-1 + ε)) := by
    intro x _
    rw [Fintype.sum_sum_type]
    have h5 : ∀ i : R, (∑ q : Fin Q,
        Real.log (rowWeight u v R n (Sum.inl i) (x (Sum.inl i)) +
          (((Q - q : ℕ) : ℝ) / Q) ^ rowMult R n (Sum.inl i) *
          ∑ s ∈ rowSym R K n (Sum.inl i), rowWeight u v R n (Sum.inl i) s)) / Q ≤
        Real.log m + 2 * ε + 2 * (-1 + ε) := by
      intro i
      have h6 := mean_log_le hQ hε0 hmean (k := rowMult R n (Sum.inl i)) le_rfl
        (a := rowWeight u v R n (Sum.inl i) (x (Sum.inl i))) (K := Real.exp (3 * M)) (m := m)
        (b := ∑ s ∈ rowSym R K n (Sum.inl i), rowWeight u v R n (Sum.inl i) s)
        (Real.exp_pos _) (Real.exp_le_exp.2 (by
          have a1 := (abs_le.1 (hp.abs_u_le ((((i : Fin m) : ℕ) + 1 : ℝ) / m))).2
          have a2 := (abs_le.1 (hp.abs_u_le ((((x (Sum.inl i) : ℕ) : ℝ) - ((i : Fin m) : ℕ)) / m))).2
          have a3 := (abs_le.1 (hp.abs_v_le ((((x (Sum.inl i) : ℕ) : ℝ) + 1) / m))).2
          linarith)) hmR (Finset.sum_nonneg fun s _ => (Real.exp_pos _).le) (by
          refine (sum_rowSym_le u v R K n i).trans ?_
          have h7 := h3 ((((i : Fin m) : ℕ) + 1 : ℝ) / m) ⟨by positivity, by
            rw [div_le_one hmR]
            exact_mod_cast (i : Fin m).isLt⟩
          rw [hrow] at h7
          linarith [(abs_le.1 h7).2]) hbig
      simpa [rowMult] using h6
    have h6 : ∀ a : Fin n, (∑ q : Fin Q,
        Real.log (rowWeight u v R n (Sum.inr a) (x (Sum.inr a)) +
          (((Q - q : ℕ) : ℝ) / Q) ^ rowMult R n (Sum.inr a) *
          ∑ s ∈ rowSym R K n (Sum.inr a), rowWeight u v R n (Sum.inr a) s)) / Q ≤
        Real.log m + 2 * ε + 1 * (-1 + ε) := by
      intro a
      have h6 := mean_log_le hQ hε0 hmean (k := rowMult R n (Sum.inr a)) (by simp [rowMult])
        (a := rowWeight u v R n (Sum.inr a) (x (Sum.inr a))) (K := Real.exp (3 * M)) (m := m)
        (b := ∑ s ∈ rowSym R K n (Sum.inr a), rowWeight u v R n (Sum.inr a) s)
        (Real.exp_pos _) (Real.exp_le_exp.2 (by
          have a3 := (abs_le.1 (hp.abs_v_le ((((x (Sum.inr a) : ℕ) : ℝ) + 1) / m))).2
          linarith)) hmR (Finset.sum_nonneg fun s _ => (Real.exp_pos _).le) (by
          have h7 : ∑ s ∈ rowSym R K n (Sum.inr a), rowWeight u v R n (Sum.inr a) s =
              ∑ s ∈ Finset.range (2 * m), Real.exp (v (((s : ℝ) + 1) / m)) :=
            Fin.sum_univ_eq_sum_range (fun s => Real.exp (v (((s : ℝ) + 1) / m))) (2 * m)
          rw [h7]
          linarith [(abs_le.1 h4).2]) hbig
      simpa [rowMult] using h6
    refine (add_le_add (Finset.sum_le_sum fun i _ => h5 i) (Finset.sum_le_sum fun a _ => h6 a)).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
  have hP : (0 : ℝ) < (succMaps R K).card := by exact_mod_cast hne.card_pos
  have hF : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hcard : ((arrays R K n).card : ℝ) = (succMaps R K).card * n.factorial := by
    exact_mod_cast card_arrays R K hn'
  have hN : (0 : ℝ) < (arrays R K n).card := by rw [hcard]; positivity
  have h5 := Finset.sum_le_sum hlow
  have h6 := Finset.sum_le_sum hup
  rw [Finset.sum_const, nsmul_eq_mul] at h5 h6
  have h7 : Real.log (arrays R K n).card + (m * (gamma - 1) - 3 * ε * m - 2 * (m - R.card) * M) ≤
      R.card * (Real.log m + 2 * ε + 2 * (-1 + ε)) + n * (Real.log m + 2 * ε + 1 * (-1 + ε)) := by
    refine le_of_mul_le_mul_left ?_ hN
    rw [mul_add]
    linarith
  rw [hcard, Real.log_mul hP.ne' hF.ne', hnR] at h7
  have h8 : ε * R.card ≤ ε * m := mul_le_mul_of_nonneg_left hRm' hε0.le
  have h9 : η = 11 * ε := by rw [hε]; ring
  rw [h9]
  nlinarith

end AntimagicTrees
