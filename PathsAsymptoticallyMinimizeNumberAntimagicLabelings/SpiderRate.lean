/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SpiderCount
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Examples
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Part (C): the count for `B_{m,k}` and its consequence

For `m ≥ 100` and `1 ≤ k ≤ m / 10` the two counts of `SpiderCount` show that the logarithm of `A(B_{m,k}) / m!`
is `-k log 2` up to `40 k² / m` (`spider_count`).
With `k` a small multiple of `m` and `γ ≤ 1/2 < log 2` this rules out a lower bound that charges `γ` to every
vertex of degree two and `κ` to every branch vertex (`no_degree_bound`).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

theorem log_legChoices {m k : ℕ} (hm : 100 ≤ m) (hk : 10 * k ≤ m) : ∀ r ≤ k,
    0 < (legChoices m r).card ∧ 2 * r * Real.log m - r * Real.log 2 - (5 * r ^ 2 - 3 * r) / (0.14 * m) ≤
      Real.log (legChoices m r).card := by
  have hm0 : (100 : ℝ) ≤ m := by exact_mod_cast hm
  intro r
  induction r with
  | zero =>
    intro _
    have h1 : (legChoices m 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun p _ => Subsingleton.elim _ _⟩⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun i => i.elim0, fun i => i.elim0⟩
      rintro (i | i) <;> exact i.elim0
    rw [h1]
    simp
  | succ r ih =>
    intro hr
    obtain ⟨hpos, hlog⟩ := ih (by omega)
    have hrm : 10 * (r : ℝ) + 10 ≤ m := by exact_mod_cast (by omega : 10 * r + 10 ≤ m)
    have h4 : 4 * r < m := by omega
    set n := m - 4 * r with hn
    have hnr : (n : ℝ) = m - 4 * r := by rw [hn, Nat.cast_sub h4.le]; push_cast; ring
    have hle : 2 * (r + 1) * m ≤ n * n := by
      have h5 : (2 * (r + 1) * m : ℝ) ≤ n * n := by rw [hnr]; nlinarith
      exact_mod_cast h5
    have hstep := legChoices_step m r h4 ((n * n + 1 - 2 * (r + 1) * m) / 2) (by
      rw [← hn]
      generalize 2 * (r + 1) * m = X at hle ⊢
      generalize n * n = Y at hle ⊢
      omega)
    set c := (n * n + 1 - 2 * (r + 1) * m) / 2 with hc
    have hc1 : n * n ≤ 2 * c + 2 * (r + 1) * m := by
      rw [hc]
      generalize 2 * (r + 1) * m = X at hle ⊢
      generalize n * n = Y at hle ⊢
      omega
    have hc2 : ((m : ℝ) - 4 * r) ^ 2 - 2 * (r + 1) * m ≤ 2 * c := by
      have h5 : ((n * n : ℕ) : ℝ) ≤ ((2 * c + 2 * (r + 1) * m : ℕ) : ℝ) := by exact_mod_cast hc1
      push_cast at h5
      rw [hnr] at h5
      linarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hq1 : 0.14 * (m : ℝ) ^ 2 ≤ 2 * c := by nlinarith
    have hq2 : (m : ℝ) ^ 2 - (10 * r + 2) * m ≤ 2 * c := by nlinarith
    have hcpos : (0 : ℝ) < c := by nlinarith
    have hstep' : (c : ℝ) * (legChoices m r).card ≤ (legChoices m (r + 1)).card := by exact_mod_cast hstep
    have hpos' : (0 : ℝ) < (legChoices m r).card := by exact_mod_cast hpos
    refine ⟨by exact_mod_cast (mul_pos hcpos hpos').trans_le hstep', ?_⟩
    have h6 : Real.log c + Real.log (legChoices m r).card ≤ Real.log (legChoices m (r + 1)).card := by
      rw [← Real.log_mul hcpos.ne' hpos'.ne']
      exact Real.log_le_log (mul_pos hcpos hpos') hstep'
    have hm1 : (0 : ℝ) < m := by linarith
    have h7 : Real.log c = Real.log (2 * c / m ^ 2) + 2 * Real.log m - Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul two_ne_zero hcpos.ne', Real.log_pow]
      push_cast
      ring
    have hq : 0 < 2 * (c : ℝ) / m ^ 2 := by positivity
    have h8 := Real.one_sub_inv_le_log_of_pos hq
    have h9 : (2 * (c : ℝ) / m ^ 2)⁻¹ - 1 ≤ (10 * (r : ℝ) + 2) / (0.14 * (m : ℝ)) := by
      rw [inv_div, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : (m : ℝ) ^ 2 - 2 * c ≤ (10 * r + 2) * m := by linarith
      calc ((m : ℝ) ^ 2 - 2 * c) * (0.14 * m) ≤ ((10 * r + 2) * m) * (0.14 * m) :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
        _ = (10 * r + 2) * (0.14 * m ^ 2) := by ring
        _ ≤ (10 * r + 2) * (2 * c) := mul_le_mul_of_nonneg_left hq1 (by positivity)
    have h11 : (5 * ((r + 1 : ℕ) : ℝ) ^ 2 - 3 * ((r + 1 : ℕ) : ℝ)) / (0.14 * m) =
        (5 * (r : ℝ) ^ 2 - 3 * r) / (0.14 * m) + (10 * r + 2) / (0.14 * m) := by
      push_cast
      ring
    rw [h11]
    push_cast
    linarith

/-- **(C), the count for `B_{m,k}`**, with explicit constants: `|log (A(B_{m,k}) / m!) + k log 2| ≤ 40 k² / m`
for `m ≥ 100` and `1 ≤ k ≤ m / 10`. -/
theorem spider_count (m k : ℕ) (hm : 100 ≤ m) (hk : 1 ≤ k) (hkm : (k : ℝ) ≤ m / 10) :
    0 < antimagicCount (spider m k) ∧
      |Real.log (antimagicCount (spider m k) / m.factorial) + k * Real.log 2| ≤ 40 * k ^ 2 / m := by
  have hm0 : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : 10 * k ≤ m := by
    have : (10 * k : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h2k : 2 * k ≤ m := by omega
  have hm1 : (0 : ℝ) < m := by linarith
  obtain ⟨hN, hlogN⟩ := log_legChoices hm hkm' k le_rfl
  have hlow := spider_lower h2k hm hkm'
  have hup := spider_upper h2k
  have hfac := Nat.factorial_mul_descFactorial h2k
  have hN' : (0 : ℝ) < (legChoices m k).card := by exact_mod_cast hN
  have hf : (0 : ℝ) < ((m - 2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hd1 : ((m : ℝ) - 2 * k) ^ (2 * k) ≤ m.descFactorial (2 * k) := by
    have h1 := Nat.pow_sub_le_descFactorial m (2 * k)
    have h2 : ((m + 1 - 2 * k : ℕ) : ℝ) ^ (2 * k) ≤ m.descFactorial (2 * k) := by exact_mod_cast h1
    refine le_trans (pow_le_pow_left₀ (by linarith) ?_ _) h2
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hd2 : (m.descFactorial (2 * k) : ℝ) ≤ (m : ℝ) ^ (2 * k) := by
    exact_mod_cast Nat.descFactorial_le_pow m (2 * k)
  have hd0 : (0 : ℝ) < m.descFactorial (2 * k) := lt_of_lt_of_le (pow_pos (by linarith) _) hd1
  have hfac' : (m.factorial : ℝ) = (m - 2 * k).factorial * m.descFactorial (2 * k) := by
    exact_mod_cast hfac.symm
  have hA : 0 < antimagicCount (spider m k) := lt_of_lt_of_le (Nat.mul_pos hN (Nat.factorial_pos _)) hlow
  have hA' : (0 : ℝ) < antimagicCount (spider m k) := by exact_mod_cast hA
  have hm! : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨hA, abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 : ((legChoices m k).card : ℝ) / (m : ℝ) ^ (2 * k) ≤
        antimagicCount (spider m k) / m.factorial := by
      rw [div_le_div_iff₀ (by positivity) hm!, hfac']
      have h2 : ((legChoices m k).card : ℝ) * (m - 2 * k).factorial ≤ antimagicCount (spider m k) := by
        exact_mod_cast hlow
      calc ((legChoices m k).card : ℝ) * ((m - 2 * k).factorial * m.descFactorial (2 * k))
          = ((legChoices m k).card * (m - 2 * k).factorial) * m.descFactorial (2 * k) := by ring
        _ ≤ antimagicCount (spider m k) * m ^ (2 * k) := mul_le_mul h2 hd2 hd0.le hA'.le
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hN'.ne' (by positivity), Real.log_pow] at h3
    push_cast at h3
    have h4 : (5 * (k : ℝ) ^ 2 - 3 * k) / (0.14 * m) ≤ 40 * k ^ 2 / m := by
      rw [div_le_div_iff₀ (by positivity) hm1]
      nlinarith [mul_pos hm1 (by linarith : (0 : ℝ) < k), mul_nonneg hm1.le (sq_nonneg (k : ℝ))]
    have h5 : -(40 * (k : ℝ) ^ 2 / m) ≤ -((5 * (k : ℝ) ^ 2 - 3 * k) / (0.14 * m)) := neg_le_neg h4
    linarith
  · have hz : (0 : ℝ) < m - 2 * k := by linarith
    have h1 : (2 : ℝ) ^ k * (antimagicCount (spider m k) / m.factorial) ≤
        (m * (m + 1 + 2 * k) / (m - 2 * k) ^ 2) ^ k := by
      rw [div_pow, ← pow_mul, ← mul_div_assoc, div_le_div_iff₀ hm! (by positivity), hfac']
      have h2 : (2 : ℝ) ^ k * antimagicCount (spider m k) ≤
          (m * (m + 1 + 2 * k)) ^ k * (m - 2 * k).factorial := by exact_mod_cast hup
      calc (2 : ℝ) ^ k * antimagicCount (spider m k) * (m - 2 * k) ^ (2 * k)
          ≤ ((m * (m + 1 + 2 * k)) ^ k * (m - 2 * k).factorial) * m.descFactorial (2 * k) :=
            mul_le_mul h2 hd1 (by positivity) (by positivity)
        _ = _ := by ring
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
    have h4 : Real.log (m * (m + 1 + 2 * k) / (m - 2 * k) ^ 2) ≤ 40 * k / m := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hm1]
      have h5 : (0.8 * (m : ℝ)) ^ 2 ≤ (m - 2 * k) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h6 : (m : ℝ) * (m + 1 + 2 * k) - (m - 2 * k) ^ 2 ≤ 7 * k * m := by nlinarith
      calc ((m : ℝ) * (m + 1 + 2 * k) - (m - 2 * k) ^ 2) * m ≤ 7 * k * m * m :=
            mul_le_mul_of_nonneg_right h6 hm1.le
        _ ≤ 40 * k * (0.8 * (m : ℝ)) ^ 2 := by nlinarith [mul_pos (mul_pos hm1 hm1) (by linarith : (0 : ℝ) < k)]
        _ ≤ 40 * k * (m - 2 * k) ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : (k : ℝ) * Real.log (m * (m + 1 + 2 * k) / (m - 2 * k) ^ 2) ≤ k * (40 * k / m) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 : (k : ℝ) * (40 * k / m) = 40 * k ^ 2 / m := by ring
    linarith

theorem numDegree_spider_two {m k : ℕ} (h : 2 * k ≤ m) (h3 : 3 ≤ m - k) : numDegree (spider m k) 2 = k := by
  rw [numDegree]
  conv_rhs => rw [← Nat.sub_zero k, ← card_fin_Ioc (m := m) (a := 0) (b := k) (by omega)]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h1
    by_cases h0 : (v : ℕ) = 0
    · rw [show v = 0 from Fin.ext h0, spider_degree_hub h] at h1
      omega
    · refine ⟨by omega, ?_⟩
      by_contra h2
      rw [spider_degree_leaf h (by omega)] at h1
      omega
  · exact fun h1 => spider_degree_inner h h1.1 h1.2

theorem numBranch_spider {m k : ℕ} (h : 2 * k ≤ m) : numBranch (spider m k) ≤ 1 := by
  rw [numBranch, Finset.card_le_one]
  have h1 : ∀ v, 3 ≤ (spider m k).degree v → v = 0 := by
    intro v hv
    by_contra h0
    have h0' : (v : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
    by_cases h2 : (v : ℕ) ≤ k
    · rw [spider_degree_inner h (by omega) h2] at hv
      omega
    · rw [spider_degree_leaf h (by omega)] at hv
      omega
  intro a ha b hb
  rw [h1 a (Finset.mem_filter.1 ha).2, h1 b (Finset.mem_filter.1 hb).2]

/-- **(C), the consequence.** `γ ≤ 1/2 < log 2`, and the bound `log (A(T) / m!) ≥ -γ n_2 - κ b - o(m)` fails: there
is `δ > 0` such that for every large `m` some tree with `m` edges has antimagic labelings and
`log (A(T) / m!) < -γ n_2 - κ b - δ m`. -/
theorem no_degree_bound :
    gamma ≤ 1 / 2 ∧ 1 / 2 < Real.log 2 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ T : SimpleGraph (Fin (m + 1)), T.IsTree ∧
      0 < antimagicCount T ∧
      Real.log (antimagicCount T / m.factorial) <
        -gamma * numDegree T 2 - kappa * numBranch T - δ * m := by
  refine ⟨gamma_le_half, by linarith [Real.log_two_gt_d9], 1 / 20000, by norm_num, 10 ^ 6, fun m hm => ?_⟩
  -- `k` is about `m / 500`
  have h1 : 500 * (m / 500) ≤ m := Nat.mul_div_le m 500
  have h2 : m < 500 * (m / 500) + 500 := by omega
  set k := m / 500 with hk
  have hmk : 2 * k ≤ m := by omega
  have h1' : 500 * (k : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (m : ℝ) < 500 * k + 500 := by exact_mod_cast h2
  have hm' : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hm
  have hk1 : 1 ≤ k := by omega
  have hkm : (k : ℝ) ≤ m / 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨h3, h4⟩ := spider_count m k (by omega) hk1 hkm
  refine ⟨spider m k, (spiderRooting m k hmk).isTree, h3, ?_⟩
  rw [numDegree_spider_two hmk (by omega)]
  have h5 := (abs_le.1 h4).2
  have h6 : 40 * (k : ℝ) ^ 2 / m ≤ 0.08 * k := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h7 := Real.log_two_gt_d9
  have h8 := gamma_le_half
  have hb : (numBranch (spider m k) : ℝ) ≤ 1 := by exact_mod_cast numBranch_spider hmk
  have h9 : kappa * numBranch (spider m k) ≤ 3 := by
    calc kappa * numBranch (spider m k) ≤ kappa * 1 := mul_le_mul_of_nonneg_left hb kappa_pos.le
      _ ≤ 3 := by linarith [kappa_le_three]
  have h10 : gamma * k ≤ 1 / 2 * k := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg _)
  have h11 : 0.693 * (k : ℝ) ≤ k * Real.log 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

end AntimagicTrees
