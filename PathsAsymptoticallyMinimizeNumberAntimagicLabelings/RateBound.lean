/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeDegrees
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Constants
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.ProductForm

/-!
# The second inequality of (A)

This is Section 10 of the written proof: `G(T) ≤ γ - (γ - κ) b / m - ℓ / (20 m) + o(1)`, uniformly over all trees
with `m` edges. Here the load `w` is written as `S p` with `S = (n_2 + b) / m ≤ 1` and an average `p` of `Tf` and
of the `g_d`, and `λ` is compared with `1 - S = λ - 1 / m`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology
open scoped Classical

theorem D_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) : D x ≤ D y := by
  have h := young_exp (r := 1 - y) (by linarith) (Real.log (1 - x))
  rcases (hxy.trans h1).eq_or_lt with rfl | hx
  · rw [le_antisymm h1 hxy]
  · rw [Real.exp_log (sub_pos.2 hx)] at h
    have h2 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have h3 : (y - x) * Real.log (1 - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
    simp only [D]
    linarith

theorem D_le_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : D x ≤ x := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (Real.log_nonpos (sub_nonneg.2 h1) (by linarith))
  rw [D]
  linarith

/-- `D(u) ≥ u² / 2`. -/
theorem sq_le_D {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u ^ 2 / 2 ≤ D u := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [D_one]; norm_num
  · have hd : ∀ x, x < 1 → HasDerivAt (fun x : ℝ => D x - x ^ 2 / 2) (-Real.log (1 - x) - x) x := by
      intro x hx
      have h0 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
      have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      have h3 : HasDerivAt D (-Real.log (1 - x)) x := by
        refine ((hasDerivAt_id x).add (h2.mul (h2.log h0))).congr_deriv ?_
        field_simp
        ring
      have h4 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      exact h3.sub h4
    have hmono : MonotoneOn (fun x : ℝ => D x - x ^ 2 / 2) (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun x hx => (hd x hx.2).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx).2).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hd x (interior_subset hx).2).deriv]
      have := Real.log_le_sub_one_of_pos (sub_pos.2 (interior_subset hx).2)
      linarith
    have h := hmono ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
    simp only [D_zero] at h
    linarith

/-- `D(S p) ≤ S² D(p)` for `0 ≤ S ≤ 1` and `0 ≤ p < 1`. -/
theorem D_mul_le {S p : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    D (S * p) ≤ S ^ 2 * D p := by
  rcases hS0.eq_or_lt with rfl | hS
  · simp [D_zero]
  rcases hp0.eq_or_lt with rfl | hp
  · simp [D_zero]
  · have h := D_div_sq_mono (mul_pos hS hp) (mul_le_of_le_one_left hp0 hS1) hp1
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    have h2 : D (S * p) * p ^ 2 ≤ S ^ 2 * D p * p ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)

/-- The identity `D(1 - S + S p) - D(1 - S) = S D(p) - S p log S`. -/
theorem D_shift {S p : ℝ} (hS : 0 < S) (hp1 : p < 1) :
    D (1 - S + S * p) - D (1 - S) = S * D p - S * p * Real.log S := by
  have h1 : Real.log (S * (1 - p)) = Real.log S + Real.log (1 - p) := Real.log_mul hS.ne' (by linarith)
  simp only [D]
  rw [show 1 - (1 - S + S * p) = S * (1 - p) by ring, h1, sub_sub_cancel]
  ring

/-- The number `E(λ, q)` of Section 10 is at least `1/20`. -/
theorem section_ten_constant {l q : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hq1 : q ≤ 1) :
    1 / 20 ≤ gamma - (1 - l / 2) * (1 / 6 + q / 3) + (1 - l) * D (q / 2) := by
  have hγ := gamma_gt
  have h1 := young_exp (r := 1 - q / 2) (by linarith) (-(2 / 3))
  have h2 : Real.exp (-(2 / 3)) ≤ 0.518 := by
    have h3 := Real.sum_le_exp_of_nonneg (x := 2 / 3) (by norm_num) 4
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ h3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h3 : 1 / 6 + q / 3 - D (q / 2) ≤ 0.3515 := by
    simp only [D]
    linarith
  have e : gamma - (1 - l / 2) * (1 / 6 + q / 3) + (1 - l) * D (q / 2) =
      (1 - l) * (gamma - (1 / 6 + q / 3 - D (q / 2))) + l * (gamma - (1 / 6 + q / 3) / 2) := by ring
  rw [e]
  have h4 : 1 / 20 ≤ gamma - (1 / 6 + q / 3 - D (q / 2)) := by norm_num at hγ h3 ⊢; linarith
  have h5 : 1 / 20 ≤ gamma - (1 / 6 + q / 3) / 2 := by norm_num at hγ ⊢; linarith
  have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hl1)
  have h7 := mul_le_mul_of_nonneg_left h5 hl0
  linarith

namespace IsPotential

variable {u v : ℝ → ℝ} {M : ℝ}

/-- `∫₁² D(q t) ≥ D(q / 2)` for `t = Tf`, by Jensen's inequality. -/
theorem D_half_le (h : IsPotential u v M) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    D (q / 2) ≤ ∫ s in Set.Ioc (1 : ℝ) 2, D (q * sumDensity (prodDensity u v) s) := by
  have hc := h.continuous_sumDensity
  have h2 : ∫ s in Set.Ioc (1 : ℝ) 2, q * sumDensity (prodDensity u v) s = q / 2 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le one_le_two]
    have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun s => sumDensity (prodDensity u v) s) 2
    simp only [h.sumDensity_symm] at h3
    rw [h.integral_sumDensity_half] at h3
    norm_num at h3
    rw [← h3]
    ring
  rw [← h2]
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (1 : ℝ) 2)) := ⟨by simp; norm_num⟩
  refine convexOn_D.map_integral_le continuous_D.continuousOn isClosed_Iic
    (Eventually.of_forall fun s => ?_) ((continuous_const.mul hc).integrableOn_Ioc)
    ((continuous_D.comp (continuous_const.mul hc)).integrableOn_Ioc)
  have h3 := h.sumDensity_le s
  have h4 := h.sumDensity_nonneg s
  have h5 := Real.exp_pos (-M)
  exact Set.mem_Iic.2 (by nlinarith)

/-- The average `p = q Tf + ∑ ν_d g_d` of the sum densities, with `q + ∑ ν_d = 1`. -/
def mix (t : ℝ → ℝ) (q : ℝ) (ν : ℕ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  q * t s + ∑ d ∈ Finset.Icc 3 m, ν d * uniformSum d s

/-- What Section 10 uses about the average `p`: it is continuous with `0 ≤ p < 1`, `∫ D(p) ≤ q ∫ D(Tf) + (1 - q) κ` by
convexity, and `∫₀¹ p ≤ q / 2 + (1 - q) / 6`. -/
theorem mix_facts (h : IsPotential u v M) {q : ℝ} (hq0 : 0 ≤ q) {ν : ℕ → ℝ} (hν0 : ∀ d, 0 ≤ ν d) {m : ℕ}
    (hνsum : ∑ d ∈ Finset.Icc 3 m, ν d = 1 - q) :
    Continuous (mix (sumDensity (prodDensity u v)) q ν m) ∧
    Integrable (mix (sumDensity (prodDensity u v)) q ν m) ∧
    (∀ s, 0 ≤ mix (sumDensity (prodDensity u v)) q ν m s) ∧
    (∀ s, mix (sumDensity (prodDensity u v)) q ν m s < 1) ∧
    (∀ s, q * sumDensity (prodDensity u v) s ≤ mix (sumDensity (prodDensity u v)) q ν m s) ∧
    (∫ s, D (mix (sumDensity (prodDensity u v)) q ν m s)) ≤
      q * (gamma - entropy (prodDensity u v)) + (1 - q) * kappa ∧
    (∫ s in (0 : ℝ)..1, mix (sumDensity (prodDensity u v)) q ν m s) ≤ 1 / 6 + q / 3 := by
  set t := sumDensity (prodDensity u v) with ht
  have htc : Continuous t := h.continuous_sumDensity
  set p : ℝ → ℝ := mix t q ν m with hp'
  have hp : p = fun s => q * t s + ∑ d ∈ Finset.Icc 3 m, ν d * uniformSum d s := rfl
  -- bounds for `p`
  set ρ := max (1 - Real.exp (-M)) (3 / 4) with hρ
  have hρ1 : ρ < 1 := max_lt (by linarith [Real.exp_pos (-M)]) (by norm_num)
  have ht0 : ∀ s, 0 ≤ t s := h.sumDensity_nonneg
  have ht1 : ∀ s, t s ≤ ρ := fun s => (h.sumDensity_le s).trans (le_max_left _ _)
  have hg : ∀ d ∈ Finset.Icc 3 m, ∃ n, d = n + 3 := fun d hd =>
    ⟨d - 3, by have := (Finset.mem_Icc.1 hd).1; omega⟩
  have hg0 : ∀ d ∈ Finset.Icc 3 m, ∀ s, 0 ≤ uniformSum d s := fun d hd s => by
    obtain ⟨n, rfl⟩ := hg d hd
    exact (uniformSum_basic (n + 2)).2.1 s
  have hg1 : ∀ d ∈ Finset.Icc 3 m, ∀ s, uniformSum d s ≤ ρ := fun d hd s => by
    obtain ⟨n, rfl⟩ := hg d hd
    exact (uniformSum_le n s).trans (le_max_right _ _)
  have hp0 : ∀ s, 0 ≤ p s := fun s =>
    add_nonneg (mul_nonneg hq0 (ht0 s)) (Finset.sum_nonneg fun d hd => mul_nonneg (hν0 d) (hg0 d hd s))
  have hpρ : ∀ s, p s ≤ ρ := by
    intro s
    have h1 : ∑ d ∈ Finset.Icc 3 m, ν d * uniformSum d s ≤ ∑ d ∈ Finset.Icc 3 m, ν d * ρ :=
      Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hg1 d hd s) (hν0 d)
    rw [← Finset.sum_mul, hνsum] at h1
    have h2 := mul_le_mul_of_nonneg_left (ht1 s) hq0
    simp only [hp]
    linarith
  have hpqt : ∀ s, q * t s ≤ p s := fun s =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun d hd => mul_nonneg (hν0 d) (hg0 d hd s))
  -- continuity and integrability
  have hgc : ∀ d ∈ Finset.Icc 3 m, Continuous (uniformSum d) := fun d hd =>
    continuous_uniformSum' (by have := (Finset.mem_Icc.1 hd).1; omega)
  have hpc : Continuous p := by
    rw [hp]
    exact (continuous_const.mul htc).add (continuous_finsetSum _ fun d hd => continuous_const.mul (hgc d hd))
  have hti : Integrable t := h.minimizer.admissible.integrable_sumDensity
  have hgi : ∀ d ∈ Finset.Icc 3 m, Integrable (uniformSum d) := fun d hd =>
    (uniformSum_basic' (by have := (Finset.mem_Icc.1 hd).1; omega)).1
  have hDi : ∀ {φ : ℝ → ℝ}, Continuous φ → Integrable φ → (∀ s, 0 ≤ φ s) → (∀ s, φ s ≤ 1) →
      Integrable fun s => D (φ s) := fun {φ} hc hi h0 h1 =>
    hi.mono' (continuous_D.comp hc).aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (D_nonneg (h1 s))]
      exact D_le_self (h0 s) (h1 s))
  have hpi : Integrable p := by
    rw [hp]
    exact (hti.const_mul q).add (integrable_finsetSum _ fun d hd => (hgi d hd).const_mul (ν d))
  have hDp : Integrable fun s => D (p s) := hDi hpc hpi hp0 fun s => ((hpρ s).trans hρ1.le)
  have hDt : Integrable fun s => D (t s) := hDi htc hti ht0 fun s => (ht1 s).trans hρ1.le
  have hDg : ∀ d ∈ Finset.Icc 3 m, Integrable fun s => D (uniformSum d s) := fun d hd =>
    integrable_D_uniformSum (by have := (Finset.mem_Icc.1 hd).1; omega)
  -- the convexity bound for `∫ D(p)`
  set I := entropy (prodDensity u v) with hI
  have eDt : ∫ s, D (t s) = gamma - I := by
    have h1 := h.Phi_eq
    rw [Admissible.Phi_eq, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
        rw [h.minimizer.admissible.sumDensity_eq_zero hs, D_zero]] at h1
    linarith
  have hconv : ∫ s, D (p s) ≤ q * (gamma - I) + (1 - q) * kappa := by
    have h1 : ∀ s, D (p s) ≤ q * D (t s) + ∑ d ∈ Finset.Icc 3 m, ν d * D (uniformSum d s) := by
      intro s
      have h2 := convexOn_D.map_sum_le (t := insert 2 (Finset.Icc 3 m)) (w := fun d => if d = 2 then q else ν d)
        (p := fun d => if d = 2 then t s else uniformSum d s) (fun d _ => by split_ifs; exacts [hq0, hν0 d])
      have h3 : (2 : ℕ) ∉ Finset.Icc 3 m := by simp
      have h4 : ∀ φ ψ : ℕ → ℝ, ∑ d ∈ Finset.Icc 3 m, (if d = 2 then φ d else ψ d) = ∑ d ∈ Finset.Icc 3 m, ψ d :=
        fun φ ψ => Finset.sum_congr rfl fun d hd => ite_eq_right fun h5 => h3 (by rwa [h5] at hd)
      have h5 : ∀ d ∈ Finset.Icc 3 m, d ≠ 2 := fun d hd h5 => h3 (by rwa [h5] at hd)
      have h6 := h2 (by
          rw [Finset.sum_insert h3, h4 (fun _ => q) ν, hνsum, ite_eq_left rfl]
          ring) fun d hd => by
        rcases Finset.mem_insert.1 hd with rfl | hd
        · simpa using (ht1 s).trans hρ1.le
        · rw [ite_eq_right (h5 d hd)]
          exact (hg1 d hd s).trans hρ1.le
      rw [Finset.sum_insert h3, Finset.sum_insert h3] at h6
      simp only [ite_true, smul_eq_mul] at h6
      rw [Finset.sum_congr rfl fun d hd => by rw [ite_eq_right (h5 d hd), ite_eq_right (h5 d hd)]] at h6
      refine h6.trans (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun d hd => by rw [ite_eq_right (h5 d hd), ite_eq_right (h5 d hd)]
    have h2 : Integrable fun s => ∑ d ∈ Finset.Icc 3 m, ν d * D (uniformSum d s) :=
      integrable_finsetSum _ fun d hd => (hDg d hd).const_mul (ν d)
    refine (integral_mono hDp (iadd (hDt.const_mul q) h2) h1).trans ?_
    rw [integral_add (hDt.const_mul q) h2, integral_const_mul, eDt,
      integral_finsetSum _ fun d hd => (hDg d hd).const_mul (ν d)]
    refine (add_le_add_iff_left _).2 ?_
    rw [← hνsum, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hν0 d)
    obtain ⟨n, rfl⟩ := hg d hd
    exact integral_D_uniformSum_le n
  -- the integral of `p` over `[0, 1]`
  have hP1 : ∫ s in (0 : ℝ)..1, p s ≤ 1 / 6 + q / 3 := by
    have h1 : ∀ d ∈ Finset.Icc 3 m, IntervalIntegrable (fun s => ν d * uniformSum d s) volume 0 1 :=
      fun d hd => (continuous_const.mul (hgc d hd)).intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun s => q * t s) volume 0 1 :=
      (continuous_const.mul htc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => ∑ d ∈ Finset.Icc 3 m, ν d * uniformSum d s) volume 0 1 :=
      (continuous_finsetSum _ fun d hd => continuous_const.mul (hgc d hd)).intervalIntegrable _ _
    simp only [hp]
    rw [intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, h.integral_sumDensity_half, intervalIntegral.integral_finsetSum h1]
    have h2 : ∑ d ∈ Finset.Icc 3 m, ∫ s in (0 : ℝ)..1, ν d * uniformSum d s ≤
        ∑ d ∈ Finset.Icc 3 m, ν d * (1 / 6) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hν0 d)
      obtain ⟨n, rfl⟩ := hg d hd
      exact integral_uniformSum_unit_le n
    rw [← Finset.sum_mul, hνsum] at h2
    linarith
  exact ⟨hpc, hpi, hp0, fun s => (hpρ s).trans_lt hρ1, hpqt, hconv, hP1⟩

/-- **Section 10**: `m G(T) ≤ γ m - (γ - κ) b - ℓ / 20 + o(m)`, uniformly over all trees with `m` edges. -/
theorem linearBound_le (h : IsPotential u v M) {δ : ℝ} (hδ : 0 < δ) : ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
    ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      linearBound T - δ * m ≤ -(m * rate (prodDensity u v) T) := by
  -- uniform continuity of `D`
  obtain ⟨η, hη, hηD⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuous_D.continuousOn (s := Set.Icc 0 1))) (δ / 2)
    (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (1 / η) (1 / δ + 2))
  refine ⟨M₀, fun m hm T hT => ?_⟩
  have hm' : max (1 / η) (1 / δ + 2) < m := hM₀.trans_le (by exact_mod_cast hm)
  have hm2 : (2 : ℝ) < m := lt_of_le_of_lt (by have : 0 < 1 / δ := by positivity
                                               linarith) ((le_max_right _ _).trans_lt hm')
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  have hmη : 1 / (m : ℝ) < η := by
    rw [one_div_lt hm0 hη]
    exact (le_max_left _ _).trans_lt hm'
  have hmδ : 1 / (m : ℝ) < δ := by
    rw [one_div_lt hm0 hδ]
    have := (le_max_right (1 / η) (1 / δ + 2)).trans_lt hm'
    linarith
  -- the numbers of vertices
  have n1 : (numDegree T 1 : ℝ) + numDegree T 2 + numBranch T = m + 1 := by exact_mod_cast numDegree_add hT hm1
  have n2 : (numBranch T : ℝ) + 2 ≤ numDegree T 1 := by exact_mod_cast numBranch_add_two_le hT hm1
  have n3 : ∑ d ∈ Finset.Icc 3 m, (numDegree T d : ℝ) = numBranch T := by exact_mod_cast sum_numDegree_eq (T := T)
  set l : ℝ := ((numDegree T 1 : ℕ) : ℝ) with hl
  set a : ℝ := ((numDegree T 2 : ℕ) : ℝ) with ha
  set b : ℝ := ((numBranch T : ℕ) : ℝ) with hb
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  -- there is a vertex that is not a leaf
  have hab : 1 ≤ a + b := by
    have h1 : numDegree T 1 ≤ m := by
      by_contra hcon
      have h2 := numDegree_add hT hm1
      have h3 : ∀ v, T.degree v = 1 := by
        intro v
        by_contra hv
        have h4 : (Finset.univ.filter fun v => T.degree v = 1).card < (Finset.univ : Finset (Fin (m + 1))).card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, Finset.mem_univ _, hv⟩)
        rw [Finset.card_univ, Fintype.card_fin] at h4
        rw [numDegree] at hcon
        omega
      have h4 := sum_degree hT
      simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h4
      have : (m : ℝ) = 1 := by exact_mod_cast (by omega : m = 1)
      linarith
    have h2 : l ≤ m := by rw [hl]; exact_mod_cast h1
    linarith
  set S := (a + b) / m with hS
  have hS0 : 0 < S := by positivity
  have hS1 : S ≤ 1 := by rw [hS, div_le_one hm0]; linarith
  set I := entropy (prodDensity u v) with hI
  set q := a / (a + b) with hq
  have hab0 : 0 < a + b := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hab0]; linarith
  set t := sumDensity (prodDensity u v) with ht
  have htc : Continuous t := h.continuous_sumDensity
  set ν : ℕ → ℝ := fun d => numDegree T d / (a + b) with hν
  have hν0 : ∀ d, 0 ≤ ν d := fun d => by simp only [hν]; positivity
  have hνsum : ∑ d ∈ Finset.Icc 3 m, ν d = 1 - q := by
    simp only [hν]
    rw [← Finset.sum_div, n3, hq]
    field_simp
    ring
  have hload : ∀ s, load (prodDensity u v) T s =
      S * (q * t s + ∑ d ∈ Finset.Icc 3 m, ν d * uniformSum d s) := by
    intro s
    simp only [load, hν, hS, hq]
    rw [mul_add, Finset.mul_sum, add_div, Finset.sum_div]
    congr 1
    · field_simp
      rfl
    · refine Finset.sum_congr rfl fun d _ => ?_
      field_simp
  obtain ⟨hpc, hpi, hp0, hp1, hpqt, hconv, hP1⟩ := h.mix_facts hq0 hν0 hνsum
  change ∀ s, load (prodDensity u v) T s = S * mix t q ν m s at hload
  set p := mix t q ν m with hpdef
  have hP0 : 0 ≤ ∫ s in (0 : ℝ)..1, p s := intervalIntegral.integral_nonneg zero_le_one fun s _ => hp0 s
  have hDi : ∀ {φ : ℝ → ℝ}, Continuous φ → Integrable φ → (∀ s, 0 ≤ φ s) → (∀ s, φ s ≤ 1) →
      Integrable fun s => D (φ s) := fun {φ} hc hi h0 h1 =>
    hi.mono' (continuous_D.comp hc).aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (D_nonneg (h1 s))]
      exact D_le_self (h0 s) (h1 s))
  have hDp : Integrable fun s => D (p s) := hDi hpc hpi hp0 fun s => (hp1 s).le
  have ht0 : ∀ s, 0 ≤ t s := h.sumDensity_nonneg
  -- the two integrals in the rate
  set k := 1 - S with hk
  have hk0 : 0 ≤ k := by linarith
  have hk1 : k ≤ 1 := by linarith
  have hlk : l / m = k + 1 / m := by
    rw [hk, hS]
    field_simp
    linarith
  have hSp : ∀ s, 0 ≤ S * p s ∧ S * p s ≤ S := fun s =>
    ⟨mul_nonneg hS0.le (hp0 s), by nlinarith [hp1 s, hp0 s]⟩
  have hl1 : l / m ≤ 1 := by rw [div_le_one hm0]; linarith
  have r1 : ∫ s in (0 : ℝ)..1, (D (min 1 (l / m + load (prodDensity u v) T s)) - D (l / m)) ≤
      ∫ s in (0 : ℝ)..1, (S * D (p s) - S * Real.log S * p s + δ / 2) := by
    simp only [hload]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable ((continuous_D.comp (continuous_const.min (continuous_const.add
        (continuous_const.mul hpc)))).sub continuous_const) _ _)
      (Continuous.intervalIntegrable (((continuous_const.mul (continuous_D.comp hpc)).sub
        (continuous_const.mul hpc)).add continuous_const) _ _) fun s _ => ?_
    have h1 : D k ≤ D (l / m) := D_mono hk0 (by rw [hlk]; linarith [one_div_pos.2 hm0]) hl1
    have h2 := D_shift hS0 (hp1 s)
    have h3 : D (min 1 (l / m + S * p s)) ≤ D (1 - S + S * p s) + δ / 2 := by
      have h4 := hηD (min 1 (l / m + S * p s))
        ⟨le_min zero_le_one (add_nonneg (by positivity) (hSp s).1), min_le_left _ _⟩ (1 - S + S * p s)
        ⟨by linarith [(hSp s).1], by linarith [(hSp s).2]⟩ (by
          rw [Real.dist_eq, abs_lt]
          have h5 : l / m + S * p s = 1 - S + S * p s + 1 / m := by rw [hlk]; ring
          rw [h5]
          have h6 := one_div_pos.2 hm0
          constructor
          · have : 1 - S + S * p s ≤ min 1 (1 - S + S * p s + 1 / m) := le_min (by linarith [(hSp s).2]) (by linarith)
            linarith
          · have := min_le_right (1 : ℝ) (1 - S + S * p s + 1 / m)
            linarith)
      rw [Real.dist_eq] at h4
      linarith [(abs_lt.1 h4).2]
    have h7 : S * p s * Real.log S = S * Real.log S * p s := by ring
    rw [h7] at h2
    linarith
  have r2 : ∫ s in Set.Ioi (1 : ℝ), D (load (prodDensity u v) T s) ≤ ∫ s in Set.Ioi (1 : ℝ), S ^ 2 * D (p s) := by
    simp only [hload]
    refine integral_mono (hDi (continuous_const.mul hpc) (hpi.const_mul S) (fun s => (hSp s).1)
      fun s => (hSp s).2.trans hS1).integrableOn (hDp.const_mul _).integrableOn fun s =>
        D_mul_le hS0.le hS1 (hp0 s) (hp1 s)
  have r3 : ∫ s in (0 : ℝ)..1, (S * D (p s) - S * Real.log S * p s + δ / 2) =
      S * (∫ s in (0 : ℝ)..1, D (p s)) - S * Real.log S * (∫ s in (0 : ℝ)..1, p s) + δ / 2 := by
    have i1 : IntervalIntegrable (fun s => S * D (p s)) volume 0 1 :=
      (continuous_const.mul (continuous_D.comp hpc)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => S * Real.log S * p s) volume 0 1 :=
      (continuous_const.mul hpc).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp
  have r4 : (∫ s in (0 : ℝ)..1, D (p s)) + (∫ s in Set.Ioi (1 : ℝ), D (p s)) ≤ ∫ s, D (p s) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2)
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_union hdisj measurableSet_Ioi hDp.integrableOn hDp.integrableOn]
    exact setIntegral_le_integral hDp (Eventually.of_forall fun s => D_nonneg (hp1 s).le)
  have r5 : D (q / 2) ≤ ∫ s in Set.Ioi (1 : ℝ), D (p s) := by
    refine (h.D_half_le hq0 hq1).trans ?_
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun s =>
        D_nonneg ((hpqt s).trans (hp1 s).le)) hDp.integrableOn (Eventually.of_forall fun s =>
        D_mono (mul_nonneg hq0 (ht0 s)) (hpqt s) (hp1 s).le)) ?_
    exact setIntegral_mono_set hDp.integrableOn (Eventually.of_forall fun s => D_nonneg (hp1 s).le)
      (Eventually.of_forall fun s hs => hs.1)
  -- the logarithm of `S`
  have r6 : -(S * Real.log S) ≤ k * (1 - k / 2) := by
    have h1 := sq_le_D hk0 hk1
    simp only [D, hk, sub_sub_cancel] at h1 ⊢
    nlinarith
  have r7 : 0 ≤ -(S * Real.log S) :=
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hS0.le (Real.log_nonpos hS0.le hS1))
  have r8 : -(S * Real.log S) * (∫ s in (0 : ℝ)..1, p s) ≤ k * (1 - k / 2) * (1 / 6 + q / 3) :=
    mul_le_mul r6 hP1 hP0 (r7.trans r6)
  have r9 := section_ten_constant hk0 hk1 hq1
  -- put everything together
  have haS : a / m = S * q := by rw [hS, hq]; field_simp
  have hbS : b / m = S * (1 - q) := by rw [hS, hq]; field_simp; ring
  have key : rate (prodDensity u v) T ≤ gamma - (gamma - kappa) * (b / m) - k / 20 + δ / 2 := by
    rw [integral_const_mul] at r2
    rw [r3] at r1
    rw [rate]
    set A₁ := ∫ s in (0 : ℝ)..1, D (p s)
    set A₂ := ∫ s in Set.Ioi (1 : ℝ), D (p s)
    set P₁ := ∫ s in (0 : ℝ)..1, p s
    have h1 : S * (A₁ + A₂) ≤ S * (q * (gamma - I) + (1 - q) * kappa) :=
      mul_le_mul_of_nonneg_left (r4.trans hconv) hS0.le
    have h2 : S * k * D (q / 2) ≤ S * k * A₂ := mul_le_mul_of_nonneg_left r5 (mul_nonneg hS0.le hk0)
    have h3 := mul_le_mul_of_nonneg_left r9 hk0
    have h4 : S = 1 - k := by rw [hk]; ring
    have h5 : a / m * I = S * q * I := by rw [haS]
    have h6 : (gamma - kappa) * (b / m) = (gamma - kappa) * (S * (1 - q)) := by rw [hbS]
    have h7 : S ^ 2 * A₂ = S * A₂ - S * k * A₂ := by rw [hk]; ring
    have h8 : S * (q * (gamma - I) + (1 - q) * kappa) =
        gamma - k * gamma - (gamma - kappa) * (S * (1 - q)) - S * q * I := by rw [hk]; ring
    have h9 : k * (gamma - (1 - k / 2) * (1 / 6 + q / 3) + (1 - k) * D (q / 2)) =
        k * gamma - k * (1 - k / 2) * (1 / 6 + q / 3) + S * k * D (q / 2) := by rw [hk]; ring
    linarith
  have h1 := mul_le_mul_of_nonneg_left key hm0.le
  have h2 : (m : ℝ) * (gamma - (gamma - kappa) * (b / m) - k / 20 + δ / 2) =
      gamma * m - (gamma - kappa) * b - k * m / 20 + δ / 2 * m := by
    field_simp
  have h3 : l = k * m + 1 := by
    have h4 : l = l / m * m := by field_simp
    rw [h4, hlk, add_mul, one_div_mul_cancel hm0.ne']
  have h4 : 1 < δ * m := by rwa [div_lt_iff₀ hm0] at hmδ
  rw [linearBound]
  linarith

end IsPotential

end AntimagicTrees
