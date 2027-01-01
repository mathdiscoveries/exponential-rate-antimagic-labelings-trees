/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.DualFinal

/-!
# The minimizer in product form

The minimizer is `f(x, y) = e^(u(x) + u(y) + v(x + y))` on the unit square with continuous `u` and `v`, and
`1 - Tf = e^v`. So `f` lies between positive constants, `Tf` is continuous and at most a constant below `1`, and
`γ = 1 + 2 ∫₀¹ u + ∫₀² v`. These are formulas (2.1) and (2.2) of the written proof. Every symmetric minimizer
agrees with this one almost everywhere, so the rate `G(T)` may be computed with it (`rate_congr`).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-- The density `e^(u(x) + u(y) + v(x + y))` on the unit square, extended by zero. -/
def prodDensity (u v : ℝ → ℝ) (x y : ℝ) : ℝ :=
  square.indicator (fun q => Real.exp (u q.1 + u q.2 + v (q.1 + q.2))) (x, y)

theorem prodDensity_of_mem {u v : ℝ → ℝ} {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    prodDensity u v x y = Real.exp (u x + u y + v (x + y)) :=
  Set.indicator_of_mem (show (x, y) ∈ square from ⟨hx, hy⟩) _

theorem prodDensity_of_notMem {u v : ℝ → ℝ} {x y : ℝ}
    (h : ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1)) : prodDensity u v x y = 0 :=
  Set.indicator_of_notMem (fun h' : (x, y) ∈ square => h ⟨h'.1, h'.2⟩) _

/-- The facts about the minimizer in product form that the rest of the proof uses. -/
structure IsPotential (u v : ℝ → ℝ) (M : ℝ) : Prop where
  /-- `u` is continuous. -/
  continuous_u : Continuous u
  /-- `v` is continuous. -/
  continuous_v : Continuous v
  /-- `u` is bounded by `M`. -/
  abs_u_le : ∀ x, |u x| ≤ M
  /-- `v` is bounded by `M`. -/
  abs_v_le : ∀ x, |v x| ≤ M
  /-- `e^v ≤ 1`. -/
  v_nonpos : ∀ s, v s ≤ 0
  /-- The marginals are uniform. -/
  row : ∀ x, ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (u x + u y + v (x + y)) = 1
  /-- `1 - Tf = e^v`. -/
  sumDensity_eq : ∀ s, sumDensity (prodDensity u v) s = 1 - Real.exp (v s)
  /-- The density is a symmetric minimizer. -/
  minimizer : IsSymmetricMinimizer (prodDensity u v)
  /-- Its value is `γ`. -/
  Phi_eq : Phi (prodDensity u v) = gamma
  /-- Formula (2.2). -/
  gamma_eq : gamma = 1 + 2 * (∫ x in Set.Icc (0 : ℝ) 1, u x) + ∫ s in Set.Ioc (0 : ℝ) 2, v s

/-- **Lemma 2.2**: the infimum `γ` is attained by a density in product form. -/
theorem exists_isPotential : ∃ u v M, IsPotential u v M := by
  obtain ⟨u, hu, ⟨M, hM⟩, hrow⟩ := exists_potential
  have hv := continuous_optV hu.measurable hM
  have hvN := abs_optV_le hu.measurable hM
  set N := Real.exp M * Real.exp M with hN
  have hMN : M ≤ N := by
    have h1 := Real.add_one_le_exp M
    have h2 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    nlinarith
  set v := optV u with hvdef
  have hrow' : ∀ x, ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (u x + u y + v (x + y)) = 1 := by
    intro x
    refine Eq.trans ?_ (hrow x)
    rw [rowInt, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← Real.exp_add, add_assoc]
  have hsum : ∀ s, sumDensity (prodDensity u v) s = 1 - Real.exp (v s) := by
    intro s
    have h1 : ∀ x, prodDensity u v x (s - x) = expInd u x * expInd u (s - x) * Real.exp (v s) := by
      intro x
      by_cases h1 : x ∈ Set.Icc (0 : ℝ) 1
      · by_cases h2 : s - x ∈ Set.Icc (0 : ℝ) 1
        · rw [prodDensity_of_mem h1 h2, expInd_of_mem h1, expInd_of_mem h2, Real.exp_add, Real.exp_add,
            add_sub_cancel]
        · rw [prodDensity_of_notMem fun h => h2 h.2, expInd_of_notMem h2, mul_zero, zero_mul]
      · rw [prodDensity_of_notMem fun h => h1 h.1, expInd_of_notMem h1, zero_mul, zero_mul]
    rw [sumDensity]
    simp only [h1]
    rw [integral_mul_const]
    change selfConv u s * Real.exp (optV u s) = 1 - Real.exp (optV u s)
    rw [exp_optV]
    have h2 := (one_add_selfConv_pos u s).ne'
    field_simp
    ring
  have hrowf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y, prodDensity u v x y = 1 := by
    intro x hx
    refine Eq.trans ?_ (hrow' x)
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, prodDensity_of_mem hx hy]
    · rw [Set.indicator_of_notMem hy, prodDensity_of_notMem fun h => hy h.2]
  have hcomm : ∀ x y, prodDensity u v x y = prodDensity u v y x := by
    intro x y
    by_cases h : x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1
    · rw [prodDensity_of_mem h.1 h.2, prodDensity_of_mem h.2 h.1, add_comm (u x), add_comm x]
    · rw [prodDensity_of_notMem h, prodDensity_of_notMem fun h' => h ⟨h'.2, h'.1⟩]
  have mL := measurable_potential hu.measurable hv.measurable
  have hmeas : Measurable (Function.uncurry (prodDensity u v)) :=
    (Real.measurable_exp.comp mL).indicator measurableSet_square
  have hadm : Admissible (prodDensity u v) :=
    { measurable := hmeas
      nonneg := fun x y => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      eq_zero := fun x y h => prodDensity_of_notMem h
      fst_uniform := Eventually.of_forall hrowf
      snd_uniform := Eventually.of_forall fun y hy => by
        simp only [hcomm _ y]
        exact hrowf y hy
      entropy_integrable := by
        have h1 : IntegrableOn (fun q : ℝ × ℝ => Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) *
            (u q.1 + u q.2 + v (q.1 + q.2))) square :=
          (integrableOn_exp_potential hu.measurable hv.measurable (fun x => (hM x).trans hMN) hvN).mul_bdd
            (c := 3 * N) mL.aestronglyMeasurable
            (Eventually.of_forall fun q => abs_potential_le (fun x => (hM x).trans hMN) hvN q)
        refine h1.congr_fun (fun q hq => ?_) measurableSet_square
        simp only
        rw [prodDensity_of_mem hq.1 hq.2, Real.log_exp]
      sumDensity_le_one := Eventually.of_forall fun s => by
        rw [hsum]
        linarith [Real.exp_pos (v s)] }
  have hPhi : Phi (prodDensity u v) = 1 + 2 * (∫ x in Set.Icc (0 : ℝ) 1, u x) + ∫ s in Set.Ioc (0 : ℝ) 2, v s :=
    Phi_eq_of_potential hadm hu.measurable hv.measurable (fun x => (hM x).trans hMN) hvN
      (fun q hq => prodDensity_of_mem hq.1 hq.2) fun s _ => by rw [hsum]; ring
  have hgamma : Phi (prodDensity u v) = gamma := by
    refine le_antisymm ?_ (gamma_le hadm)
    obtain ⟨g, hg, hg'⟩ := exists_admissible_Phi_eq
    rw [← hg', hPhi, ← dualJ_optV hu.measurable hM]
    exact dualJ_le_Phi hg hu.measurable hv.measurable (fun x => (hM x).trans hMN) hvN
  exact ⟨u, v, N, hu, hv, fun x => (hM x).trans hMN, hvN, optV_nonpos u, hrow', hsum,
    isSymmetricMinimizer_of_eq hadm hgamma, hgamma, hgamma ▸ hPhi⟩

namespace IsPotential

variable {u v : ℝ → ℝ} {M : ℝ}

theorem M_nonneg (h : IsPotential u v M) : 0 ≤ M := (abs_nonneg _).trans (h.abs_u_le 0)

theorem sumDensity_nonneg (h : IsPotential u v M) (s : ℝ) : 0 ≤ sumDensity (prodDensity u v) s :=
  h.minimizer.admissible.sumDensity_nonneg s

/-- `Tf` is at most a constant below `1`. -/
theorem sumDensity_le (h : IsPotential u v M) (s : ℝ) :
    sumDensity (prodDensity u v) s ≤ 1 - Real.exp (-M) := by
  rw [h.sumDensity_eq]
  linarith [Real.exp_le_exp.2 (abs_le.1 (h.abs_v_le s)).1]

theorem continuous_sumDensity (h : IsPotential u v M) : Continuous (sumDensity (prodDensity u v)) := by
  have h1 : sumDensity (prodDensity u v) = fun s => 1 - Real.exp (v s) := funext h.sumDensity_eq
  rw [h1]
  exact continuous_const.sub (Real.continuous_exp.comp h.continuous_v)

theorem density_le (x y : ℝ) (h : IsPotential u v M) : prodDensity u v x y ≤ Real.exp (3 * M) :=
  (Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) _).trans
    (Real.exp_le_exp.2 ((le_abs_self _).trans (abs_potential_le h.abs_u_le h.abs_v_le (x, y))))

theorem le_density (h : IsPotential u v M) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-(3 * M)) ≤ prodDensity u v x y := by
  rw [prodDensity_of_mem hx hy]
  exact Real.exp_le_exp.2 (abs_le.1 (abs_potential_le h.abs_u_le h.abs_v_le (x, y))).1

/-- The sum density of the minimizer is symmetric about `1`. -/
theorem sumDensity_symm (h : IsPotential u v M) (s : ℝ) :
    sumDensity (prodDensity u v) (2 - s) = sumDensity (prodDensity u v) s := by
  have h1 : (fun s => sumDensity (prodDensity u v) (2 - s)) =ᵐ[volume] sumDensity (prodDensity u v) := by
    have h2 := h.minimizer.reflect
    rw [Measure.volume_eq_prod] at h2
    have h3 : ∀ᵐ p : ℝ × ℝ, prodDensity u v (1 - p.2) (1 - (p.1 - p.2)) = prodDensity u v p.2 (p.1 - p.2) := by
      have := measurePreserving_line.quasiMeasurePreserving.ae h.minimizer.reflect
      exact this
    rw [Measure.volume_eq_prod] at h3
    filter_upwards [Measure.ae_ae_of_ae_prod h3] with s hs
    rw [← sumDensity_reflect]
    exact integral_congr_ae hs
  exact congrFun (Continuous.ae_eq_iff_eq volume (h.continuous_sumDensity.comp (continuous_const.sub
    continuous_id)) h.continuous_sumDensity |>.1 h1) s

/-- `∫₀¹ Tf = 1/2`. -/
theorem integral_sumDensity_half (h : IsPotential u v M) :
    ∫ s in (0 : ℝ)..1, sumDensity (prodDensity u v) s = 1 / 2 := by
  have h1 := h.minimizer.admissible.integral_mul_sum (v := fun _ => 1) measurable_const (M := 1) fun _ => by simp
  simp only [mul_one] at h1
  rw [h.minimizer.admissible.integral_eq_one, ← intervalIntegral.integral_of_le (by norm_num)] at h1
  have hc := h.continuous_sumDensity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 2)] at h1
  have h2 : ∫ s in (1 : ℝ)..2, sumDensity (prodDensity u v) s =
      ∫ s in (0 : ℝ)..1, sumDensity (prodDensity u v) s := by
    have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun s => sumDensity (prodDensity u v) s) 2
    simp only [h.sumDensity_symm] at h3
    rw [h3]
    norm_num
  linarith

/-- Every symmetric minimizer agrees almost everywhere with the one in product form. -/
theorem ae_eq (h : IsPotential u v M) {f : ℝ → ℝ → ℝ} (hf : IsSymmetricMinimizer f) :
    ∀ᵐ q : ℝ × ℝ, f q.1 q.2 = prodDensity u v q.1 q.2 := by
  refine minimizer_unique h.minimizer.admissible hf.admissible h.Phi_eq ?_
  exact le_antisymm ((hf.minimal _ h.minimizer.admissible).trans h.Phi_eq.le) (gamma_le hf.admissible)

theorem entropy_congr (h : IsPotential u v M) {f : ℝ → ℝ → ℝ} (hf : IsSymmetricMinimizer f) :
    entropy f = entropy (prodDensity u v) := by
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.ae_eq hf] with q hq
  rw [hq]

theorem sumDensity_congr (h : IsPotential u v M) {f : ℝ → ℝ → ℝ} (hf : IsSymmetricMinimizer f) :
    ∀ᵐ s, sumDensity f s = sumDensity (prodDensity u v) s := by
  have h3 : ∀ᵐ p : ℝ × ℝ, f p.2 (p.1 - p.2) = prodDensity u v p.2 (p.1 - p.2) :=
    measurePreserving_line.quasiMeasurePreserving.ae (h.ae_eq hf)
  rw [Measure.volume_eq_prod] at h3
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with s hs
  exact integral_congr_ae hs

/-- The rate does not depend on the choice of the symmetric minimizer. -/
theorem rate_congr (h : IsPotential u v M) {f : ℝ → ℝ → ℝ} (hf : IsSymmetricMinimizer f) {m : ℕ}
    (T : SimpleGraph (Fin (m + 1))) : rate f T = rate (prodDensity u v) T := by
  have h1 : ∀ᵐ s, load f T s = load (prodDensity u v) T s := by
    filter_upwards [h.sumDensity_congr hf] with s hs
    rw [load, load, hs]
  rw [rate, rate, h.entropy_congr hf]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h1] with s hs _
    rw [hs]
  · refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h1] with s hs
    rw [hs]

end IsPotential

end AntimagicTrees
