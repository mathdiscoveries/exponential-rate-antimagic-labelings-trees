/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Main
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Examples

/-!
# Witnesses and tests

1. For each theorem of `Challenge.lean` that has arguments, a theorem that exhibits values of its arguments
and hypotheses together. `sparseData_example_all` gives, for every `m ≥ 2`, a tree with `m` edges, a nontrivial
list and a forbidden value that satisfy the conditions of part (A).
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

Most tests use the uniform density on the unit square and the path with two edges, `path2`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees.Sanity

open MeasureTheory Filter Topology

/-! ## 1. Witnesses for the compared theorems -/

/-- Witness for `uniform_lower_bound`: a symmetric minimizer exists. -/
theorem uniform_lower_bound_nonvacuous :
    ∃ (f : ℝ → ℝ → ℝ) (_ : IsSymmetricMinimizer f) (B : ℕ) (_ : 1 ≤ B) (C : ℝ) (_ : 1 < C) (ε : ℕ → ℝ)
      (_ : Tendsto ε atTop (𝓝 0)) (δ : ℝ) (_ : 0 < δ), True := by
  obtain ⟨f, hf, -⟩ := minimizer_exists_unique
  exact ⟨f, hf, 1, le_rfl, 2, one_lt_two, fun _ => 0, tendsto_const_nhds, 1, one_pos, trivial⟩

/-- Witness for `path_rate`. -/
theorem path_rate_nonvacuous : ∃ (δ : ℝ) (_ : 0 < δ), True := ⟨1, one_pos, trivial⟩

/-- Witness for `paths_minimize`. -/
theorem paths_minimize_nonvacuous : ∃ (δ : ℝ) (_ : 0 < δ), True := ⟨1, one_pos, trivial⟩

/-- Witness for `rate_iff_leaves`: the sequence of all paths, where the `i`-th path has `i` edges. -/
theorem rate_iff_leaves_nonvacuous :
    ∃ (μ : ℕ → ℕ) (T : ∀ i, SimpleGraph (Fin (μ i + 1))) (_ : ∀ i, (T i).IsTree), True :=
  ⟨fun i => i, fun i => SimpleGraph.pathGraph (i + 1), fun i => SimpleGraph.isTree_pathGraph_add_one i,
    trivial⟩

/-- Witness for `spider_count`. -/
theorem spider_count_nonvacuous :
    ∃ (m k : ℕ) (_ : 100 ≤ m) (_ : 1 ≤ k) (_ : (k : ℝ) ≤ m / 10), True :=
  ⟨100, 1, le_rfl, le_rfl, by norm_num, trivial⟩

/-- Witness for `sparsity_needed`. -/
theorem sparsity_needed_nonvacuous : ∃ _m : ℕ, True := ⟨2, trivial⟩

/-- Witness for `uniformSum_law`. -/
theorem uniformSum_law_nonvacuous : ∃ (d : ℕ) (_ : 1 ≤ d), True := ⟨3, by norm_num, trivial⟩

/-- Witness for `spider_spec`. -/
theorem spider_spec_nonvacuous : ∃ (m k : ℕ) (_ : 2 * k ≤ m), True := ⟨5, 2, by norm_num, trivial⟩

/-- The lists of `sparseData_example_all`: `{0, m + 1}` at one vertex and `{0}` at the others. -/
def oneList (m : ℕ) (v : Fin (m + 1)) : Finset ℕ := if v = 0 then {0, m + 1} else {0}

/-- The conditions inside part (A) hold together for every `m ≥ 2`, with a nontrivial list, a forbidden value
and a sequence `ε` that tends to zero. -/
theorem sparseData_example_all :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 2 ≤ m →
      ∃ T : SimpleGraph (Fin (m + 1)), T.IsTree ∧ IsSparseData 2 2 (ε m) (oneList m) {m + 2} := by
  refine ⟨fun m => 2 / (m : ℝ), tendsto_const_div_atTop_nhds_zero_nat 2, fun m hm =>
    ⟨SimpleGraph.pathGraph (m + 1), SimpleGraph.isTree_pathGraph_add_one m, ?_⟩⟩
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun v => ?_, fun v => ?_, fun v a ha h0 => ?_, fun z hz => ?_, ?_⟩
  · rw [oneList]
    split_ifs <;> simp
  · rw [oneList]
    split_ifs
    · exact Finset.card_le_two
    · simp
  · rw [oneList] at ha
    split_ifs at ha
    · rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact absurd rfl h0
      · exact ⟨le_rfl, by push_cast; linarith⟩
    · exact absurd (Finset.mem_singleton.1 ha) h0
  · rw [Finset.mem_singleton] at hz
    subst hz
    exact ⟨by omega, by push_cast; linarith⟩
  · have h1 : (Finset.univ.filter fun v : Fin (m + 1) => oneList m v ≠ {0}).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have h2 : ∀ c : Fin (m + 1), oneList m c ≠ {0} → c = 0 := fun c hc => by
        by_contra h
        exact hc (by rw [oneList, ite_eq_right h])
      rw [h2 a (Finset.mem_filter.1 ha).2, h2 b (Finset.mem_filter.1 hb).2]
    have h3 : ((Finset.univ.filter fun v : Fin (m + 1) => oneList m v ≠ {0}).card : ℝ) ≤ 1 := by
      exact_mod_cast h1
    have h4 : 2 / (m : ℝ) * m = 2 := div_mul_cancel₀ _ (by positivity)
    rw [h4, Finset.card_singleton]
    push_cast
    linarith

/-! ## 2. Tests of the definitions -/

/-- `D` holds: `D 0 = 0` and `D 1 = 1`. -/
theorem D_example : D 0 = 0 ∧ D 1 = 1 := ⟨D_zero, D_one⟩

/-- `D` fails: `D` is not the identity. -/
theorem D_example_ne : D (1 / 2) ≠ 1 / 2 := by
  rw [D, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
  have := Real.log_two_gt_d9
  intro h
  linarith

/-- `sumDensity` holds: the sum density of the uniform density has the value `1` at `1`. -/
theorem sumDensity_example : sumDensity uniformDensity 1 = 1 := by
  rw [sumDensity_uniform]
  norm_num

/-- `sumDensity` fails: it is not constant. -/
theorem sumDensity_example_ne : sumDensity uniformDensity (1 / 2) ≠ 1 := by
  rw [sumDensity_uniform]
  norm_num

/-- `entropy` holds: the constant `2` has the value `2 log 2`. -/
theorem entropy_example : entropy (fun _ _ => 2) = 2 * Real.log 2 := by
  rw [entropy, setIntegral_const, volume_real_square, one_smul]

/-- `entropy` fails: this value is not `0`, which is the value of the uniform density. -/
theorem entropy_example_ne : entropy (fun _ _ => 2) ≠ entropy uniformDensity := by
  rw [entropy_example, entropy_uniform]
  have := Real.log_two_gt_d9
  intro h
  linarith

/-- `Admissible` holds: the uniform density. -/
theorem admissible_example : Admissible uniformDensity := admissible_uniform

/-- `Admissible` fails: the zero function has no uniform marginal. -/
theorem admissible_example_not : ¬ Admissible fun _ _ => 0 := by
  intro h
  simpa using h.integral_eq_one

/-- `Phi` holds: the uniform density has the value `1/2`. -/
theorem Phi_example : Phi uniformDensity = 1 / 2 := Phi_uniform

/-- `Phi` fails: this value is not `0`. -/
theorem Phi_example_ne : Phi uniformDensity ≠ 0 := by
  rw [Phi_uniform]
  norm_num

/-- `gamma` holds: `0 ≤ γ ≤ 1/2`. -/
theorem gamma_example : 0 ≤ gamma ∧ gamma ≤ 1 / 2 := ⟨gamma_nonneg, gamma_le_half⟩

/-- `gamma` fails: `γ` is not `log 2`. -/
theorem gamma_example_ne : gamma ≠ Real.log 2 := by
  have := Real.log_two_gt_d9
  intro h
  linarith [gamma_le_half]

/-- `IsSymmetricMinimizer` holds for some density. -/
theorem isSymmetricMinimizer_example : ∃ f, IsSymmetricMinimizer f :=
  minimizer_exists_unique.imp fun _ h => h.1

/-- `IsSymmetricMinimizer` fails: the zero function is not admissible. -/
theorem isSymmetricMinimizer_example_not : ¬ IsSymmetricMinimizer fun _ _ => 0 := fun h =>
  admissible_example_not h.admissible

/-- `uniformSum` holds: `g_2(1) = 1` and `g_3(1) = 1/2`. -/
theorem uniformSum_example : uniformSum 2 1 = 1 ∧ uniformSum 3 1 = 1 / 2 := by
  refine ⟨?_, uniformSum_three_one⟩
  rw [uniformSum_two]
  norm_num

/-- `uniformSum` fails: `g_2` vanishes at `3`. -/
theorem uniformSum_example_ne : uniformSum 2 3 ≠ 1 := by
  rw [uniformSum_two]
  norm_num

/-- `kappa` holds: `0 < κ ≤ 3`. -/
theorem kappa_example : 0 < kappa ∧ kappa ≤ 3 := ⟨kappa_pos, kappa_le_three⟩

/-- `kappa` fails: `κ` is not `0`. -/
theorem kappa_example_ne : kappa ≠ 0 := kappa_pos.ne'

/-- `vertexSum` holds: in every labeling of `path2` the middle vertex has the sum `1 + 2`. -/
theorem vertexSum_example (σ : path2.edgeSet ≃ Fin 2) : vertexSum path2 σ 1 = 3 := (path2_sums σ).1

/-- `vertexSum` fails: an end vertex of `path2` never has the sum `3`. -/
theorem vertexSum_example_ne (σ : path2.edgeSet ≃ Fin 2) : vertexSum path2 σ 0 ≠ 3 := by
  have := (path2_sums σ).2
  omega

/-- `antimagicCount` holds: both labelings of `path2` are antimagic. -/
theorem antimagicCount_example : antimagicCount path2 = 2 := antimagicCount_path2

/-- `antimagicCount` fails: the only labeling of a single edge is not antimagic. -/
theorem antimagicCount_example_ne : antimagicCount path1 ≠ 1 := by
  rw [antimagicCount_path1]
  norm_num

/-- `IsGood` holds: every labeling of `path2` avoids the value `4`, with trivial lists. -/
theorem isGood_example (σ : path2.edgeSet ≃ Fin 2) : IsGood path2 (fun _ => {0}) {4} σ := by
  refine ⟨((isGood_trivial_iff path2 σ).2 (injective_path2 σ)).1, fun v a ha => ?_⟩
  obtain ⟨h1, h2⟩ := path2_sums σ
  rw [Finset.mem_singleton] at ha ⊢
  subst ha
  fin_cases v <;> simp <;> omega

/-- `IsGood` fails: no labeling of `path2` avoids the value `3`. -/
theorem isGood_example_not (σ : path2.edgeSet ≃ Fin 2) : ¬ IsGood path2 (fun _ => {0}) {3} σ := fun h =>
  h.2 1 0 (by simp) (by simp [(path2_sums σ).1])

/-- `goodCount` holds: with trivial lists and the forbidden value `4` both labelings of `path2` count. -/
theorem goodCount_example : goodCount path2 (fun _ => {0}) {4} = 2 := by
  rw [goodCount, Nat.card_congr (Equiv.subtypeUnivEquiv isGood_example), card_equiv path2_isTree]
  rfl

/-- `goodCount` fails: the forbidden value `3` excludes both labelings of `path2`. -/
theorem goodCount_example_ne : goodCount path2 (fun _ => {0}) {3} ≠ 2 := by
  have h : goodCount path2 (fun _ => {0}) {3} = 0 := by
    rw [goodCount, Nat.card_eq_zero]
    exact Or.inl ⟨fun σ => isGood_example_not σ.1 σ.2⟩
  rw [h]
  norm_num

/-- `IsSparseData` holds: one nontrivial list and one forbidden value, for `m = 2`. -/
theorem isSparseData_example : ∃ ε : ℝ, IsSparseData (m := 2) 2 2 ε (oneList 2) {4} := by
  obtain ⟨ε, -, h⟩ := sparseData_example_all
  obtain ⟨-, -, h1⟩ := h 2 le_rfl
  exact ⟨ε 2, h1⟩

/-- `IsSparseData` fails: the forbidden value `2` is not greater than `m = 2`. -/
theorem isSparseData_example_not : ¬ IsSparseData (m := 2) 1 2 1 (fun _ => {0}) {2} := fun h =>
  absurd (h.forbidden_range 2 (by simp)).1 (by norm_num)

/-- `numDegree` holds: `path2` has two leaves and one vertex of degree two. -/
theorem numDegree_example : numDegree path2 1 = 2 ∧ numDegree path2 2 = 1 :=
  ⟨numDegree_path2.1, numDegree_path2.2.1⟩

/-- `numDegree` fails: `path2` has not three leaves. -/
theorem numDegree_example_ne : numDegree path2 1 ≠ 3 := by
  rw [numDegree_path2.1]
  norm_num

/-- `numBranch` holds: the star with three edges has one vertex of degree at least three. -/
theorem numBranch_example : numBranch (spider 3 0) = 1 := numDegree_star3.2.2

/-- `numBranch` fails: `path2` has no such vertex. -/
theorem numBranch_example_ne : numBranch path2 ≠ 1 := by
  rw [numDegree_path2.2.2]
  norm_num

/-- `load` holds: for `path2` and the uniform density the value at `1` is `1/2`. -/
theorem load_example : load uniformDensity path2 1 = 1 / 2 := by
  rw [load_path2]
  norm_num

/-- `load` fails: this value is not the undivided sum density. -/
theorem load_example_ne : load uniformDensity path2 1 ≠ 1 := by
  rw [load_path2]
  norm_num

/-- `rate` holds: the value for `path2` and the uniform density. -/
theorem rate_example : rate uniformDensity path2 = Real.log 2 / 4 - 1 / 8 := rate_path2

/-- `rate` fails: this value is not `0`. -/
theorem rate_example_ne : rate uniformDensity path2 ≠ 0 := by
  rw [rate_path2]
  have := Real.log_two_gt_d9
  intro h
  linarith

/-- `linearBound` holds: the star with three edges has `m = 3`, `ℓ = 3` and `b = 1`. -/
theorem linearBound_example : linearBound (spider 3 0) = 3 / 20 - 2 * gamma - kappa := by
  rw [linearBound, numDegree_star3.1, numDegree_star3.2.2]
  push_cast
  ring

/-- `linearBound` fails: for `path2` the value is not `1`. -/
theorem linearBound_example_ne : linearBound path2 ≠ 1 := by
  rw [linearBound, numDegree_path2.1, numDegree_path2.2.2]
  push_cast
  intro h
  linarith [gamma_nonneg]

/-- `spider` holds: in `B_{4,1}` the leg consists of the edges `01` and `14`. -/
theorem spider_example : (spider 4 1).Adj 0 1 ∧ (spider 4 1).Adj 1 4 :=
  ⟨(spider_adj 4 1 _ _).2 (by decide), (spider_adj 4 1 _ _).2 (by decide)⟩

/-- `spider` fails: two neighbours of the hub are not adjacent. -/
theorem spider_example_not : ¬ (spider 4 1).Adj 1 2 := fun h =>
  absurd ((spider_adj 4 1 _ _).1 h) (by decide)

end AntimagicTrees.Sanity
