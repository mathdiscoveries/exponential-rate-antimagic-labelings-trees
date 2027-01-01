/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Uniform
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Attainment
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Constants
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SpiderRate

/-!
# The whole theorem

The main theorem collects the bounds for the constants, the existence of a symmetric minimizer, and the parts (A), (B)
and (C), which are proved one by one in the other files.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology
open scoped Classical

/-- **The whole theorem.** The bounds for the constants, the existence of a symmetric minimizer, and the parts
(A), (B) and (C). The other files prove the parts one by one. -/
theorem antimagic_tree_rate :
    -- the constants
    (0.4018 < gamma ∧ gamma ≤ 1 / 2 ∧ kappa < 0.395) ∧
    -- the infimum `γ` is attained by a symmetric minimizer
    (∃ f, IsSymmetricMinimizer f ∧ Phi f = gamma) ∧
    -- (A), both inequalities
    (∀ f, IsSymmetricMinimizer f → ∀ B : ℕ, 1 ≤ B → ∀ C : ℝ, 1 < C →
      ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∀ (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ), IsSparseData B C (ε m) F Z →
        0 < goodCount T F Z ∧
        -(m * rate f T) - δ * m ≤ Real.log (goodCount T F Z / m.factorial) ∧
        linearBound T - δ * m ≤ Real.log (goodCount T F Z / m.factorial)) ∧
    -- (B), the two-sided bound with an absolute constant
    (∃ C₀ : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        0 < antimagicCount T ∧
        linearBound T - δ * m ≤ Real.log (antimagicCount T / m.factorial) ∧
        Real.log (antimagicCount T / m.factorial) ≤
          -gamma * m + C₀ * (numDegree T 1 * Real.log (Real.exp 1 * m / numDegree T 1)) + δ * m) ∧
    -- (B), the rate of the path
    (∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      0 < antimagicCount (SimpleGraph.pathGraph (m + 1)) ∧
      |Real.log (antimagicCount (SimpleGraph.pathGraph (m + 1)) / m.factorial) + gamma * m| ≤ δ * m) ∧
    -- (B), the lower bound for every tree
    (∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        0 < antimagicCount T ∧
        -gamma * m - δ * m ≤ Real.log (antimagicCount T / m.factorial)) ∧
    -- (B), the equality case for every sequence of trees
    (∀ (μ : ℕ → ℕ) (T : ∀ i, SimpleGraph (Fin (μ i + 1))), (∀ i, (T i).IsTree) →
      ((∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ μ i → 0 < antimagicCount (T i) ∧
          |Real.log (antimagicCount (T i) / (μ i).factorial) + gamma * μ i| ≤ δ * μ i) ↔
        ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ μ i → (numDegree (T i) 1 : ℝ) ≤ δ * μ i)) ∧
    -- (C), the count for the trees `B_{m,k}`
    (∃ (m₀ : ℕ) (C₁ : ℝ), 0 < m₀ ∧ ∀ m k : ℕ, m₀ ≤ m → 1 ≤ k → (k : ℝ) ≤ m / 10 →
      0 < antimagicCount (spider m k) ∧
      |Real.log (antimagicCount (spider m k) / m.factorial) + k * Real.log 2| ≤ C₁ * k ^ 2 / m) ∧
    -- (C), `γ ≤ 1/2 < log 2`, and no lower bound with the costs `γ` and `κ` for the degrees
    (gamma ≤ 1 / 2 ∧ 1 / 2 < Real.log 2) ∧
    ¬ ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        0 < antimagicCount T ∧
        -gamma * numDegree T 2 - kappa * numBranch T - δ * m ≤
          Real.log (antimagicCount T / m.factorial) := by
  obtain ⟨f₀, hf₀, hγ, -⟩ := minimizer_exists_unique
  refine ⟨constants_bounds, ⟨f₀, hf₀, hγ⟩, uniform_lower_bound, tree_count_bounds, path_rate, fun δ hδ => ?_,
    rate_iff_leaves, ⟨100, 40, by norm_num, spider_count⟩, ?_, fun h => ?_⟩
  · obtain ⟨M, h⟩ := paths_minimize δ hδ
    exact ⟨M, fun m hm T hT => ⟨(h m hm T hT).1, (h m hm T hT).2.1⟩⟩
  · exact ⟨no_degree_bound.1, no_degree_bound.2.1⟩
  · obtain ⟨δ, hδ, M₁, h1⟩ := no_degree_bound.2.2
    obtain ⟨M₂, h2⟩ := h δ hδ
    obtain ⟨T, hT, -, h3⟩ := h1 (M₁ + M₂) (by omega)
    exact absurd (h2 (M₁ + M₂) (by omega) T hT).2 (not_le.2 h3)

end AntimagicTrees
