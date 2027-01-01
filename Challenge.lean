/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The exponential rate of antimagic labelings of trees

A labeling of a tree with `m` edges by the numbers `1, ..., m`, each used once, is antimagic if the sums of the
labels at the vertices are pairwise distinct. `A(T)` is the number of antimagic labelings of `T`, so
`A(T) / m!` is the probability that a uniformly random labeling is antimagic.

The constant `γ` is the minimum of an entropy functional over the probability densities on the unit square with
uniform marginals whose coordinate sum has density at most one. The results, for trees with `m → ∞` edges:

* `0.4018 < γ ≤ 1/2`, and paths have `log (A(P_{m+1}) / m!) = -γ m + o(m)`;
* on the exponential scale no tree has fewer antimagic labelings than the path, and a sequence of trees has the
  rate of the path if and only if the number of leaves is `o(m)`;
* the lower bound holds in the sharper form `-m G(T) - o(m)`, also when sparse lists of offsets are added to the
  vertex sums and sparse sets of values are forbidden, if for fixed `B` and `C` every list contains `0` and has at
  most `B` elements, and the nonzero offsets and the forbidden values lie in `[m + 1, C m]`;
* the trees `B_{m,k}` show that a vertex of degree two can cost more than `γ`.

This file states the results. Its proofs are placeholders.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology
open scoped Classical

/-! ## 1. The variational problem -/

/-- The convex function `D(u) = u + (1 - u) log (1 - u)` on `[0, 1]`. In Lean `log 0 = 0`, so `D 1 = 1`, which
is the convention `0 log 0 = 0`. -/
def D (u : ℝ) : ℝ := u + (1 - u) * Real.log (1 - u)

/-- The sum density `Tf(s) = ∫ f(x, s - x) dx`. For a probability density `f` on the plane it is the density
of `x + y`. -/
def sumDensity (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, f x (s - x)

/-- The integral of `f log f` over the unit square `[0, 1]²`. -/
def entropy (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ q in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, f q.1 q.2 * Real.log (f q.1 q.2)

/-- The densities of the variational problem: probability densities on `[0, 1]²`, extended by zero, with both
marginals uniform on `[0, 1]` and with `Tf ≤ 1` almost everywhere. The marginals give total mass `1`.

The integral of `f log f` is well defined in `(-∞, ∞]`, because `r log r ≥ -1/e`. The field
`entropy_integrable` says that it is finite. This changes neither the infimum nor the minimizers: a density
for which it is `∞` has the value `∞` in the variational problem. -/
structure Admissible (f : ℝ → ℝ → ℝ) : Prop where
  /-- `f` is a measurable function of the two variables. -/
  measurable : Measurable (Function.uncurry f)
  /-- `f` is nonnegative. -/
  nonneg : ∀ x y, 0 ≤ f x y
  /-- `f` vanishes outside the unit square. -/
  eq_zero : ∀ x y, ¬ (x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1) → f x y = 0
  /-- The first marginal is uniform on `[0, 1]`. -/
  fst_uniform : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) 1 → ∫ y, f x y = 1
  /-- The second marginal is uniform on `[0, 1]`. -/
  snd_uniform : ∀ᵐ y, y ∈ Set.Icc (0 : ℝ) 1 → ∫ x, f x y = 1
  /-- `f log f` is integrable over the unit square. -/
  entropy_integrable : IntegrableOn (fun q : ℝ × ℝ => f q.1 q.2 * Real.log (f q.1 q.2))
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  /-- The sum density is at most one. -/
  sumDensity_le_one : ∀ᵐ s, sumDensity f s ≤ 1

/-- The functional `Φ(f) = ∫ f log f + ∫₀² D(Tf(s)) ds` of the variational problem. -/
def Phi (f : ℝ → ℝ → ℝ) : ℝ := entropy f + ∫ s in (0 : ℝ)..2, D (sumDensity f s)

/-- The constant `γ`, the infimum of `Φ` over the admissible densities. The set of values is nonempty and
bounded below, and the infimum is attained (`minimizer_exists_unique`). -/
def gamma : ℝ := sInf (Phi '' {f | Admissible f})

/-- `f` minimizes `Φ` among the admissible densities and is invariant under the exchange of the coordinates
and under the reflection `(x, y) ↦ (1 - x, 1 - y)`, up to a null set. -/
structure IsSymmetricMinimizer (f : ℝ → ℝ → ℝ) : Prop where
  /-- `f` is admissible. -/
  admissible : Admissible f
  /-- `f` attains the smallest value of `Φ`. -/
  minimal : ∀ g, Admissible g → Phi f ≤ Phi g
  /-- `f` is invariant under the exchange of the coordinates. -/
  swap : ∀ᵐ q : ℝ × ℝ, f q.2 q.1 = f q.1 q.2
  /-- `f` is invariant under the simultaneous reflection of both coordinates. -/
  reflect : ∀ᵐ q : ℝ × ℝ, f (1 - q.1) (1 - q.2) = f q.1 q.2

/-- The density `g_d` of the sum of `d` independent uniform variables on `[0, 1]`, for `d ≥ 1`
(`uniformSum_law`). It is the indicator of `[0, 1]` for `d = 1`, and
`g_{d+1}(s) = ∫₀¹ g_d(s - x) dx`. The value `0` for `d = 0` is never used. -/
def uniformSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) s
  | d + 2, s => ∫ x in (0 : ℝ)..1, uniformSum (d + 1) (s - x)

/-- The constant `κ = ∫₀³ D(g₃(s)) ds`. -/
def kappa : ℝ := ∫ s in (0 : ℝ)..3, D (uniformSum 3 s)

/-! ## 2. Labelings of trees

A tree with `m` edges has `m + 1` vertices, so its vertex set is taken to be `Fin (m + 1)`. An edge labeling
is a bijection `σ : T.edgeSet ≃ Fin m`, and the label of the edge `e` is `σ e + 1`, which runs through
`1, ..., m`. -/

/-- The vertex sum `s(v)`: the sum of the labels `σ e + 1` of the edges `e` at `v`. -/
def vertexSum {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (σ : T.edgeSet ≃ Fin m) (v : Fin (m + 1)) : ℕ :=
  ∑ e : T.edgeSet, if v ∈ (e : Sym2 (Fin (m + 1))) then (σ e : ℕ) + 1 else 0

/-- `A(T)`: the number of antimagic labelings, that is, of the bijections from the edges onto `{1, ..., m}`
for which the vertex sums are pairwise distinct. -/
def antimagicCount {m : ℕ} (T : SimpleGraph (Fin (m + 1))) : ℕ :=
  Nat.card {σ : T.edgeSet ≃ Fin m // Function.Injective (vertexSum T σ)}

/-- The indexed sums `s(v) + a`, for a vertex `v` and `a ∈ F v`, are distinct for different pairs `(v, a)` and
none of them lies in `Z`. -/
def IsGood {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ)
    (σ : T.edgeSet ≃ Fin m) : Prop :=
  (∀ v w, ∀ a ∈ F v, ∀ b ∈ F w, vertexSum T σ v + a = vertexSum T σ w + b → v = w ∧ a = b) ∧
    ∀ v, ∀ a ∈ F v, vertexSum T σ v + a ∉ Z

/-- `N`: the number of bijections from the edges onto `{1, ..., m}` for which the indexed sums `s(v) + a`,
`a ∈ F v`, are distinct and avoid `Z`. -/
def goodCount {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) : ℕ :=
  Nat.card {σ : T.edgeSet ≃ Fin m // IsGood T F Z σ}

/-- The conditions of part (A) on the lists `F v` and on the set `Z`, for a tree with `m` edges: every list
contains `0`, has at most `B` elements, and its other elements lie in `[m + 1, C m]`; the elements of `Z` lie
in `[m + 1, C m]`; and `|Z| + |{v : F v ≠ {0}}| ≤ ε m`. All these integers are nonnegative, so they are
written as natural numbers. -/
structure IsSparseData {m : ℕ} (B : ℕ) (C ε : ℝ) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) : Prop where
  /-- Every list contains `0`. -/
  zero_mem : ∀ v, 0 ∈ F v
  /-- Every list has at most `B` elements. -/
  card_le : ∀ v, (F v).card ≤ B
  /-- The nonzero offsets lie in `[m + 1, C m]`. -/
  offset_range : ∀ v, ∀ a ∈ F v, a ≠ 0 → m + 1 ≤ a ∧ (a : ℝ) ≤ C * m
  /-- The forbidden values lie in `[m + 1, C m]`. -/
  forbidden_range : ∀ z ∈ Z, m + 1 ≤ z ∧ (z : ℝ) ≤ C * m
  /-- Forbidden values and vertices with a nontrivial list are few. -/
  sparse : (Z.card : ℝ) + ((Finset.univ.filter fun v => F v ≠ {0}).card : ℝ) ≤ ε * m

/-- `n_d`: the number of vertices of degree `d`. The number of leaves is `ℓ = n_1`. -/
def numDegree {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun v => T.degree v = d).card

/-- `b`: the number of vertices of degree at least three. -/
def numBranch {m : ℕ} (T : SimpleGraph (Fin (m + 1))) : ℕ :=
  (Finset.univ.filter fun v => 3 ≤ T.degree v).card

/-- The function `w = (n_2 Tf + ∑_{d ≥ 3} n_d g_d) / m`. The sum stops at `m`, because no degree exceeds the
number `m` of edges. -/
def load {m : ℕ} (f : ℝ → ℝ → ℝ) (T : SimpleGraph (Fin (m + 1))) (s : ℝ) : ℝ :=
  ((numDegree T 2 : ℝ) * sumDensity f s +
    ∑ d ∈ Finset.Icc 3 m, (numDegree T d : ℝ) * uniformSum d s) / m

/-- The rate `G(T) = (n_2 / m) I + ∫₀¹ (D(min(1, λ + w)) - D(λ)) ds + ∫₁^∞ D(w) ds` with `λ = ℓ / m`, where
`I = entropy f` and `w = load f T`. -/
def rate {m : ℕ} (f : ℝ → ℝ → ℝ) (T : SimpleGraph (Fin (m + 1))) : ℝ :=
  (numDegree T 2 : ℝ) / m * entropy f +
    (∫ s in (0 : ℝ)..1,
      (D (min 1 ((numDegree T 1 : ℝ) / m + load f T s)) - D ((numDegree T 1 : ℝ) / m))) +
    ∫ s in Set.Ioi (1 : ℝ), D (load f T s)

/-- The linear lower bound `-γ m + ℓ / 20 + (γ - κ) b`. -/
def linearBound {m : ℕ} (T : SimpleGraph (Fin (m + 1))) : ℝ :=
  -gamma * m + (numDegree T 1 : ℝ) / 20 + (gamma - kappa) * numBranch T

/-- The tree `B_{m,k}`, for `2 k ≤ m`: a hub with `m - 2 k` leaves and `k` legs of length two. The hub is the
vertex `0`, its neighbours are `1, ..., m - k`, and the neighbour `j ≤ k` is joined to one more vertex,
`m - k + j` (`spider_spec`). -/
def spider (m k : ℕ) : SimpleGraph (Fin (m + 1)) :=
  SimpleGraph.fromRel fun a b =>
    ((a : ℕ) = 0 ∧ 1 ≤ (b : ℕ) ∧ (b : ℕ) ≤ m - k) ∨
      (1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ k ∧ (b : ℕ) = m - k + a)

/-! ## 3. The main theorem

`Real.log 0 = 0` in Lean, while the logarithm of a zero count means `-∞`. So every lower bound for
`log (N / m!)` below also states that the count `N` is positive.

An error `o(m)`, uniform over a family of trees with further data, is written with `δ > 0` and a number `M`
that depends on `δ` and on the quantities fixed before it, but on nothing after it: for all members with
`m ≥ M` edges the error is at most `δ m`. -/

/-- **The whole theorem.** The bounds for the constants, the existence of a symmetric minimizer, and the parts
(A), (B) and (C). The theorems below state the parts one by one. -/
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
  sorry

/-! ## 4. The parts of the theorem -/

/-- **The constants.** `0.4018 < γ ≤ 1/2` and `κ < 0.395`. -/
theorem constants_bounds : 0.4018 < gamma ∧ gamma ≤ 1 / 2 ∧ kappa < 0.395 := by
  sorry

/-- **The minimizer.** The infimum `γ` is attained by an admissible density with both symmetries, and every
minimizer agrees with it almost everywhere. So `Tf`, up to a null set, and the integral of `f log f` do not
depend on the choice of the minimizer in part (A). -/
theorem minimizer_exists_unique :
    ∃ f, IsSymmetricMinimizer f ∧ Phi f = gamma ∧
      ∀ g, Admissible g → Phi g = gamma → ∀ᵐ q : ℝ × ℝ, g q.1 q.2 = f q.1 q.2 := by
  sorry

/-- **(A), the uniform lower bound.** Fix a symmetric minimizer `f`, a positive integer `B`, a real `C > 1` and
a sequence `ε m → 0`. Then `log (N / m!) ≥ -m G(T) - o(m)` and `log (N / m!) ≥ -γ m + ℓ/20 + (γ - κ) b - o(m)`,
uniformly over all trees with `m` edges and all lists `F` and sets `Z` with `IsSparseData B C (ε m) F Z`. -/
theorem uniform_lower_bound (f : ℝ → ℝ → ℝ) (hf : IsSymmetricMinimizer f) (B : ℕ) (hB : 1 ≤ B)
    (C : ℝ) (hC : 1 < C) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∀ (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ), IsSparseData B C (ε m) F Z →
        0 < goodCount T F Z ∧
        -(m * rate f T) - δ * m ≤ Real.log (goodCount T F Z / m.factorial) ∧
        linearBound T - δ * m ≤ Real.log (goodCount T F Z / m.factorial) := by
  sorry

/-- **(B), the two-sided bound.** There is an absolute constant `C₀` such that, uniformly over all trees with
`m` edges, `-γ m + ℓ/20 + (γ - κ) b - o(m) ≤ log (A(T) / m!) ≤ -γ m + C₀ ℓ log (e m / ℓ) + o(m)`. -/
theorem tree_count_bounds :
    ∃ C₀ : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        0 < antimagicCount T ∧
        linearBound T - δ * m ≤ Real.log (antimagicCount T / m.factorial) ∧
        Real.log (antimagicCount T / m.factorial) ≤
          -gamma * m + C₀ * (numDegree T 1 * Real.log (Real.exp 1 * m / numDegree T 1)) + δ * m := by
  sorry

/-- **(B), the path.** `log (A(P_{m+1}) / m!) = -γ m + o(m)` for the path with `m` edges. -/
theorem path_rate (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      0 < antimagicCount (SimpleGraph.pathGraph (m + 1)) ∧
      |Real.log (antimagicCount (SimpleGraph.pathGraph (m + 1)) / m.factorial) + gamma * m| ≤ δ * m := by
  sorry

/-- **(B), paths are minimal on the exponential scale.** Uniformly over all trees with `m` edges,
`log (A(T) / m!) ≥ -γ m - o(m)`, and `log (A(T) / m!) ≥ log (A(P_{m+1}) / m!) - o(m)`. -/
theorem paths_minimize (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      0 < antimagicCount T ∧
      -gamma * m - δ * m ≤ Real.log (antimagicCount T / m.factorial) ∧
      Real.log (antimagicCount (SimpleGraph.pathGraph (m + 1)) / m.factorial) - δ * m ≤
        Real.log (antimagicCount T / m.factorial) := by
  sorry

/-- **(B), the equality case.** Let `T i` be any sequence of trees, where `T i` has `μ i` edges. Then
`log (A(T i) / (μ i)!) = -γ μ i + o(μ i)` if and only if the number of leaves of `T i` is `o(μ i)`. Both
conditions restrict only the members with many edges, and nothing is assumed about how `μ i` varies. -/
theorem rate_iff_leaves (μ : ℕ → ℕ) (T : ∀ i, SimpleGraph (Fin (μ i + 1))) (hT : ∀ i, (T i).IsTree) :
    (∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ μ i → 0 < antimagicCount (T i) ∧
        |Real.log (antimagicCount (T i) / (μ i).factorial) + gamma * μ i| ≤ δ * μ i) ↔
      ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ μ i → (numDegree (T i) 1 : ℝ) ≤ δ * μ i := by
  sorry

/-- **(C), the count for `B_{m,k}`**, with explicit constants: `|log (A(B_{m,k}) / m!) + k log 2| ≤ 40 k² / m`
for `m ≥ 100` and `1 ≤ k ≤ m / 10`. -/
theorem spider_count (m k : ℕ) (hm : 100 ≤ m) (hk : 1 ≤ k) (hkm : (k : ℝ) ≤ m / 10) :
    0 < antimagicCount (spider m k) ∧
      |Real.log (antimagicCount (spider m k) / m.factorial) + k * Real.log 2| ≤ 40 * k ^ 2 / m := by
  sorry

/-- **(C), the consequence.** `γ ≤ 1/2 < log 2`, and the bound `log (A(T) / m!) ≥ -γ n_2 - κ b - o(m)` fails: there
is `δ > 0` such that for every large `m` some tree with `m` edges has antimagic labelings and
`log (A(T) / m!) < -γ n_2 - κ b - δ m`. -/
theorem no_degree_bound :
    gamma ≤ 1 / 2 ∧ 1 / 2 < Real.log 2 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ T : SimpleGraph (Fin (m + 1)), T.IsTree ∧
      0 < antimagicCount T ∧
      Real.log (antimagicCount T / m.factorial) <
        -gamma * numDegree T 2 - kappa * numBranch T - δ * m := by
  sorry

/-- **The sparsity in (A) is needed.** On the path with `m` edges take the list `{0, m + 1}` at every vertex and
the single forbidden value `m + 1`. Then no bijection satisfies the condition of (A). -/
theorem sparsity_needed (m : ℕ) :
    goodCount (SimpleGraph.pathGraph (m + 1)) (fun _ => {0, m + 1}) {m + 1} = 0 := by
  sorry

/-! ## 5. Two facts behind the definitions -/

/-- For `d ≥ 1` the function `uniformSum d` is nonnegative, vanishes at every point outside `[0, d]`, and is the
density of the sum of `d` independent uniform variables on `[0, 1]`. -/
theorem uniformSum_law (d : ℕ) (hd : 1 ≤ d) :
    (∀ s, 0 ≤ uniformSum d s) ∧ (∀ s, s ∉ Set.Icc (0 : ℝ) d → uniformSum d s = 0) ∧
    Measure.map (fun x : Fin d → ℝ => ∑ i, x i)
        (Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)) =
      volume.withDensity fun s => ENNReal.ofReal (uniformSum d s) := by
  sorry

/-- For `2 k ≤ m` the graph `spider m k` is the tree `B_{m,k}`: it is a tree, the hub `0` has `m - 2 k`
neighbours of degree one, `k` neighbours of degree two that are each joined to a vertex of degree one, and no
other neighbour, and every vertex other than the hub is either such a neighbour or the leaf beyond a neighbour
of degree two. -/
theorem spider_spec (m k : ℕ) (h : 2 * k ≤ m) :
    (spider m k).IsTree ∧ (spider m k).degree 0 = m - k ∧
      (Finset.univ.filter fun v => (spider m k).Adj 0 v ∧ (spider m k).degree v = 1).card = m - 2 * k ∧
      (Finset.univ.filter fun v => (spider m k).Adj 0 v ∧ (spider m k).degree v = 2 ∧
        ∃ u, u ≠ 0 ∧ (spider m k).Adj v u ∧ (spider m k).degree u = 1).card = k ∧
      ∀ u, u = 0 ∨ (spider m k).Adj 0 u ∨ ∃ v, (spider m k).Adj 0 v ∧ (spider m k).Adj v u := by
  sorry

end AntimagicTrees
