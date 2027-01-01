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
# Definitions

The variational problem with the constants `γ` and `κ`, edge labelings of trees and their counts, the rate
`G(T)`, and the trees `B_{m,k}`. `Challenge.lean` contains the same definitions with the same text.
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

end AntimagicTrees
