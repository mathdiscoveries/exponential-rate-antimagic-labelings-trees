/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.LowerBound
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.UpperBound
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.PathSpider
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SmallTrees

/-!
# The parts (A) and (B) of the theorem

The lower bound for all trees, for trees close to a star and for all others, and the consequences for the number
of antimagic labelings (Section 11 of the written proof).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology
open scoped Classical

/-- The rate of a tree with `m ≥ 1` edges is nonnegative if the tree has at least one and at most `m` leaves. -/
theorem IsPotential.rate_nonneg {u v : ℝ → ℝ} {M : ℝ} (hp : IsPotential u v M) {m : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) (hm : 1 ≤ m) (h1 : (numDegree T 1 : ℝ) ≤ m) (h2 : (m : ℝ) + 1 - numDegree T 1 ≤ m) :
    0 ≤ rate (prodDensity u v) T := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl0 : 0 ≤ (numDegree T 1 : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm'.le
  have hl1 : (numDegree T 1 : ℝ) / m ≤ 1 := (div_le_one hm').2 h1
  have hw0 := load_nonneg T hp
  have hw1 : ∀ s, load (prodDensity u v) T s ≤ 1 := by
    intro s
    refine (load_le T hp hT hm s).trans ?_
    have h3 : 1 - (numDegree T 1 : ℝ) / m + 1 / m = ((m : ℝ) + 1 - numDegree T 1) / m := by field_simp; ring
    have h4 : 1 - (numDegree T 1 : ℝ) / m + 1 / m ≤ 1 := by rw [h3]; exact (div_le_one hm').2 h2
    have h5 : 0 ≤ 1 - (numDegree T 1 : ℝ) / m + 1 / m := by
      have : 0 ≤ 1 / (m : ℝ) := by positivity
      linarith
    have h6 : max (1 - Real.exp (-M)) (3 / 4) ≤ 1 := max_le (by linarith [Real.exp_pos (-M)]) (by norm_num)
    have h7 : 0 ≤ max (1 - Real.exp (-M)) (3 / 4 : ℝ) := le_max_of_le_right (by norm_num)
    exact mul_le_one₀ h4 h7 h6
  rw [rate]
  refine add_nonneg (add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hm'.le)
    hp.minimizer.admissible.entropy_nonneg) ?_) ?_
  · refine intervalIntegral.integral_nonneg zero_le_one fun s _ => sub_nonneg.2 ?_
    exact D_mono hl0 (le_min hl1 (by linarith [hw0 s])) (min_le_left _ _)
  · exact setIntegral_nonneg measurableSet_Ioi fun s _ => D_nonneg (hw1 s)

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
  obtain ⟨u, v, M, hp⟩ := exists_isPotential
  obtain ⟨η, hη, M₁, h1⟩ := near_star hB hC (half_pos hδ)
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = min η 1 / 2 := ⟨_, rfl⟩
  have e0 : 0 < η₀ := hη₀ ▸ half_pos (lt_min hη one_pos)
  have e1 : η₀ ≤ 1 := by rw [hη₀]; linarith [min_le_right η 1]
  obtain ⟨ε₀, hε₀, M₂, h2⟩ := main_case hp hB (half_pos hδ) e0 e1
  obtain ⟨M₃, h3⟩ := hp.linearBound_le (half_pos hδ)
  obtain ⟨M₄, h4⟩ := eventually_atTop.1 (hε.eventually_lt_const (lt_min hε₀ (lt_min hη one_pos)))
  refine ⟨M₁ + M₂ + M₃ + M₄ + 2, fun m hm T hT F Z hs => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have g4 := h4 m (by omega)
  have g5 : ε m ≤ ε₀ := (g4.le).trans (min_le_left _ _)
  have g6 : ε m ≤ η := (g4.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hF := hs.card_le
  have hZ : ∀ z ∈ Z, m < z := fun z hz => (hs.forbidden_range z hz).1
  have key : 0 < goodCount T F Z ∧
      -(m * rate (prodDensity u v) T) - δ / 2 * m ≤ Real.log (goodCount T F Z / m.factorial) := by
    by_cases hc : ((Finset.univ.filter fun v => T.degree v ≠ 1).card : ℝ) ≤ min η 1 * m
    · have c1 := hc.trans (mul_le_mul_of_nonneg_right (min_le_left η 1) hm'.le)
      have c2 := hc.trans (mul_le_mul_of_nonneg_right (min_le_right η 1) hm'.le)
      obtain ⟨k1, k2⟩ := h1 m (by omega) T hT F Z ⟨hs.zero_mem, hs.card_le, hs.offset_range, hs.forbidden_range,
        hs.sparse.trans (mul_le_mul_of_nonneg_right g6 hm'.le)⟩ c1
      refine ⟨k1, le_trans ?_ k2⟩
      have k3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1)))) (p := fun v => T.degree v = 1)
      rw [Finset.card_univ, Fintype.card_fin] at k3
      have k4 : (numDegree T 1 : ℝ) + (Finset.univ.filter fun v => T.degree v ≠ 1).card = m + 1 := by
        rw [numDegree]
        exact_mod_cast k3
      have k5 : (numDegree T 1 : ℝ) ≤ m := by exact_mod_cast numDegree_one_le hT (by omega)
      have k6 := hp.rate_nonneg hT (by omega) k5 (by linarith)
      have k7 := mul_nonneg hm'.le k6
      linarith
    · refine h2 m (by omega) T hT F Z hF hZ (hs.sparse.trans (mul_le_mul_of_nonneg_right g5 hm'.le)) ?_
      push Not at hc
      rw [show 2 * η₀ = min η 1 by rw [hη₀]; ring]
      exact hc.le
  refine ⟨key.1, ?_, ?_⟩
  · rw [hp.rate_congr hf]
    have := mul_pos hδ hm'
    linarith [key.2]
  · linarith [key.2, h3 m (by omega) T hT]

/-- The bounds for the number of antimagic labelings, with a nonnegative constant in the upper bound. -/
theorem tree_count_bounds_nonneg :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        0 < antimagicCount T ∧
        linearBound T - δ * m ≤ Real.log (antimagicCount T / m.factorial) ∧
        Real.log (antimagicCount T / m.factorial) ≤
          -gamma * m + C₀ * (numDegree T 1 * Real.log (Real.exp 1 * m / numDegree T 1)) + δ * m := by
  obtain ⟨C₀, hC₀, hu⟩ := exists_upper_bound
  obtain ⟨f, hf, -, -⟩ := minimizer_exists_unique
  refine ⟨C₀, hC₀, fun δ hδ => ?_⟩
  obtain ⟨M₁, h1⟩ := hu δ hδ
  obtain ⟨M₂, h2⟩ := uniform_lower_bound f hf 1 le_rfl 2 one_lt_two (fun _ => 0) tendsto_const_nhds δ hδ
  refine ⟨M₁ + M₂, fun m hm T hT => ?_⟩
  have h3 := h2 m (by omega) T hT (fun _ => {0}) ∅ (by
    refine ⟨fun _ => Finset.mem_singleton_self 0, fun _ => (Finset.card_singleton 0).le, fun v a ha h0 => ?_,
      fun z hz => absurd hz (Finset.notMem_empty z), ?_⟩
    · exact absurd (Finset.mem_singleton.1 ha) h0
    · simp)
  rw [goodCount_trivial] at h3
  exact ⟨h3.1, h3.2.2, h1 m (by omega) T hT h3.1⟩

/-- **(B), the two-sided bound.** There is an absolute constant `C₀` such that, uniformly over all trees with
`m` edges, `-γ m + ℓ/20 + (γ - κ) b - o(m) ≤ log (A(T) / m!) ≤ -γ m + C₀ ℓ log (e m / ℓ) + o(m)`. -/
theorem tree_count_bounds :
    ∃ C₀ : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        0 < antimagicCount T ∧
        linearBound T - δ * m ≤ Real.log (antimagicCount T / m.factorial) ∧
        Real.log (antimagicCount T / m.factorial) ≤
          -gamma * m + C₀ * (numDegree T 1 * Real.log (Real.exp 1 * m / numDegree T 1)) + δ * m := by
  obtain ⟨C₀, -, h⟩ := tree_count_bounds_nonneg
  exact ⟨C₀, h⟩

/-- This bound replaces the limit of `x log (e / x)` at `0` in Section 11 of the written proof. -/
theorem log_term_le {l m t : ℝ} (hl : 0 ≤ l) (hm : 0 < m) (h : l ≤ t * m) :
    l * Real.log (Real.exp 1 * m / l) ≤ 2 * √t * m := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [zero_mul]; positivity
  · obtain ⟨s, hs⟩ : ∃ s, s = √(l / m) := ⟨_, rfl⟩
    have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = l / m := by rw [hs]; exact Real.sq_sqrt (by positivity)
    have hst : s ≤ √t := hs ▸ Real.sqrt_le_sqrt (by rwa [div_le_iff₀ hm])
    have h1 : Real.exp 1 * m / l = Real.exp 1 * s⁻¹ ^ 2 := by rw [inv_pow, hs2, inv_div]; ring
    have h2 : Real.log (Real.exp 1 * m / l) ≤ 2 * s⁻¹ := by
      rw [h1, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hs0)
      push_cast
      linarith
    have h3 : l = s ^ 2 * m := by rw [hs2]; field_simp
    calc l * Real.log (Real.exp 1 * m / l) ≤ l * (2 * s⁻¹) := mul_le_mul_of_nonneg_left h2 hl.le
      _ = 2 * s * m := by rw [h3]; field_simp
      _ ≤ 2 * √t * m := by gcongr

theorem linearBound_ge {m : ℕ} (T : SimpleGraph (Fin (m + 1))) :
    -gamma * m + (numDegree T 1 : ℝ) / 20 ≤ linearBound T := by
  rw [linearBound]
  have h1 := kappa_lt_gamma
  have h2 : (0 : ℝ) ≤ numBranch T := Nat.cast_nonneg _
  have h3 := mul_nonneg (by linarith : 0 ≤ gamma - kappa) h2
  linarith

/-- **(B), the equality case.** Let `T i` be any sequence of trees, where `T i` has `μ i` edges. Then
`log (A(T i) / (μ i)!) = -γ μ i + o(μ i)` if and only if the number of leaves of `T i` is `o(μ i)`. Both
conditions restrict only the members with many edges, and nothing is assumed about how `μ i` varies. -/
theorem rate_iff_leaves (μ : ℕ → ℕ) (T : ∀ i, SimpleGraph (Fin (μ i + 1))) (hT : ∀ i, (T i).IsTree) :
    (∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ μ i → 0 < antimagicCount (T i) ∧
        |Real.log (antimagicCount (T i) / (μ i).factorial) + gamma * μ i| ≤ δ * μ i) ↔
      ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ i, M ≤ μ i → (numDegree (T i) 1 : ℝ) ≤ δ * μ i := by
  obtain ⟨C₀, hC₀, hb⟩ := tree_count_bounds_nonneg
  constructor
  · intro h δ hδ
    obtain ⟨M₁, h1⟩ := h (δ / 40) (by positivity)
    obtain ⟨M₂, h2⟩ := hb (δ / 40) (by positivity)
    refine ⟨M₁ + M₂, fun i hi => ?_⟩
    have h3 := (abs_le.1 (h1 i (by omega)).2).2
    have h4 := (h2 (μ i) (by omega) (T i) (hT i)).2.1
    linarith [linearBound_ge (T i)]
  · intro h δ hδ
    obtain ⟨t, ht⟩ : ∃ t, t = (δ / (4 * (C₀ + 1))) ^ 2 := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    have hts : C₀ * (2 * √t) ≤ δ / 2 := by
      rw [ht, Real.sqrt_sq (by positivity)]
      have h1 : (C₀ + 1) * (2 * (δ / (4 * (C₀ + 1)))) = δ / 2 := by field_simp; ring
      have h2 : 0 ≤ 2 * (δ / (4 * (C₀ + 1))) := by positivity
      linarith
    obtain ⟨M₁, h1⟩ := h t ht0
    obtain ⟨M₂, h2⟩ := hb (δ / 2) (by positivity)
    refine ⟨M₁ + M₂ + 1, fun i hi => ?_⟩
    have hm : (0 : ℝ) < μ i := by exact_mod_cast (by omega : 0 < μ i)
    obtain ⟨h3, h4, h5⟩ := h2 (μ i) (by omega) (T i) (hT i)
    have h6 := mul_le_mul_of_nonneg_left (log_term_le (Nat.cast_nonneg _) hm (h1 i (by omega))) hC₀
    have h7 := mul_le_mul_of_nonneg_right hts hm.le
    have h8 : (0 : ℝ) ≤ numDegree (T i) 1 := Nat.cast_nonneg _
    have h9 := mul_pos hδ hm
    refine ⟨h3, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [linearBound_ge (T i)]
    · linarith

/-- A vertex of degree one has one neighbour, for every instance that lists the neighbours. -/
theorem eq_of_degree_one {V : Type*} {G : SimpleGraph V} {v : V} {_ : Fintype (G.neighborSet v)} (h : G.degree v = 1)
    {u w : V} (hu : G.Adj v u) (hw : G.Adj v w) : u = w :=
  Finset.card_le_one.1 h.le u ((G.mem_neighborFinset v u).2 hu) w ((G.mem_neighborFinset v w).2 hw)

/-- The path has at most two leaves. -/
theorem numDegree_path_le (m : ℕ) : numDegree (SimpleGraph.pathGraph (m + 1)) 1 ≤ 2 := by
  refine (Finset.card_le_card (t := {0, Fin.last m}) fun v hv => ?_).trans Finset.card_le_two
  have h1 := (Finset.mem_filter.1 hv).2
  by_contra h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  obtain ⟨h3, h4⟩ := h2
  have h5 : (v : ℕ) ≠ 0 := fun h => h3 (Fin.ext h)
  have h6 : (v : ℕ) ≠ m := fun h => h4 (Fin.ext h)
  have h7 := v.2
  have h8 := eq_of_degree_one h1 (u := ⟨v - 1, by omega⟩) (w := ⟨v + 1, by omega⟩) (SimpleGraph.pathGraph_adj.2 (Or.inr (by
    show (v : ℕ) - 1 + 1 = v
    omega))) (SimpleGraph.pathGraph_adj.2 (Or.inl rfl))
  have h10 := Fin.ext_iff.1 h8
  simp only at h10
  omega

/-- **(B), the path.** `log (A(P_{m+1}) / m!) = -γ m + o(m)` for the path with `m` edges. -/
theorem path_rate (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      0 < antimagicCount (SimpleGraph.pathGraph (m + 1)) ∧
      |Real.log (antimagicCount (SimpleGraph.pathGraph (m + 1)) / m.factorial) + gamma * m| ≤ δ * m := by
  refine (rate_iff_leaves (fun i => i) (fun i => SimpleGraph.pathGraph (i + 1)) fun i => isTree_path i).2 (fun δ hδ => ?_) δ hδ
  refine ⟨⌈2 / δ⌉₊, fun i hi => ?_⟩
  have h1 : 2 / δ ≤ i := (Nat.le_ceil _).trans (by exact_mod_cast hi)
  rw [div_le_iff₀ hδ] at h1
  have h2 : (numDegree (SimpleGraph.pathGraph (i + 1)) 1 : ℝ) ≤ 2 := by exact_mod_cast numDegree_path_le i
  linarith

/-- **(B), paths are minimal on the exponential scale.** Uniformly over all trees with `m` edges,
`log (A(T) / m!) ≥ -γ m - o(m)`, and `log (A(T) / m!) ≥ log (A(P_{m+1}) / m!) - o(m)`. -/
theorem paths_minimize (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      0 < antimagicCount T ∧
      -gamma * m - δ * m ≤ Real.log (antimagicCount T / m.factorial) ∧
      Real.log (antimagicCount (SimpleGraph.pathGraph (m + 1)) / m.factorial) - δ * m ≤
        Real.log (antimagicCount T / m.factorial) := by
  obtain ⟨C₀, -, hb⟩ := tree_count_bounds_nonneg
  obtain ⟨M₁, h1⟩ := hb (δ / 2) (half_pos hδ)
  obtain ⟨M₂, h2⟩ := path_rate (δ / 2) (half_pos hδ)
  refine ⟨M₁ + M₂, fun m hm T hT => ?_⟩
  obtain ⟨h3, h4, -⟩ := h1 m (by omega) T hT
  have h5 := (abs_le.1 (h2 m (by omega)).2).2
  have h6 := linearBound_ge T
  have h7 : (0 : ℝ) ≤ numDegree T 1 := Nat.cast_nonneg _
  have h8 : 0 ≤ δ * m := mul_nonneg hδ.le (Nat.cast_nonneg _)
  exact ⟨h3, by linarith, by linarith⟩

end AntimagicTrees
