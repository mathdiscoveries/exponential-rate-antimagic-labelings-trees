/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Rooted
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Basic.Real.Basic

/-!
# The degrees in a tree

In a tree with `m ≥ 1` edges the numbers of leaves, of vertices of degree two and of branch vertices add up to
`m + 1`, and `∑ (deg v - 2) = -2` gives `b + 2 ≤ ℓ`, as in Section 11 of the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

theorem degree_pos_of_isTree (hT : T.IsTree) (hm : 1 ≤ m) (v : Fin (m + 1)) : 1 ≤ T.degree v := by
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  exact hT.connected.preconnected.degree_pos_of_nontrivial v

theorem degree_le (v : Fin (m + 1)) : T.degree v ≤ m := by
  have h := T.degree_lt_card_verts v
  rw [Fintype.card_fin] at h
  omega

theorem sum_degree (hT : T.IsTree) : ∑ v, T.degree v = 2 * m := by
  have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 hT).2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  rw [T.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]
  omega

/-- `ℓ + n_2 + b = m + 1`. -/
theorem numDegree_add (hT : T.IsTree) (hm : 1 ≤ m) :
    numDegree T 1 + numDegree T 2 + numBranch T = m + 1 := by
  have h : ∀ v, 1 = (if T.degree v = 1 then 1 else 0) + (if T.degree v = 2 then 1 else 0) +
      if 3 ≤ T.degree v then 1 else 0 := by
    intro v
    have h1 := degree_pos_of_isTree hT hm v
    split_ifs <;> omega
  have h2 : ∑ _v : Fin (m + 1), 1 = m + 1 := by simp
  rw [← h2, Finset.sum_congr rfl fun v _ => h v, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [numDegree, numBranch, Finset.card_filter]

/-- `b + 2 ≤ ℓ`. -/
theorem numBranch_add_two_le (hT : T.IsTree) (hm : 1 ≤ m) : numBranch T + 2 ≤ numDegree T 1 := by
  have h1 : ∑ v, (T.degree v + (if T.degree v = 1 then 1 else 0)) ≥
      ∑ v, (2 + if 3 ≤ T.degree v then 1 else 0) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 := degree_pos_of_isTree hT hm v
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_degree hT] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  simp only [numDegree, numBranch, Finset.card_filter]
  omega

/-- A tree with at least two edges has a vertex that is not a leaf. -/
theorem numDegree_one_le (hT : T.IsTree) (hm : 2 ≤ m) : numDegree T 1 ≤ m := by
  by_contra hc
  have h1 : (Finset.univ.filter fun v => T.degree v = 1) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    rw [numDegree] at hc
    omega
  have h2 := sum_degree hT
  have h3 : ∀ v ∈ Finset.univ, T.degree v = 1 := fun v hv => by
    rw [← h1] at hv
    exact (Finset.mem_filter.1 hv).2
  rw [Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

theorem sum_numDegree_eq : ∑ d ∈ Finset.Icc 3 m, numDegree T d = numBranch T := by
  simp only [numDegree, numBranch, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq]
  have := degree_le (T := T) v
  simp only [Finset.mem_Icc, this, and_true]

end AntimagicTrees
