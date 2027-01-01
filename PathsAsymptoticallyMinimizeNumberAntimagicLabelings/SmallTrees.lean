/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases

/-!
# Labelings, first facts and small trees

The count with trivial data is the number of antimagic labelings, the vertex sum as a sum over the
neighbours, and the counts for the trees with one and two edges.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ}

theorem isGood_trivial_iff (T : SimpleGraph (Fin (m + 1))) (σ : T.edgeSet ≃ Fin m) :
    IsGood T (fun _ => {0}) ∅ σ ↔ Function.Injective (vertexSum T σ) := by
  constructor
  · intro h v w hvw
    exact (h.1 v w 0 (by simp) 0 (by simp) (by rw [hvw])).1
  · refine fun h => ⟨fun v w a ha b hb hab => ?_, fun _ _ _ => by simp⟩
    rw [Finset.mem_singleton] at ha hb
    subst ha hb
    exact ⟨h (by simpa using hab), rfl⟩

/-- With trivial lists and no forbidden value the count of part (A) is `A(T)`. So the lower bound in part (B) is a
case of part (A). -/
theorem goodCount_trivial (T : SimpleGraph (Fin (m + 1))) :
    goodCount T (fun _ => {0}) ∅ = antimagicCount T := by
  simp only [goodCount, antimagicCount, isGood_trivial_iff]

/-- The label of the edge `ab`, and `0` if `ab` is not an edge. -/
def edgeLabel (T : SimpleGraph (Fin (m + 1))) (σ : T.edgeSet ≃ Fin m) (a b : Fin (m + 1)) : ℕ :=
  if h : T.Adj a b then (σ ⟨s(a, b), h⟩ : ℕ) + 1 else 0

theorem edgeLabel_comm (T : SimpleGraph (Fin (m + 1))) (σ : T.edgeSet ≃ Fin m) (a b : Fin (m + 1)) :
    edgeLabel T σ a b = edgeLabel T σ b a := by
  by_cases h : T.Adj a b
  · have h1 : (⟨s(a, b), h⟩ : T.edgeSet) = ⟨s(b, a), h.symm⟩ := Subtype.ext Sym2.eq_swap
    rw [edgeLabel, edgeLabel, dite_eq_left h, dite_eq_left h.symm, h1]
  · rw [edgeLabel, edgeLabel, dite_eq_right h, dite_eq_right fun h' => h h'.symm]

theorem vertexSum_eq (T : SimpleGraph (Fin (m + 1))) (σ : T.edgeSet ≃ Fin m) (v : Fin (m + 1)) :
    vertexSum T σ v = ∑ w, edgeLabel T σ v w := by
  have h1 : ∑ w, edgeLabel T σ v w = ∑ w ∈ Finset.univ.filter (T.Adj v), edgeLabel T σ v w := by
    refine (Finset.sum_filter_of_ne fun w _ hw => ?_).symm
    by_contra h
    exact hw (dite_eq_right h)
  have h2 : vertexSum T σ v = ∑ e ∈ Finset.univ.filter
      (fun e : T.edgeSet => v ∈ (e : Sym2 (Fin (m + 1)))), ((σ e : ℕ) + 1) := by
    rw [vertexSum, Finset.sum_filter]
  rw [h1, h2]
  symm
  refine Finset.sum_bij (fun w hw => ⟨s(v, w), (Finset.mem_filter.1 hw).2⟩) (fun w hw => ?_)
    (fun w hw w' hw' h => ?_) (fun e he => ?_) fun w hw => ?_
  · simp
  · exact Sym2.congr_right.1 (Subtype.ext_iff.1 h)
  · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 (Finset.mem_filter.1 he).2
    have hT : T.Adj v w := by
      rw [← SimpleGraph.mem_edgeSet, ← hw]
      exact e.2
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩, Subtype.ext hw.symm⟩
  · rw [edgeLabel, dite_eq_left (Finset.mem_filter.1 hw).2]

theorem edgeLabel_pos {T : SimpleGraph (Fin (m + 1))} (σ : T.edgeSet ≃ Fin m) {a b : Fin (m + 1)}
    (h : T.Adj a b) : 0 < edgeLabel T σ a b := by
  rw [edgeLabel, dite_eq_left h]
  exact Nat.succ_pos _

theorem edgeLabel_le (T : SimpleGraph (Fin (m + 1))) (σ : T.edgeSet ≃ Fin m) (a b : Fin (m + 1)) :
    edgeLabel T σ a b ≤ m := by
  rw [edgeLabel]
  split_ifs
  · exact (σ _).isLt
  · exact Nat.zero_le _

theorem edgeLabel_ne {T : SimpleGraph (Fin (m + 1))} (σ : T.edgeSet ≃ Fin m) {a b c d : Fin (m + 1)}
    (h : T.Adj a b) (h' : T.Adj c d) (hne : s(a, b) ≠ s(c, d)) : edgeLabel T σ a b ≠ edgeLabel T σ c d := by
  rw [edgeLabel, edgeLabel, dite_eq_left h, dite_eq_left h']
  intro h1
  exact hne (Subtype.ext_iff.1 (σ.injective (Fin.ext (Nat.succ_injective h1))))

/-! ## The path with one edge -/

/-- The path with one edge, on two vertices. -/
abbrev path1 : SimpleGraph (Fin (1 + 1)) := SimpleGraph.pathGraph 2

theorem not_injective_path1 (σ : path1.edgeSet ≃ Fin 1) : ¬ Function.Injective (vertexSum path1 σ) := by
  intro h
  have h1 : vertexSum path1 σ 0 = vertexSum path1 σ 1 := by
    have h00 : edgeLabel path1 σ 0 0 = 0 := dite_eq_right (SimpleGraph.irrefl _)
    have h11 : edgeLabel path1 σ 1 1 = 0 := dite_eq_right (SimpleGraph.irrefl _)
    rw [vertexSum_eq, vertexSum_eq, Fin.sum_univ_two, Fin.sum_univ_two, h00, h11, edgeLabel_comm _ _ 1 0]
    omega
  exact absurd (h h1) (by decide)

theorem antimagicCount_path1 : antimagicCount path1 = 0 := by
  rw [antimagicCount, Nat.card_eq_zero]
  exact Or.inl ⟨fun σ => not_injective_path1 σ.1 σ.2⟩

/-! ## The path with two edges -/

/-- The path with two edges, on three vertices. -/
abbrev path2 : SimpleGraph (Fin (2 + 1)) := SimpleGraph.pathGraph 3

theorem path2_adj (a b : Fin 3) :
    path2.Adj a b ↔ (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a := SimpleGraph.pathGraph_adj

theorem path2_isTree : path2.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨SimpleGraph.connected_pathGraph_add_one 2, ?_⟩
  have h : path2.edgeSet = {s(0, 1), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, path2_adj]
      fin_cases a <;> fin_cases b <;> simp
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  simp

theorem card_equiv {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree) :
    Nat.card (T.edgeSet ≃ Fin m) = m.factorial := by
  have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 hT).2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have h2 : Fintype.card T.edgeSet = Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq h2), h2, Fintype.card_fin]

theorem path2_sums (σ : path2.edgeSet ≃ Fin 2) :
    vertexSum path2 σ 1 = 3 ∧
      (vertexSum path2 σ 0 = 1 ∧ vertexSum path2 σ 2 = 2 ∨
        vertexSum path2 σ 0 = 2 ∧ vertexSum path2 σ 2 = 1) := by
  have h01 : path2.Adj 0 1 := (path2_adj _ _).2 (by decide)
  have h12 : path2.Adj 1 2 := (path2_adj _ _).2 (by decide)
  have h02 : edgeLabel path2 σ 0 2 = 0 := dite_eq_right fun h => absurd ((path2_adj _ _).1 h) (by decide)
  have h0 : ∀ a, edgeLabel path2 σ a a = 0 := fun a => dite_eq_right (SimpleGraph.irrefl _)
  have h1 := edgeLabel_pos σ h01
  have h2 := edgeLabel_pos σ h12
  have h3 := edgeLabel_le path2 σ 0 1
  have h4 := edgeLabel_le path2 σ 1 2
  have h5 := edgeLabel_ne σ h01 h12 (by decide)
  have hs : ∀ v, vertexSum path2 σ v =
      edgeLabel path2 σ v 0 + edgeLabel path2 σ v 1 + edgeLabel path2 σ v 2 := fun v =>
    (vertexSum_eq path2 σ v).trans (Fin.sum_univ_three _)
  rw [hs, hs, hs, h0, h0, h0, h02, edgeLabel_comm path2 σ 1 0, edgeLabel_comm path2 σ 2 0,
    edgeLabel_comm path2 σ 2 1, h02]
  omega

theorem injective_path2 (σ : path2.edgeSet ≃ Fin 2) : Function.Injective (vertexSum path2 σ) := by
  obtain ⟨h1, h2⟩ := path2_sums σ
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega

theorem antimagicCount_path2 : antimagicCount path2 = 2 := by
  rw [antimagicCount, Nat.card_congr (Equiv.subtypeUnivEquiv injective_path2), card_equiv path2_isTree]
  rfl

/-! ## The star with three edges -/

theorem spider_adj (m k : ℕ) (a b : Fin (m + 1)) :
    (spider m k).Adj a b ↔ a ≠ b ∧
      ((((a : ℕ) = 0 ∧ 1 ≤ (b : ℕ) ∧ (b : ℕ) ≤ m - k) ∨
        (1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ k ∧ (b : ℕ) = m - k + a)) ∨
      (((b : ℕ) = 0 ∧ 1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ m - k) ∨
        (1 ≤ (b : ℕ) ∧ (b : ℕ) ≤ k ∧ (a : ℕ) = m - k + b))) :=
  SimpleGraph.fromRel_adj _ _ _

end AntimagicTrees

/-! ## Degrees in small trees

Without classical decidability, so that `decide` can count. -/

namespace AntimagicTrees

theorem degree_eq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (v : Fin n)
    [Fintype (T.neighborSet v)] : T.degree v = (Finset.univ.filter fun w => T.Adj v w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

theorem numDegree_eq {m : ℕ} (T : SimpleGraph (Fin (m + 1))) [DecidableRel T.Adj] (d : ℕ) :
    numDegree T d =
      (Finset.univ.filter fun v => (Finset.univ.filter fun w => T.Adj v w).card = d).card := by
  rw [numDegree]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_eq]

theorem numBranch_eq {m : ℕ} (T : SimpleGraph (Fin (m + 1))) [DecidableRel T.Adj] :
    numBranch T =
      (Finset.univ.filter fun v => 3 ≤ (Finset.univ.filter fun w => T.Adj v w).card).card := by
  rw [numBranch]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_eq]

local instance decidablePath2 : DecidableRel path2.Adj := fun a b => decidable_of_iff _ (path2_adj a b).symm

local instance decidableSpider (m k : ℕ) : DecidableRel (spider m k).Adj := fun a b =>
  decidable_of_iff _ (spider_adj m k a b).symm

theorem numDegree_path2 : numDegree path2 1 = 2 ∧ numDegree path2 2 = 1 ∧ numBranch path2 = 0 := by
  rw [numDegree_eq, numDegree_eq, numBranch_eq]
  decide

theorem numDegree_star3 :
    numDegree (spider 3 0) 1 = 3 ∧ numDegree (spider 3 0) 2 = 0 ∧ numBranch (spider 3 0) = 1 := by
  rw [numDegree_eq, numDegree_eq, numBranch_eq]
  decide

end AntimagicTrees
