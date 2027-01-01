/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SmallTrees
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Rooted trees

A tree is rooted at a vertex. Every other vertex `v` then has a parent, and the edge from `v` to its parent is
written as the coordinate `v`. So a labeling of the edges becomes a bijection from the vertices other than
the root onto `Fin m`, and the vertex sum at `v` is the label of the coordinate `v` plus the labels of the
coordinates whose parent is `v`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ}

/-- A root, a parent map and a depth function that describe the tree `T`. The parent of the root has no
meaning. -/
structure Rooting (T : SimpleGraph (Fin (m + 1))) where
  /-- The root. -/
  root : Fin (m + 1)
  /-- The parent of a vertex other than the root. -/
  par : Fin (m + 1) → Fin (m + 1)
  /-- The distance from the root, up to a constant that is the same for all vertices. -/
  depth : Fin (m + 1) → ℕ
  /-- The parent is one step closer to the root. -/
  depth_par : ∀ v, v ≠ root → depth v = depth (par v) + 1
  /-- The edges are the pairs of a vertex and its parent. -/
  adj_iff : ∀ a b, T.Adj a b ↔ (a ≠ root ∧ par a = b) ∨ (b ≠ root ∧ par b = a)

/-- Every tree can be rooted at every vertex. -/
theorem exists_rooting {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree) (r : Fin (m + 1)) :
    ∃ R : Rooting T, R.root = r := by
  have h1 : ∀ v, v ≠ r → ∃ w, T.Adj v w ∧ T.dist r v = T.dist r w + 1 := by
    intro v hv
    obtain ⟨p, hp, hlen⟩ := (hT.connected v r).exists_path_of_dist
    cases p with
    | nil => exact absurd rfl hv
    | @cons _ w _ hadj q =>
      refine ⟨w, hadj, ?_⟩
      have h2 : T.dist w r ≤ q.length := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hlen
      have h3 := hT.dist_eq_dist_add_one_of_adj r hadj
      rw [SimpleGraph.dist_comm (u := r) (v := v), SimpleGraph.dist_comm (u := r) (v := w)] at h3 ⊢
      omega
  have h2 : ∀ v w w', T.Adj v w → T.dist r v = T.dist r w + 1 → T.Adj v w' →
      T.dist r v = T.dist r w' + 1 → w = w' := by
    intro v w w' hw hdw hw' hdw'
    obtain ⟨p, hp, hlp⟩ := (hT.connected w r).exists_path_of_dist
    obtain ⟨q, hq, hlq⟩ := (hT.connected w' r).exists_path_of_dist
    have hnot : ∀ u (p : T.Walk u r), p.length = T.dist u r → T.dist r v = T.dist r u + 1 →
        v ∉ p.support := by
      intro u p hl hd hmem
      obtain ⟨p1, p2, hpp⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.1 hmem
      have h3 : p.length = p1.length + p2.length := by rw [hpp, SimpleGraph.Walk.length_append]
      have h4 : T.dist v r ≤ p2.length := SimpleGraph.dist_le p2
      rw [SimpleGraph.dist_comm (u := r) (v := v), SimpleGraph.dist_comm (u := r) (v := u)] at hd
      omega
    have h5 : (SimpleGraph.Walk.cons hw p).IsPath := hp.cons (hnot w p hlp hdw)
    have h6 : (SimpleGraph.Walk.cons hw' q).IsPath := hq.cons (hnot w' q hlq hdw')
    have h7 := (hT.existsUnique_path v r).unique h5 h6
    simp only [SimpleGraph.Walk.cons.injEq] at h7
    exact h7.1
  choose! p hp using h1
  refine ⟨⟨r, p, T.dist r, fun v hv => (hp v hv).2, fun a b => ⟨fun h => ?_, ?_⟩⟩, rfl⟩
  · rcases hT.dist_eq_dist_add_one_of_adj r h with hd | hd
    · have ha : a ≠ r := by rintro rfl; rw [SimpleGraph.dist_self] at hd; omega
      exact Or.inl ⟨ha, h2 a _ _ (hp a ha).1 (hp a ha).2 h hd⟩
    · have hb : b ≠ r := by rintro rfl; rw [SimpleGraph.dist_self] at hd; omega
      exact Or.inr ⟨hb, h2 b _ _ (hp b hb).1 (hp b hb).2 h.symm hd⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact (hp a h).1
    · exact (hp b h).1.symm

namespace Rooting

variable {T : SimpleGraph (Fin (m + 1))} (R : Rooting T)

/-- The coordinates: the vertices other than the root. The coordinate `v` stands for the edge from `v` to its
parent. -/
abbrev Coord : Type := {v : Fin (m + 1) // v ≠ R.root}

theorem card_coord : Fintype.card R.Coord = m := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rfl

theorem adj_par {v : Fin (m + 1)} (hv : v ≠ R.root) : T.Adj v (R.par v) :=
  (R.adj_iff _ _).2 (Or.inl ⟨hv, rfl⟩)

theorem par_ne {v : Fin (m + 1)} (hv : v ≠ R.root) : R.par v ≠ v := fun h => by
  have := R.depth_par v hv
  rw [h] at this
  omega

/-- The coordinates correspond to the edges. -/
def edgeEquiv : R.Coord ≃ T.edgeSet :=
  Equiv.ofBijective (fun v => ⟨s(v.1, R.par v.1), R.adj_par v.2⟩) <| by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have h1 : s(a, R.par a) = s(b, R.par b) := Subtype.ext_iff.1 h
      rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨h2, h3⟩
      · exact Subtype.ext h2
      · have h4 := R.depth_par a ha
        have h5 := R.depth_par b hb
        rw [h3] at h4
        rw [← h2] at h5
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases (R.adj_iff a b).1 he with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact ⟨⟨a, h⟩, rfl⟩
        · exact ⟨⟨b, h⟩, Subtype.ext Sym2.eq_swap⟩

include R in
/-- A graph with a rooting is a tree. -/
theorem isTree : T.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨?_, ?_⟩
  · have h1 : ∀ n v, R.depth v = n → T.Reachable v R.root := by
      intro n
      induction n with
      | zero =>
        intro v hv
        by_cases h : v = R.root
        · rw [h]
        · have := R.depth_par v h
          omega
      | succ n ih =>
        intro v hv
        by_cases h : v = R.root
        · rw [h]
        · have h2 := R.depth_par v h
          exact (R.adj_par h).reachable.trans (ih _ (by omega))
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    exact SimpleGraph.Connected.mk fun a b => (h1 _ a rfl).trans (h1 _ b rfl).symm
  · rw [← Nat.card_congr R.edgeEquiv, Nat.card_eq_fintype_card, R.card_coord, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- The value of a function on the coordinates, extended by zero to the root. -/
def ext (x : R.Coord → ℕ) (v : Fin (m + 1)) : ℕ := if h : v ≠ R.root then x ⟨v, h⟩ else 0

theorem ext_coe (x : R.Coord → ℕ) (v : R.Coord) : R.ext x v = x v := dite_eq_left v.2

theorem ext_root (x : R.Coord → ℕ) : R.ext x R.root = 0 := dite_eq_right (by simp)

/-- The coordinates whose parent is `v`: the edges from `v` to its children. -/
def children (v : Fin (m + 1)) : Finset R.Coord := Finset.univ.filter fun c => R.par c.1 = v

/-- The coordinates of the edges at `v`. -/
def star (v : Fin (m + 1)) : Finset R.Coord := Finset.univ.filter fun c => c.1 = v ∨ R.par c.1 = v

/-- The vertex sum of a function on the coordinates. -/
def vsum (x : R.Coord → ℕ) (v : Fin (m + 1)) : ℕ := ∑ c ∈ R.star v, x c

theorem mem_star {v : Fin (m + 1)} {c : R.Coord} : c ∈ R.star v ↔ c.1 = v ∨ R.par c.1 = v := by
  simp [star]

theorem mem_children {v : Fin (m + 1)} {c : R.Coord} : c ∈ R.children v ↔ R.par c.1 = v := by
  simp [children]

theorem star_eq (v : R.Coord) : R.star v = insert v (R.children v) := by
  ext c
  rw [mem_star, Finset.mem_insert, mem_children, Subtype.ext_iff]

theorem star_root : R.star R.root = R.children R.root := by
  ext c
  rw [mem_star, mem_children]
  exact ⟨fun h => h.resolve_left c.2, Or.inr⟩

theorem self_notMem_children (v : R.Coord) : v ∉ R.children v := fun h =>
  R.par_ne v.2 (R.mem_children.1 h)

theorem vsum_coe (x : R.Coord → ℕ) (v : R.Coord) : R.vsum x v = x v + ∑ c ∈ R.children v, x c := by
  rw [vsum, star_eq, Finset.sum_insert (R.self_notMem_children v)]

theorem vsum_root (x : R.Coord → ℕ) : R.vsum x R.root = ∑ c ∈ R.children R.root, x c := by
  rw [vsum, star_root]

theorem mem_edge_iff (v : Fin (m + 1)) (c : R.Coord) :
    v ∈ ((R.edgeEquiv c : T.edgeSet) : Sym2 (Fin (m + 1))) ↔ c ∈ R.star v := by
  rw [mem_star]
  change v ∈ s(c.1, R.par c.1) ↔ _
  rw [Sym2.mem_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

theorem vertexSum_eq_vsum (σ : T.edgeSet ≃ Fin m) (v : Fin (m + 1)) :
    vertexSum T σ v = R.vsum (fun c => ((R.edgeEquiv.trans σ) c : ℕ) + 1) v := by
  rw [vertexSum, vsum, star, Finset.sum_filter, ← R.edgeEquiv.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : c.1 = v ∨ R.par c.1 = v
  · rw [ite_eq_left ((R.mem_edge_iff v c).2 (R.mem_star.2 h)), ite_eq_left h]
    rfl
  · rw [ite_eq_right fun h' => h (R.mem_star.1 ((R.mem_edge_iff v c).1 h')), ite_eq_right h]

/-- The indexed sums `s(v) + a` are distinct and avoid `Z`, for a function on the coordinates. -/
def Good (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (x : R.Coord → ℕ) : Prop :=
  (∀ v w, ∀ a ∈ F v, ∀ b ∈ F w, R.vsum x v + a = R.vsum x w + b → v = w ∧ a = b) ∧
    ∀ v, ∀ a ∈ F v, R.vsum x v + a ∉ Z

/-- The label of a coordinate, a number in `1, ..., m`. -/
def lab (L : R.Coord ≃ Fin m) (c : R.Coord) : ℕ := (L c : ℕ) + 1

/-- The number `N` counted over the bijections from the coordinates onto the labels. -/
theorem goodCount_eq (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) :
    goodCount T F Z = Nat.card {L : R.Coord ≃ Fin m // R.Good F Z (R.lab L)} := by
  refine Nat.card_congr ((R.edgeEquiv.symm.equivCongr (Equiv.refl _)).subtypeEquiv fun σ => ?_)
  have h : ∀ v, vertexSum T σ v =
      R.vsum (R.lab ((R.edgeEquiv.symm.equivCongr (Equiv.refl _)) σ)) v := fun v =>
    R.vertexSum_eq_vsum σ v
  simp only [IsGood, Good, h]

theorem antimagicCount_eq :
    antimagicCount T = Nat.card {L : R.Coord ≃ Fin m // Function.Injective (R.vsum (R.lab L))} := by
  refine Nat.card_congr ((R.edgeEquiv.symm.equivCongr (Equiv.refl _)).subtypeEquiv fun σ => ?_)
  have h : vertexSum T σ = R.vsum (R.lab ((R.edgeEquiv.symm.equivCongr (Equiv.refl _)) σ)) :=
    funext fun v => R.vertexSum_eq_vsum σ v
  rw [h]

theorem degree_eq_card_star (v : Fin (m + 1)) : T.degree v = (R.star v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun c _ => if c.1 = v then R.par c.1 else c.1) (fun c hc => ?_)
    (fun c hc c' hc' h => ?_) fun w hw => ?_
  · rw [SimpleGraph.mem_neighborFinset, R.adj_iff]
    split_ifs with h
    · subst h; exact Or.inl ⟨c.2, rfl⟩
    · exact Or.inr ⟨c.2, (R.mem_star.1 hc).resolve_left h⟩
  · rw [mem_star] at hc hc'
    have hd := R.depth_par c.1 c.2
    have hd' := R.depth_par c'.1 c'.2
    split_ifs at h with h1 h2 h2
    · exact Subtype.ext (h1.trans h2.symm)
    · rw [hc'.resolve_left h2] at hd'
      rw [h, h1] at hd
      omega
    · rw [hc.resolve_left h1] at hd
      rw [← h, h2] at hd'
      omega
    · exact Subtype.ext h
  · rw [SimpleGraph.mem_neighborFinset, R.adj_iff] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨v, h1⟩, R.mem_star.2 (Or.inl rfl), by simp [h2]⟩
    · refine ⟨⟨w, h1⟩, R.mem_star.2 (Or.inr h2), ite_eq_right ?_⟩
      rintro h3
      exact R.par_ne h1 (h2.trans h3.symm)

end Rooting

end AntimagicTrees
