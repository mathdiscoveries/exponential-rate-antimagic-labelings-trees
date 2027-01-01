/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Pieces
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Peel
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedMain

/-!
# The typed model of a tree

The typed model of Section 5 of the written proof for a tree that is cut into pieces. The places are the edges, the
rows are the pieces, and the forms of a piece are its labels, the sums at its retained vertices, and for every
donor `d` the sums without the label of `d` at the ends of `d` that are not leaves. A sum over a single edge counts as
the label of this edge. The labels at the edges in `EA` have type `A`, all other labels have type `H` or `U`, and the
sums over two or more edges have type `U`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

/-- The data of the cut: the retained vertices `S`, the piece `pc` of an edge, the donors `Dn`, the lower edge `ch v`
at a vertex of degree two, and the edges `EA` whose labels have type `A`. -/
structure Cut (R : Rooting T) where
  /-- The retained vertices. -/
  S : Finset R.Coord
  /-- The piece of an edge, named by one of its edges. -/
  pc : R.Coord → R.Coord
  /-- The donors. -/
  Dn : Finset R.Coord
  /-- The lower edge at a vertex of degree two. -/
  ch : R.Coord → R.Coord
  /-- The edges whose labels have type `A`. -/
  EA : Finset R.Coord

variable {R : Rooting T}

/-- The properties of the cut. A retained vertex has between two and `K` edges, all of them in one piece, a piece has
at most `r₀` edges, and the ends of a donor are retained or leaves. -/
structure Cut.Ok (G : R.Cut) (K r₀ : ℕ) : Prop where
  star_pc : ∀ v ∈ G.S, ∀ c ∈ R.star v.1, G.pc c = G.pc v
  card_ne : ∀ v ∈ G.S, (R.star v.1).card ≠ 1
  card_le : ∀ v ∈ G.S, (R.star v.1).card ≤ K
  fibre : ∀ q, (Finset.univ.filter fun i => G.pc i = q).card ≤ r₀
  ch_par : ∀ v ∈ G.S, (R.star v.1).card = 2 → R.par (G.ch v).1 = v.1
  dn_end : ∀ d ∈ G.Dn, ∀ w, d ∈ R.star w → (R.star w).card ≠ 1 → ∃ v ∈ G.S, v.1 = w
  par_inj : ∀ d ∈ G.Dn, ∀ d' ∈ G.Dn, R.par d.1 = R.par d'.1 → d = d'

namespace Cut

variable (G : R.Cut)

/-- The pieces. -/
abbrev Row : Type := {q // q ∈ Finset.univ.image G.pc}

/-- The piece of an edge. -/
def rowOf (c : R.Coord) : G.Row := ⟨G.pc c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩

/-- The ends of `d` that are not leaves. -/
def inner (d : R.Coord) : Finset (Fin (m + 1)) :=
  ({d.1, R.par d.1} : Finset (Fin (m + 1))).filter fun w => (R.star w).card ≠ 1

/-- The sums at the ends of a donor without its label. -/
def rests (d : R.Coord) : Finset (Finset R.Coord) := (inner d).image fun w => (R.star w).erase d

/-- The supports of the forms of a piece. -/
def sets (q : R.Coord) : Finset (Finset R.Coord) :=
  (Finset.univ.filter fun c => G.pc c = q).image (fun c => {c}) ∪
    ((G.S.filter fun v => G.pc v = q).image (fun v => R.star v.1) ∪
      (G.Dn.filter fun d => G.pc d = q).biUnion rests)

/-- The distribution of the types. -/
def prob (α ξ : ℝ) (k : ℕ) (t : Ty) : ℝ :=
  Ty.casesOn t (if 1 ≤ k ∧ k ≤ m then α else 0) ((1 - if 1 ≤ k ∧ k ≤ m then α else 0) * ξ)
    ((1 - if 1 ≤ k ∧ k ≤ m then α else 0) * (1 - ξ))

/-- The typed model. A test is a label `z + 1` with a list of at most `2 B` offsets, where the offset `0` is
ignored. -/
def model (g : Fin m → Fin m → ℝ) (α ξ : ℝ) (N B : ℕ) :
    TModel R.Coord G.Row {d // d ∈ G.Dn} (Fin m × (Fin (2 * B) → Fin (N + 1))) m where
  row := G.rowOf
  forms q := (G.sets q.1).image fun s => (s, 0)
  lab p := decide (p.1.card = 1)
  acc p t := if p.1.card = 1 then (if p.1 ⊆ G.EA then t = Ty.A else t ≠ Ty.A) else t = Ty.U
  pr := prob (m := m) α ξ
  Φ q X := ∏ v ∈ G.S.filter fun v => (R.star v.1).card = 2 ∧ G.pc v = q.1, R.fac G.ch g v X
  dq d := G.rowOf d.1
  ext j d := (rests d.1).image (fun s => (s, (j.1 : ℕ) + 1)) ∪
    (Finset.univ.image fun i => (({d.1} : Finset R.Coord), ((j.2 i : Fin (N + 1)) : ℕ))).filter fun p => p.2 ≠ 0
  acc' d p t := (if p.1.card = 1 then (if p.1 ⊆ G.EA then t = Ty.A else t ≠ Ty.A) else t = Ty.U) ∧
    (p.1 = {d.1} → t ≠ Ty.U)

variable {G} {K r₀ : ℕ}

theorem mem_inner {d : R.Coord} {w : Fin (m + 1)} : w ∈ inner d ↔ d ∈ R.star w ∧ (R.star w).card ≠ 1 := by
  rw [inner, Finset.mem_filter, ← mem_star_iff]

theorem mem_rests {d : R.Coord} {s : Finset R.Coord} :
    s ∈ rests d ↔ ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ (R.star w).erase d = s := by
  simp only [rests, Finset.mem_image, mem_inner, and_assoc]

theorem mem_sets {q : R.Coord} {s : Finset R.Coord} : s ∈ G.sets q ↔ (∃ c, G.pc c = q ∧ {c} = s) ∨
    (∃ v ∈ G.S, G.pc v = q ∧ R.star v.1 = s) ∨ ∃ d ∈ G.Dn, G.pc d = q ∧ s ∈ rests d := by
  simp only [sets, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, and_assoc]

theorem rests_nonempty {d : R.Coord} {s : Finset R.Coord} (hs : s ∈ rests d) : s.Nonempty := by
  obtain ⟨w, h1, h2, rfl⟩ := mem_rests.1 hs
  rw [← Finset.card_pos, Finset.card_erase_of_mem h1]
  have := Finset.card_pos.2 ⟨d, h1⟩
  omega

theorem notMem_rests {d : R.Coord} {s : Finset R.Coord} (hs : s ∈ rests d) : d ∉ s := by
  obtain ⟨w, h1, h2, rfl⟩ := mem_rests.1 hs
  exact Finset.notMem_erase _ _

theorem card_rests (d : R.Coord) : (rests d).card ≤ 2 :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans Finset.card_le_two)

variable (h : G.Ok K r₀)
include h

/-- All edges at an end of a donor lie in its piece. -/
theorem Ok.pc_end {d : R.Coord} (hd : d ∈ G.Dn) {w : Fin (m + 1)} (hw : d ∈ R.star w) (hw1 : (R.star w).card ≠ 1)
    {c : R.Coord} (hc : c ∈ R.star w) : G.pc c = G.pc d := by
  obtain ⟨v, hv, rfl⟩ := h.dn_end d hd w hw hw1
  rw [h.star_pc v hv c hc, h.star_pc v hv d hw]

theorem Ok.sets_nonempty {q : R.Coord} {s : Finset R.Coord} (hs : s ∈ G.sets q) : s.Nonempty := by
  rcases mem_sets.1 hs with ⟨c, -, rfl⟩ | ⟨v, -, -, rfl⟩ | ⟨d, -, -, h1⟩
  · exact Finset.singleton_nonempty c
  · exact ⟨v, mem_star_self v⟩
  · exact rests_nonempty h1

theorem Ok.sets_sub {q : R.Coord} {s : Finset R.Coord} (hs : s ∈ G.sets q) {c : R.Coord} (hc : c ∈ s) :
    G.pc c = q := by
  rcases mem_sets.1 hs with ⟨c', h1, rfl⟩ | ⟨v, hv, h1, rfl⟩ | ⟨d, hd, h1, h2⟩
  · rw [Finset.mem_singleton.1 hc]; exact h1
  · rw [h.star_pc v hv c hc, h1]
  · obtain ⟨w, h3, h4, rfl⟩ := mem_rests.1 h2
    rw [h.pc_end hd h3 h4 (Finset.mem_of_mem_erase hc), h1]

theorem Ok.card_set_le (hK : 1 ≤ K) {q : R.Coord} {s : Finset R.Coord} (hs : s ∈ G.sets q) : s.card ≤ K := by
  rcases mem_sets.1 hs with ⟨c', h1, rfl⟩ | ⟨v, hv, h1, rfl⟩ | ⟨d, hd, h1, h2⟩
  · rw [Finset.card_singleton]; exact hK
  · exact h.card_le v hv
  · obtain ⟨w, h3, h4, rfl⟩ := mem_rests.1 h2
    obtain ⟨v, hv, rfl⟩ := h.dn_end d hd w h3 h4
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (h.card_le v hv)

theorem Ok.card_sets_le (q : R.Coord) : (G.sets q).card ≤ 4 * r₀ := by
  have h1 := h.fibre q
  have h2 : (G.S.filter fun v => G.pc v = q).card ≤ r₀ :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans h1
  have h3 : (G.Dn.filter fun v => G.pc v = q).card ≤ r₀ :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans h1
  have h4 : ((G.Dn.filter fun d => G.pc d = q).biUnion rests).card ≤ r₀ * 2 :=
    (Finset.card_biUnion_le_card_mul _ _ 2 fun d _ => card_rests d).trans (Nat.mul_le_mul_right _ h3)
  refine (Finset.card_union_le _ _).trans ?_
  have h5 := Finset.card_union_le ((G.S.filter fun v => G.pc v = q).image fun v => R.star v.1)
    ((G.Dn.filter fun d => G.pc d = q).biUnion rests)
  have h6 := Finset.card_image_le (s := Finset.univ.filter fun c => G.pc c = q) (f := fun c => ({c} : Finset R.Coord))
  have h7 := Finset.card_image_le (s := G.S.filter fun v => G.pc v = q) (f := fun v => R.star v.1)
  omega

end Cut

end Rooting

end AntimagicTrees
