/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Switch
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Trees with few vertices other than leaves: one step

If almost all vertices are leaves, no random process is needed. A vertex `v` is settled by exchanges with leaves.
The edge `e` from `v` to its parent takes the label of a leaf `g`. A second leaf `g'` at the same
vertex `j` as `g` exchanges its label with a leaf `h` at a vertex `k`. If `j` and `k` are different, the new sum at
`j` depends on `h` and the new sum at `k` depends on `g'`. If `j = k`, the second exchange changes no sum there, and
the new sum depends on `g` but not on `h`. `StarPairs.lean` bounds the number of the pairs `(g, h)` for which some
new sum is not a new value.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- If each of the conditions `P i`, `i ∈ I`, holds for at most `q` elements, then at most `|I| q` elements
satisfy one of them. -/
theorem card_ex_le {α ι : Type*} (A : Finset α) (I : Finset ι) (P : ι → α → Prop) (q : ℕ)
    [∀ i, DecidablePred (P i)] [DecidablePred fun a => ∃ i ∈ I, P i a]
    (h : ∀ i ∈ I, (A.filter (P i)).card ≤ q) : (A.filter fun a => ∃ i ∈ I, P i a).card ≤ I.card * q := by
  refine (Finset.card_le_card (t := I.biUnion fun i => A.filter (P i)) fun a ha => ?_).trans
    (Finset.card_biUnion_le_card_mul _ _ _ h)
  obtain ⟨h1, i, hi, h2⟩ := Finset.mem_filter.1 ha
  exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨h1, h2⟩⟩

theorem card_ex_two_le {α ι κ : Type*} (A : Finset α) (I : Finset ι) (J : ι → Finset κ) (P : ι → κ → α → Prop)
    (q : ℕ) [DecidablePred fun a => ∃ i ∈ I, ∃ j ∈ J i, P i j a] (hJ : ∀ i ∈ I, (J i).card ≤ q) (h : ∀ i ∈ I, ∀ j ∈ J i, ∀ a ∈ A, ∀ a' ∈ A, P i j a → P i j a' → a = a') :
    (A.filter fun a => ∃ i ∈ I, ∃ j ∈ J i, P i j a).card ≤ I.card * q := by
  refine card_ex_le A I (fun i a => ∃ j ∈ J i, P i j a) q fun i hi => ?_
  refine le_trans (card_ex_le A (J i) (P i) 1 fun j hj => ?_) (by rw [mul_one]; exact hJ i hi)
  refine Finset.card_le_one.2 fun a ha a' ha' => ?_
  simp only [Finset.mem_filter] at ha ha'
  exact h i hi j hj a ha.1 a' ha'.1 ha.2 ha'.2

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable {R : Rooting T}

/-- The change of the vertex sums under an exchange, in all cases. -/
theorem sm_swp_int (a b : R.Coord) (L : R.Coord ≃ Fin m) (u : Fin (m + 1)) :
    (R.sm (R.swp a b L) u : ℤ) = R.sm L u + ((if a ∈ R.star u then 1 else 0) - (if b ∈ R.star u then 1 else 0)) *
      ((R.lab L b : ℤ) - R.lab L a) := by
  by_cases ha : a ∈ R.star u <;> by_cases hb : b ∈ R.star u
  · have h1 : R.sm (R.swp a b L) u = R.sm L u := by
      refine Finset.sum_equiv (Equiv.swap a b) (fun c => ?_) fun c _ => by simp [lab, swp]
      by_cases h2 : c = a
      · subst h2; simp [ha, hb]
      · by_cases h3 : c = b
        · subst h3; simp [ha, hb]
        · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
    rw [h1]; simp [ha, hb]
  · rw [sm_swp_left ha hb, sm_eq ha]; simp [ha, hb]
  · rw [sm_swp_right hb ha, sm_eq hb]; simp [ha, hb]
  · rw [sm_swp_of_notMem ha hb]; simp [ha, hb]

/-- The vertices `V` that have to be settled, a set `W` of edges that keep labels above `m / 2`, with two edges at
every vertex other than a leaf, and a map `nxt` that sends a leaf to another leaf at the same vertex. -/
structure StarData (R : Rooting T) (B : ℕ) (F : Fin (m + 1) → Finset ℕ) (W : Finset R.Coord)
    (V : Finset (Fin (m + 1))) (nxt : R.Coord → R.Coord) (A : Finset R.Coord) : Prop where
  one_le_B : 1 ≤ B
  card_le : ∀ v, (F v).card ≤ B
  mem_V : ∀ v, v ∈ V ↔ (R.star v).card ≠ 1 ∨ F v ≠ {0}
  root_notMem : R.root ∉ V
  big : ∀ v, (R.star v).card ≠ 1 → ∃ c ∈ W, ∃ c' ∈ W, c ≠ c' ∧ c ∈ R.star v ∧ c' ∈ R.star v
  free : ∀ g ∈ A, g.1 ∉ V ∧ g ∉ W ∧ (nxt g).1 ∉ V ∧ nxt g ∉ W ∧ nxt g ≠ g ∧ R.par (nxt g).1 = R.par g.1
  nxt_inj : ∀ g ∈ A, ∀ g' ∈ A, nxt g = nxt g' → g = g'

/-- The labelings in which the edges in `W` have labels above `m / 2` and the shifted sums at the vertices in `D`
are different and avoid `Z`. -/
def Settled (R : Rooting T) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (W : Finset R.Coord)
    (D : Finset (Fin (m + 1))) : Finset (R.Coord ≃ Fin m) :=
  Finset.univ.filter fun L => (∀ c ∈ W, m < 2 * R.lab L c) ∧
    (∀ u ∈ D, ∀ u' ∈ D, ∀ a ∈ F u, ∀ b ∈ F u', R.sm L u + a = R.sm L u' + b → u = u' ∧ a = b) ∧
    ∀ u ∈ D, ∀ a ∈ F u, R.sm L u + a ∉ Z

variable {B : ℕ} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {W : Finset R.Coord} {V D : Finset (Fin (m + 1))}
  {nxt : R.Coord → R.Coord} {A : Finset R.Coord}

/-- All values that occur at the vertices in `V`, and the forbidden values. -/
def oldVals (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (V : Finset (Fin (m + 1))) (L : R.Coord ≃ Fin m) : Finset ℤ :=
  (V.biUnion fun u => (F u).image fun a => ((R.sm L u + a : ℕ) : ℤ)) ∪ Z.image fun z : ℕ => (z : ℤ)

theorem card_oldVals_le (h : R.StarData B F W V nxt A) (L : R.Coord ≃ Fin m) :
    (oldVals F Z V L).card ≤ B * (V.card + Z.card) := by
  have hB := h.one_le_B
  refine (Finset.card_union_le _ _).trans ?_
  rw [mul_add, mul_comm B V.card]
  refine Nat.add_le_add (Finset.card_biUnion_le_card_mul _ _ _ fun u _ => Finset.card_image_le.trans (h.card_le u))
    (Finset.card_image_le.trans (Nat.le_mul_of_pos_left _ (by omega)))

/-- The new sum at `u` in terms of the labels `x`, `y`, `z`, `w` of `g`, `g'`, `e`, `h`. -/
def newSum (L : R.Coord ≃ Fin m) (nxt : R.Coord → R.Coord) (e g h : R.Coord) (u : Fin (m + 1)) : ℤ :=
  R.sm L u + ((if u = e.1 then 1 else 0) - (if u = R.par g.1 then 1 else 0)) * ((R.lab L g : ℤ) - R.lab L e) +
    ((if u = R.par g.1 then 1 else 0) - (if u = R.par h.1 then 1 else 0)) * ((R.lab L h : ℤ) - R.lab L (nxt g))

/-- The labeling after both exchanges. -/
def swp2 (L : R.Coord ≃ Fin m) (nxt : R.Coord → R.Coord) (e g h : R.Coord) : R.Coord ≃ Fin m :=
  R.swp (nxt g) h (R.swp e g L)

theorem mem_star_leaf {c : R.Coord} (hc : c.1 ∉ V) {u : Fin (m + 1)} (hu : u ∈ V) :
    c ∈ R.star u ↔ u = R.par c.1 := by
  rw [R.mem_star]
  constructor
  · rintro (h | h)
    · exact absurd (h ▸ hu) hc
    · exact h.symm
  · exact fun h => Or.inr h.symm

theorem sm_swp2 (hs : R.StarData B F W V nxt A) (L : R.Coord ≃ Fin m) {e g h : R.Coord} (he : e.1 ∈ V) (hg : g ∈ A)
    (hh : h.1 ∉ V) {u : Fin (m + 1)} (hu : u ∈ V) (hue : u ≠ R.par e.1) :
    (R.sm (swp2 L nxt e g h) u : ℤ) = newSum L nxt e g h u := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs.free g hg
  have h1 : nxt g ≠ e := fun h' => g3 (h' ▸ he)
  have h2 : h ≠ e := fun h' => hh (h' ▸ he)
  have h3 : e ∈ R.star u ↔ u = e.1 := by
    rw [R.mem_star]
    exact ⟨fun h' => h'.elim Eq.symm fun h' => absurd h'.symm hue, fun h' => Or.inl h'.symm⟩
  rw [swp2, sm_swp_int, sm_swp_int, newSum]
  simp only [h3, mem_star_leaf g1 hu, mem_star_leaf g3 hu, mem_star_leaf hh hu, g6]
  rw [lab_swp_of_ne h1 g5]
  by_cases h4 : h = g
  · subst h4
    simp
  · rw [lab_swp_of_ne h2 h4]

/-- The lower end `v` of `e`, the parent `j` of `g` and the parent `k` of `h`. Among the vertices in `V` other than the
parent of `e`, only these can get a new sum. -/
def touched (e g h : R.Coord) : Finset (Fin (m + 1)) := {e.1, R.par g.1, R.par h.1}

/-- If the new sums at the three vertices `v`, `j`, `k` are new and different, then `v` is settled. -/
theorem swp2_mem (hs : R.StarData B F W V nxt A) {L : R.Coord ≃ Fin m} (hL : L ∈ R.Settled F Z W D) (hD : D ⊆ V)
    {e g h : R.Coord} (he : e.1 ∈ V) (heD : R.par e.1 ∉ D) (hg : g ∈ A) (hgx : m < 2 * R.lab L g)
    (hh : h.1 ∉ V) (hhW : h ∉ W)
    (n1 : ∀ u ∈ touched e g h, ∀ a ∈ F u, newSum L nxt e g h u + a ∉ oldVals F Z V L)
    (n2 : ∀ u ∈ touched e g h, ∀ u' ∈ touched e g h, u ≠ u' → ∀ a ∈ F u, ∀ b ∈ F u',
      newSum L nxt e g h u + a ≠ newSum L nxt e g h u' + b) :
    swp2 L nxt e g h ∈ R.Settled F Z W (insert e.1 D) := by
  obtain ⟨-, l1, l2, l3⟩ := Finset.mem_filter.1 hL
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs.free g hg
  have hDV : ∀ u ∈ insert e.1 D, u ∈ V := fun u hu => (Finset.mem_insert.1 hu).elim (fun h' => h' ▸ he) fun h' => hD h'
  have hne : ∀ u ∈ insert e.1 D, u ≠ R.par e.1 := by
    intro u hu h'
    rcases Finset.mem_insert.1 hu with h'' | h''
    · exact R.par_ne e.2 (h'.symm.trans h'')
    · exact heD (h' ▸ h'')
  have hsm := fun u hu => sm_swp2 hs L he hg hh (hDV u hu) (hne u hu)
  have key : ∀ u ∈ insert e.1 D, u ∉ touched e g h → u ∈ D ∧ newSum L nxt e g h u = R.sm L u := by
    intro u hu h'
    simp only [touched, Finset.mem_insert, Finset.mem_singleton, not_or] at h'
    refine ⟨(Finset.mem_insert.1 hu).resolve_left h'.1, ?_⟩
    simp [newSum, h'.1, h'.2.1, h'.2.2]
  have old : ∀ u ∈ D, ∀ a ∈ F u, (R.sm L u : ℤ) + a ∈ oldVals F Z V L := by
    intro u hu a ha
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hD hu, Finset.mem_image.2 ⟨a, ha, ?_⟩⟩)
    push_cast; rfl
  have cross : ∀ u ∈ insert e.1 D, ∀ u' ∈ insert e.1 D, u ≠ u' → ∀ a ∈ F u, ∀ b ∈ F u', u ∈ touched e g h →
      newSum L nxt e g h u + a ≠ newSum L nxt e g h u' + b := by
    intro u hu u' hu' huu a ha b hb h1 h'
    by_cases h2 : u' ∈ touched e g h
    · exact n2 u h1 u' h2 huu a ha b hb h'
    · obtain ⟨h3, h4⟩ := key u' hu' h2
      refine n1 u h1 a ha ?_
      rw [h', h4]
      exact old u' h3 b hb
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c hc => ?_, fun u hu u' hu' a ha b hb h' => ?_,
    fun u hu a ha h' => ?_⟩
  · rw [swp2, lab_swp_of_ne (ne_of_mem_of_not_mem hc g4) (ne_of_mem_of_not_mem hc hhW)]
    by_cases h1 : c = e
    · rw [h1, lab_swp_left]; exact hgx
    · rw [lab_swp_of_ne h1 (ne_of_mem_of_not_mem hc g2)]; exact l1 c hc
  · have h1 : newSum L nxt e g h u + a = newSum L nxt e g h u' + b := by
      rw [← hsm u hu, ← hsm u' hu']; exact_mod_cast h'
    by_cases huu : u = u'
    · subst huu
      exact ⟨rfl, by omega⟩
    · exfalso
      by_cases h2 : u ∈ touched e g h
      · exact cross u hu u' hu' huu a ha b hb h2 h1
      · by_cases h3 : u' ∈ touched e g h
        · exact cross u' hu' u hu (Ne.symm huu) b hb a ha h3 h1.symm
        · obtain ⟨h4, h5⟩ := key u hu h2
          obtain ⟨h6, h7⟩ := key u' hu' h3
          rw [h5, h7] at h1
          exact huu (l2 u h4 u' h6 a ha b hb (by exact_mod_cast h1)).1
  · have h1 := hsm u hu
    have h3 : newSum L nxt e g h u + a = ((R.sm (swp2 L nxt e g h) u + a : ℕ) : ℤ) := by rw [← h1]; push_cast; rfl
    by_cases h2 : u ∈ touched e g h
    · refine n1 u h2 a ha ?_
      rw [h3]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h')
    · obtain ⟨h4, h5⟩ := key u hu h2
      rw [h5] at h3
      have h6 : R.sm L u + a = R.sm (swp2 L nxt e g h) u + a := by exact_mod_cast h3
      exact l3 u h4 a ha (h6 ▸ h')

/-- For a fixed `g`, the condition that the pair `(g, h)` fails for a reason that determines `h`. -/
def BadG (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (V : Finset (Fin (m + 1))) (L : R.Coord ≃ Fin m)
    (nxt : R.Coord → R.Coord) (e g h : R.Coord) : Prop :=
  (R.par h.1 ≠ R.par g.1 ∧ ∃ a ∈ F (R.par g.1), ∃ f ∈ oldVals F Z V L, newSum L nxt e g h (R.par g.1) + a = f) ∨
  ((R.par h.1 ≠ R.par g.1 ∧ R.par g.1 ≠ e.1) ∧ ∃ a ∈ F e.1, ∃ b ∈ F (R.par g.1),
    newSum L nxt e g h e.1 + a = newSum L nxt e g h (R.par g.1) + b) ∨
  ((R.par h.1 ≠ R.par g.1 ∧ R.par g.1 ≠ e.1) ∧ ∃ k ∈ V, ∃ q ∈ F e.1 ×ˢ F k, R.par h.1 = k ∧
    newSum L nxt e g h e.1 + q.1 = newSum L nxt e g h k + q.2) ∨
  (R.par h.1 ≠ R.par g.1 ∧ ∃ k ∈ V, ∃ q ∈ F (R.par g.1) ×ˢ F k, R.par h.1 = k ∧
    newSum L nxt e g h (R.par g.1) + q.1 = newSum L nxt e g h k + q.2)

/-- For a fixed `h`, the condition that the pair `(g, h)` fails for a reason that determines `g`. -/
def BadH (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (V : Finset (Fin (m + 1))) (L : R.Coord ≃ Fin m)
    (nxt : R.Coord → R.Coord) (e g h : R.Coord) : Prop :=
  (R.par g.1 ≠ e.1 ∧ ∃ a ∈ F e.1, ∃ f ∈ oldVals F Z V L, newSum L nxt e g h e.1 + a = f) ∨
  (R.par g.1 = R.par h.1 ∧ ∃ a ∈ F (R.par h.1), ∃ f ∈ oldVals F Z V L, newSum L nxt e g h (R.par h.1) + a = f) ∨
  (R.par g.1 ≠ R.par h.1 ∧ ∃ a ∈ F (R.par h.1), ∃ f ∈ oldVals F Z V L, newSum L nxt e g h (R.par h.1) + a = f) ∨
  (R.par g.1 = R.par h.1 ∧ ∃ a ∈ F e.1, ∃ b ∈ F (R.par h.1),
    newSum L nxt e g h e.1 + a = newSum L nxt e g h (R.par h.1) + b)

theorem not_bad (e g h : R.Coord) (L : R.Coord ≃ Fin m) (hkV : R.par h.1 ∈ V) (h1 : ¬ BadG F Z V L nxt e g h)
    (h2 : ¬ BadH F Z V L nxt e g h) :
    (∀ u ∈ touched e g h, ∀ a ∈ F u, newSum L nxt e g h u + a ∉ oldVals F Z V L) ∧
    ∀ u ∈ touched e g h, ∀ u' ∈ touched e g h, u ≠ u' → ∀ a ∈ F u, ∀ b ∈ F u',
      newSum L nxt e g h u + a ≠ newSum L nxt e g h u' + b := by
  rw [BadG, not_or, not_or, not_or] at h1
  rw [BadH, not_or, not_or, not_or] at h2
  obtain ⟨p1, p2, p3, p4⟩ := h1
  obtain ⟨q1, q2, q3, q4⟩ := h2
  have hj : ∀ a ∈ F (R.par g.1), newSum L nxt e g h (R.par g.1) + a ∉ oldVals F Z V L := by
    intro a ha h'
    by_cases hjk : R.par g.1 = R.par h.1
    · rw [hjk] at ha h'
      exact q2 ⟨hjk, a, ha, _, h', rfl⟩
    · exact p1 ⟨Ne.symm hjk, a, ha, _, h', rfl⟩
  have hk : ∀ a ∈ F (R.par h.1), newSum L nxt e g h (R.par h.1) + a ∉ oldVals F Z V L := by
    intro a ha h'
    by_cases hjk : R.par g.1 = R.par h.1
    · exact q2 ⟨hjk, a, ha, _, h', rfl⟩
    · exact q3 ⟨hjk, a, ha, _, h', rfl⟩
  have hv : ∀ a ∈ F e.1, newSum L nxt e g h e.1 + a ∉ oldVals F Z V L := by
    intro a ha h'
    by_cases hjv : R.par g.1 = e.1
    · rw [← hjv] at ha h'
      exact hj a ha h'
    · exact q1 ⟨hjv, a, ha, _, h', rfl⟩
  have hjk : R.par g.1 ≠ R.par h.1 → ∀ a ∈ F (R.par g.1), ∀ b ∈ F (R.par h.1),
      newSum L nxt e g h (R.par g.1) + a ≠ newSum L nxt e g h (R.par h.1) + b := fun hne a ha b hb h' =>
    p4 ⟨Ne.symm hne, _, hkV, (a, b), Finset.mk_mem_product ha hb, rfl, h'⟩
  have hvj : e.1 ≠ R.par g.1 → ∀ a ∈ F e.1, ∀ b ∈ F (R.par g.1),
      newSum L nxt e g h e.1 + a ≠ newSum L nxt e g h (R.par g.1) + b := by
    intro hne a ha b hb h'
    by_cases hjk : R.par g.1 = R.par h.1
    · rw [hjk] at hb h'
      exact q4 ⟨hjk, a, ha, b, hb, h'⟩
    · exact p2 ⟨⟨Ne.symm hjk, Ne.symm hne⟩, a, ha, b, hb, h'⟩
  have hvk : e.1 ≠ R.par h.1 → ∀ a ∈ F e.1, ∀ b ∈ F (R.par h.1),
      newSum L nxt e g h e.1 + a ≠ newSum L nxt e g h (R.par h.1) + b := by
    intro hne a ha b hb h'
    by_cases h1 : R.par g.1 = R.par h.1
    · exact q4 ⟨h1, a, ha, b, hb, h'⟩
    · by_cases h2 : R.par g.1 = e.1
      · rw [← h2] at ha h'
        exact hjk h1 a ha b hb h'
      · exact p3 ⟨⟨Ne.symm h1, h2⟩, _, hkV, (a, b), Finset.mk_mem_product ha hb, rfl, h'⟩
  refine ⟨fun u hu => ?_, fun u hu u' hu' => ?_⟩
  · simp only [touched, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu <;> rw [hu]
    exacts [hv, hj, hk]
  · simp only [touched, Finset.mem_insert, Finset.mem_singleton] at hu hu'
    rcases hu with hu | hu | hu <;> rcases hu' with hu' | hu' | hu' <;> rw [hu, hu']
    · exact fun h => absurd rfl h
    · exact hvj
    · exact hvk
    · exact fun hne a ha b hb h' => hvj (Ne.symm hne) b hb a ha h'.symm
    · exact fun h => absurd rfl h
    · exact hjk
    · exact fun hne a ha b hb h' => hvk (Ne.symm hne) b hb a ha h'.symm
    · exact fun hne a ha b hb h' => hjk (Ne.symm hne) b hb a ha h'.symm
    · exact fun h => absurd rfl h

end Rooting

end AntimagicTrees
