/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Rooted

/-!
# Switching two labels

The effect of an exchange of the labels of two edges `e` and `d` on the vertex sums, and the state that the
repair of Section 7 of the written proof keeps: a set `D` of settled vertices whose shifted sums are
different and avoid `Z`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable (R : Rooting T)

/-- The labeling after the exchange of the labels of `e` and `d`. -/
def swp (e d : R.Coord) (L : R.Coord ≃ Fin m) : R.Coord ≃ Fin m := (Equiv.swap e d).trans L

/-- The sum at `v` without the label of the edge `e`. -/
def rst (L : R.Coord ≃ Fin m) (v : Fin (m + 1)) (e : R.Coord) : ℕ := ∑ c ∈ (R.star v).erase e, R.lab L c

/-- The vertex sum of a labeling. -/
def sm (L : R.Coord ≃ Fin m) (v : Fin (m + 1)) : ℕ := ∑ c ∈ R.star v, R.lab L c

theorem vsum_eq_star (x : R.Coord → ℕ) (v : Fin (m + 1)) : R.vsum x v = ∑ c ∈ R.star v, x c := by
  by_cases hv : v = R.root
  · subst hv
    rw [vsum_root, star_root]
  · have h1 := R.vsum_coe x ⟨v, hv⟩
    have h2 := R.star_eq ⟨v, hv⟩
    rw [h1, h2, Finset.sum_insert (R.self_notMem_children _)]

theorem vsum_lab (L : R.Coord ≃ Fin m) (v : Fin (m + 1)) : R.vsum (R.lab L) v = R.sm L v := R.vsum_eq_star _ v

variable {R}

theorem lab_pos (L : R.Coord ≃ Fin m) (c : R.Coord) : 1 ≤ R.lab L c := by simp [lab]

theorem lab_le (L : R.Coord ≃ Fin m) (c : R.Coord) : R.lab L c ≤ m := (L c).2

theorem lab_inj {L : R.Coord ≃ Fin m} {c c' : R.Coord} (h : R.lab L c = R.lab L c') : c = c' :=
  L.injective (Fin.ext (Nat.succ_injective h))

theorem lab_swp_left (e d : R.Coord) (L : R.Coord ≃ Fin m) : R.lab (R.swp e d L) e = R.lab L d := by
  simp [lab, swp]

theorem lab_swp_right (e d : R.Coord) (L : R.Coord ≃ Fin m) : R.lab (R.swp e d L) d = R.lab L e := by
  simp [lab, swp]

theorem swp_of_ne {e d c : R.Coord} (h : c ≠ e) (h' : c ≠ d) (L : R.Coord ≃ Fin m) : R.swp e d L c = L c := by
  simp [swp, Equiv.swap_apply_of_ne_of_ne h h']

theorem lab_swp_of_ne {e d c : R.Coord} (h : c ≠ e) (h' : c ≠ d) (L : R.Coord ≃ Fin m) :
    R.lab (R.swp e d L) c = R.lab L c := by
  rw [lab, lab, swp_of_ne h h']

theorem swp_swp (e d : R.Coord) (L : R.Coord ≃ Fin m) : R.swp e d (R.swp e d L) = L := by
  ext c
  simp [swp]

theorem sm_eq {L : R.Coord ≃ Fin m} {v : Fin (m + 1)} {e : R.Coord} (h : e ∈ R.star v) :
    R.sm L v = R.rst L v e + R.lab L e := (Finset.sum_erase_add _ _ h).symm

/-- The sum at an end of the first edge. -/
theorem sm_swp_left {L : R.Coord ≃ Fin m} {v : Fin (m + 1)} {e d : R.Coord} (h : e ∈ R.star v) (h' : d ∉ R.star v) :
    R.sm (R.swp e d L) v = R.rst L v e + R.lab L d := by
  rw [sm_eq h, lab_swp_left]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hc
  exact lab_swp_of_ne h1 (ne_of_mem_of_not_mem h2 h') L

theorem swp_comm (e d : R.Coord) (L : R.Coord ≃ Fin m) : R.swp e d L = R.swp d e L := by
  rw [swp, swp, Equiv.swap_comm]

/-- The sum at an end of the second edge. -/
theorem sm_swp_right {L : R.Coord ≃ Fin m} {v : Fin (m + 1)} {e d : R.Coord} (h : d ∈ R.star v) (h' : e ∉ R.star v) :
    R.sm (R.swp e d L) v = R.rst L v d + R.lab L e := by
  rw [swp_comm, sm_swp_left h h']

/-- The other sums do not change. -/
theorem sm_swp_of_notMem {L : R.Coord ≃ Fin m} {v : Fin (m + 1)} {e d : R.Coord} (h : e ∉ R.star v)
    (h' : d ∉ R.star v) : R.sm (R.swp e d L) v = R.sm L v :=
  Finset.sum_congr rfl fun c hc => lab_swp_of_ne (ne_of_mem_of_not_mem hc h) (ne_of_mem_of_not_mem hc h') L

theorem rst_pos {L : R.Coord ≃ Fin m} {v : Fin (m + 1)} {e : R.Coord} (h : e ∈ R.star v) (h1 : (R.star v).card ≠ 1) :
    1 ≤ R.rst L v e := by
  have h2 : ((R.star v).erase e).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h]
    have := Finset.card_pos.2 ⟨e, h⟩
    omega
  obtain ⟨c, hc⟩ := h2
  exact (lab_pos L c).trans (Finset.single_le_sum (f := R.lab L) (fun _ _ => Nat.zero_le _) hc)

theorem star_eq_of_card {v : Fin (m + 1)} {e : R.Coord} (h : e ∈ R.star v) (h1 : (R.star v).card = 1) :
    R.star v = {e} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  rw [hc, Finset.mem_singleton] at h
  rw [hc, h]

theorem rst_of_card {L : R.Coord ≃ Fin m} {v : Fin (m + 1)} {e : R.Coord} (h : e ∈ R.star v)
    (h1 : (R.star v).card = 1) : R.rst L v e = 0 := by
  rw [rst, star_eq_of_card h h1, Finset.erase_singleton, Finset.sum_empty]

theorem rst_congr {L L' : R.Coord ≃ Fin m} {v : Fin (m + 1)} {e : R.Coord} (h : ∀ c ∈ R.star v, L c = L' c) :
    R.rst L v e = R.rst L' v e :=
  Finset.sum_congr rfl fun c hc => by rw [lab, lab, h c (Finset.mem_of_mem_erase hc)]

/-- An edge has the ends `e` and `par e`. -/
theorem mem_star_iff {v : Fin (m + 1)} {c : R.Coord} : c ∈ R.star v ↔ v ∈ ({c.1, R.par c.1} : Finset (Fin (m + 1))) := by
  rw [mem_star, Finset.mem_insert, Finset.mem_singleton, eq_comm, eq_comm (a := R.par c.1)]

/-- The part of the state of the repair that concerns one labeling: the shifted sums at the vertices in `D` are
different and avoid `Z`, and only at a leaf can such a value be the label of an edge in `M`. The last condition is
needed only if the donors may be leaves, which is the statement `lt`. -/
structure Stl (lt : Prop) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (M : Finset R.Coord) (D : Finset (Fin (m + 1)))
    (L : R.Coord ≃ Fin m) : Prop where
  /-- The shifted sums are different. -/
  inj : ∀ v ∈ D, ∀ w ∈ D, ∀ a ∈ F v, ∀ b ∈ F w, R.sm L v + a = R.sm L w + b → v = w ∧ a = b
  /-- They avoid `Z`. -/
  avoid : ∀ v ∈ D, ∀ a ∈ F v, R.sm L v + a ∉ Z
  /-- They are not labels of edges in `M`, apart from the sums at leaves. -/
  mark : lt → ∀ e ∈ M, ∀ v ∈ D, ∀ a ∈ F v, R.sm L v + a = R.lab L e → R.star v = {e}

/-- One exchange. The labels of `e ∈ M` and of the donor `d ∉ M` are exchanged, and the ends of `e` in `E` are
settled. -/
theorem Stl.step {lt : Prop} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {M : Finset R.Coord} {D : Finset (Fin (m + 1))}
    {L : R.Coord ≃ Fin m} (h : R.Stl lt F Z M D L) {e d : R.Coord} (he : e ∈ M) (hd : d ∉ M)
    (E : Finset (Fin (m + 1))) (hE : ∀ v ∈ E, e ∈ R.star v) (hZ : ∀ z ∈ Z, m < z)
    (hadj : ∀ v, e ∈ R.star v → d ∉ R.star v)
    (hready : ∀ v ∈ E, ∀ w ∈ E, ∀ a ∈ F v, ∀ b ∈ F w, R.rst L v e + a = R.rst L w e + b → v = w ∧ a = b)
    (hFd : ∀ w, d ∈ R.star w → F w = {0}) (hlt : ∀ w, d ∈ R.star w → (R.star w).card = 1 → lt)
    -- the new values at the ends of `e`
    (h1 : ∀ v ∈ E, ∀ a ∈ F v, R.lab L d + (R.rst L v e + a) ∉ Z)
    (h2 : ∀ v ∈ E, ∀ a ∈ F v, ∀ w ∈ D, d ∉ R.star w → e ∉ R.star w → ∀ b ∈ F w,
      R.lab L d + (R.rst L v e + a) ≠ R.sm L w + b)
    (h3 : ∀ v ∈ E, ∀ a ∈ F v, ∀ c ∈ M, c ≠ e → R.lab L d + (R.rst L v e + a) ≠ R.lab L c)
    -- the new values at the ends of `d` other than leaves
    (h4 : ∀ w, d ∈ R.star w → (R.star w).card ≠ 1 → R.rst L w d + R.lab L e ∉ Z ∧
      R.rst L w d + R.lab L e ≠ R.lab L d ∧
      (∀ c ∈ M, c ≠ e → R.rst L w d + R.lab L e ≠ R.lab L c) ∧
      (∀ w' ∈ D, d ∉ R.star w' → e ∉ R.star w' → ∀ b ∈ F w', R.rst L w d + R.lab L e ≠ R.sm L w' + b))
    (h5 : ∀ w w', d ∈ R.star w → d ∈ R.star w' → w ≠ w' → R.rst L w d ≠ R.rst L w' d)
    (h6 : ∀ v ∈ E, ∀ a ∈ F v, ∀ w, d ∈ R.star w → R.lab L d + (R.rst L v e + a) ≠ R.rst L w d + R.lab L e)
    -- the label of the donor
    (h7 : ∀ w ∈ D, d ∉ R.star w → e ∉ R.star w → ∀ b ∈ F w, R.sm L w + b ≠ R.lab L d) :
    R.Stl lt F Z M ((D.filter fun v => e ∉ R.star v) ∪ E) (R.swp e d L) := by
  have hde : d ≠ e := fun h => hd (h ▸ he)
  -- the three kinds of vertices
  have key : ∀ v ∈ (D.filter fun v => e ∉ R.star v) ∪ E,
      (v ∈ E ∧ e ∈ R.star v ∧ d ∉ R.star v ∧ R.sm (R.swp e d L) v = R.rst L v e + R.lab L d) ∨
      (v ∈ D ∧ e ∉ R.star v ∧ d ∈ R.star v ∧ R.sm (R.swp e d L) v = R.rst L v d + R.lab L e) ∨
      (v ∈ D ∧ e ∉ R.star v ∧ d ∉ R.star v ∧ R.sm (R.swp e d L) v = R.sm L v) := by
    intro v hv
    rcases Finset.mem_union.1 hv with h8 | h8
    · obtain ⟨h9, h10⟩ := Finset.mem_filter.1 h8
      by_cases h11 : d ∈ R.star v
      · exact Or.inr (Or.inl ⟨h9, h10, h11, sm_swp_right h11 h10⟩)
      · exact Or.inr (Or.inr ⟨h9, h10, h11, sm_swp_of_notMem h10 h11⟩)
    · have h9 := hE v h8
      exact Or.inl ⟨h8, h9, hadj v h9, sm_swp_left h9 (hadj v h9)⟩
  -- the value at an end of the donor against an old value
  have hdo : ∀ v, d ∈ R.star v → ∀ w ∈ D, d ∉ R.star w → e ∉ R.star w → ∀ b ∈ F w,
      R.rst L v d + R.lab L e ≠ R.sm L w + b := by
    intro v h8 w h9 h10 h11 b h12
    by_cases h13 : (R.star v).card = 1
    · rw [rst_of_card h8 h13, zero_add]
      intro h14
      have h15 := h.mark (hlt v h8 h13) e he w h9 b h12 h14.symm
      exact h11 (by rw [h15]; exact Finset.mem_singleton_self _)
    · exact (h4 v h8 h13).2.2.2 w h9 h10 h11 b h12
  refine ⟨fun v hv w hw a ha b hb hab => ?_, fun v hv a ha => ?_, fun hl c hc v hv a ha hab => ?_⟩
  · rcases key v hv with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ <;>
      rcases key w hw with ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ <;> rw [k4, l4] at hab
    · exact hready v k1 w l1 a ha b hb (by omega)
    · rw [hFd w l3, Finset.mem_singleton] at hb
      exact absurd (by omega) (h6 v k1 a ha w l3)
    · exact absurd (by omega) (h2 v k1 a ha w l1 l3 l2 b hb)
    · rw [hFd v k3, Finset.mem_singleton] at ha
      exact absurd (by omega) (h6 w l1 b hb v k3)
    · rw [hFd v k3, Finset.mem_singleton] at ha
      rw [hFd w l3, Finset.mem_singleton] at hb
      refine ⟨?_, by omega⟩
      by_contra h8
      exact h5 v w k3 l3 h8 (by omega)
    · rw [hFd v k3, Finset.mem_singleton] at ha
      exact absurd (by omega) (hdo v k3 w l1 l3 l2 b hb)
    · exact absurd (by omega) (h2 w l1 b hb v k1 k3 k2 a ha)
    · rw [hFd w l3, Finset.mem_singleton] at hb
      exact absurd (by omega) (hdo w l3 v k1 k3 k2 a ha)
    · exact h.inj v k1 w l1 a ha b hb hab
  · rcases key v hv with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ <;> rw [k4]
    · have := h1 v k1 a ha
      rwa [show R.rst L v e + R.lab L d + a = R.lab L d + (R.rst L v e + a) by omega]
    · rw [hFd v k3, Finset.mem_singleton] at ha
      rw [ha, add_zero]
      by_cases h13 : (R.star v).card = 1
      · rw [rst_of_card k3 h13, zero_add]
        exact fun h14 => absurd (hZ _ h14) (by have := lab_le L e; omega)
      · exact (h4 v k3 h13).1
    · exact h.avoid v k1 a ha
  · rcases key v hv with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ <;> rw [k4] at hab
    · by_cases h8 : c = e
      · rw [h8, lab_swp_left] at hab
        rw [h8]
        by_contra h9
        have := rst_pos (L := L) k2 fun h10 => h9 (star_eq_of_card k2 h10)
        omega
      · rw [lab_swp_of_ne h8 (ne_of_mem_of_not_mem hc hd)] at hab
        exact absurd (by omega) (h3 v k1 a ha c hc h8)
    · rw [hFd v k3, Finset.mem_singleton] at ha
      rw [ha, add_zero] at hab
      by_cases h8 : c = e
      · rw [h8, lab_swp_left] at hab
        by_cases h13 : (R.star v).card = 1
        · rw [rst_of_card k3 h13, zero_add] at hab
          exact absurd (lab_inj hab).symm hde
        · exact absurd hab (h4 v k3 h13).2.1
      · rw [lab_swp_of_ne h8 (ne_of_mem_of_not_mem hc hd)] at hab
        by_cases h13 : (R.star v).card = 1
        · rw [rst_of_card k3 h13, zero_add] at hab
          exact absurd (lab_inj hab).symm h8
        · exact absurd hab ((h4 v k3 h13).2.2.1 c hc h8)
    · by_cases h8 : c = e
      · rw [h8, lab_swp_left] at hab
        exact absurd hab (h7 v k1 k3 k2 a ha)
      · rw [lab_swp_of_ne h8 (ne_of_mem_of_not_mem hc hd)] at hab
        exact h.mark hl c hc v k1 a ha hab

theorem Stl.mono {lt : Prop} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {M : Finset R.Coord} {D D' : Finset (Fin (m + 1))}
    {L : R.Coord ≃ Fin m} (h : R.Stl lt F Z M D L) (hD : D' ⊆ D) : R.Stl lt F Z M D' L :=
  ⟨fun v hv w hw => h.inj v (hD hv) w (hD hw), fun v hv => h.avoid v (hD hv), fun hl e he v hv => h.mark hl e he v (hD hv)⟩

/-- If all vertices are settled, the labeling is good. -/
theorem Stl.good {lt : Prop} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {M : Finset R.Coord} {L : R.Coord ≃ Fin m}
    (h : R.Stl lt F Z M Finset.univ L) : R.Good F Z (R.lab L) := by
  refine ⟨fun v w a ha b hb hab => ?_, fun v a ha => ?_⟩
  · rw [vsum_lab, vsum_lab] at hab
    exact h.inj v (Finset.mem_univ _) w (Finset.mem_univ _) a ha b hb hab
  · rw [vsum_lab]
    exact h.avoid v (Finset.mem_univ _) a ha

end Rooting

/-- Double counting for a sequence of exchanges: if every labeling in `P` has at least `p` partners `d` for
which the exchange leads into `P'`, then `p |P| ≤ m |P'|`. -/
theorem card_switch_le {R : Rooting T} (e : R.Coord) (P P' : Finset (R.Coord ≃ Fin m)) (p : ℕ)
    (h : ∀ L ∈ P, p ≤ (Finset.univ.filter fun d => R.swp e d L ∈ P').card) : p * P.card ≤ m * P'.card := by
  calc p * P.card = ∑ _L ∈ P, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ P, (Finset.univ.filter fun d => R.swp e d L ∈ P').card := Finset.sum_le_sum h
    _ = ∑ d : R.Coord, (P.filter fun L => R.swp e d L ∈ P').card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun L d => R.swp e d L ∈ P')
    _ ≤ ∑ _d : R.Coord, P'.card := by
        refine Finset.sum_le_sum fun d _ => ?_
        refine Finset.card_le_card_of_injOn (R.swp e d) (fun L hL => (Finset.mem_filter.1 hL).2) ?_
        intro L _ L' _ h1
        have h2 := congrArg (R.swp e d) h1
        simpa only [Rooting.swp_swp] using h2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, R.card_coord]

end AntimagicTrees
