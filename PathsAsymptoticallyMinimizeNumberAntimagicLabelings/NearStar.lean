/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.StarPairs
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SwitchCount
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeDegrees
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Trees with few vertices other than leaves

The steps of `StarPairs.lean` are put together. The vertices other than leaves are settled in the order of decreasing
depth, and every step loses at most a constant factor. One vertex can have at least `7 m / 8` leaves. It is not
settled, since its sum is larger than all values at the other vertices and all forbidden values. The lower bound
itself is `near_star` in `NearStarMain.lean`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The sum of `n` different numbers is at least `0 + 1 + ... + (n - 1)`. -/
theorem card_mul_card_le_sum (s : Finset ℕ) : s.card * s.card ≤ 2 * ∑ k ∈ s, k + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have h1 : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have h2 : s.card ≤ a := by
      have := Finset.card_le_card (t := Finset.range a) fun x hx => Finset.mem_range.2 (ha x hx)
      rwa [Finset.card_range] at this
    rw [Finset.card_insert_of_notMem h1, Finset.sum_insert h1]
    nlinarith

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable {R : Rooting T}

/-- The vertex next to a leaf is not a leaf if there are at least two edges. -/
theorem star_par_ne_one (hm : 2 ≤ m) {g : R.Coord} (hg : (R.star g.1).card = 1) : (R.star (R.par g.1)).card ≠ 1 := by
  obtain ⟨e', s, r, t, h1, h2, h3, h4, h5, h6⟩ := R.exists_helper hm g
  have hs : g ∈ R.star s := (h3 s).2 (Or.inl rfl)
  have hs' : e' ∈ R.star s := (h4 s).2 (Or.inl rfl)
  have h7 : (R.star s).card ≠ 1 := fun h => by
    have := star_eq_of_card hs h
    rw [this, Finset.mem_singleton] at hs'
    exact h1 hs'
  rcases R.mem_star.1 hs with h | h
  · rw [← h] at h7; exact absurd hg h7
  · rwa [h]

theorem star_card_pos (hm : 1 ≤ m) (v : Fin (m + 1)) : 1 ≤ (R.star v).card := by
  rw [← R.degree_eq_card_star]
  exact degree_pos_of_isTree R.isTree hm v

/-- Half of the labels are above `m / 2`. -/
theorem card_big_ge (L : R.Coord ≃ Fin m) : m ≤ 2 * (Finset.univ.filter fun d => m < 2 * R.lab L d).card := by
  have h1 : (Finset.univ.filter fun d => ¬ m < 2 * R.lab L d).card ≤ m / 2 := by
    rw [← Finset.card_range (m / 2)]
    refine Finset.card_le_card_of_injOn (fun d => (L d : ℕ)) (fun d hd => ?_)
      fun d _ d' _ h => L.injective (Fin.ext h)
    have := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
    rw [lab] at this
    rw [Finset.mem_coe, Finset.mem_range]
    show (L d : ℕ) < m / 2
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R.Coord)) fun d => m < 2 * R.lab L d
  rw [Finset.card_univ, R.card_coord] at h2
  omega

/-- The labelings with labels above `m / 2` at the edges of a small set `W` are not much fewer than all. -/
theorem card_big_labelings (W : Finset R.Coord) (hW : 4 * W.card ≤ m) (S : Finset R.Coord) (hS : S ⊆ W) :
    m.factorial ≤ 4 ^ S.card * (Finset.univ.filter fun L : R.Coord ≃ Fin m => ∀ c ∈ S, m < 2 * R.lab L c).card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, false_imp_iff, implies_true,
      Finset.filter_true, Finset.card_univ]
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq R.card_coord), R.card_coord]
  | insert c S hc ih =>
    have h1 := ih ((Finset.subset_insert _ _).trans hS)
    have hcW := hS (Finset.mem_insert_self _ _)
    have h2 := card_switch_le c (Finset.univ.filter fun L : R.Coord ≃ Fin m => ∀ c ∈ S, m < 2 * R.lab L c)
      (Finset.univ.filter fun L : R.Coord ≃ Fin m => ∀ c' ∈ insert c S, m < 2 * R.lab L c') ((m + 3) / 4)
      fun L hL => by
        have hL' := (Finset.mem_filter.1 hL).2
        have h3 := card_big_ge L
        have h4 : (Finset.univ.filter fun d => m < 2 * R.lab L d) ⊆ (Finset.univ.filter fun d =>
            R.swp c d L ∈ Finset.univ.filter fun L : R.Coord ≃ Fin m => ∀ c' ∈ insert c S, m < 2 * R.lab L c') ∪ W := by
          intro d hd
          by_cases hdW : d ∈ W
          · exact Finset.mem_union_right _ hdW
          · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
              ⟨Finset.mem_univ _, fun c' hc' => ?_⟩⟩)
            rcases Finset.mem_insert.1 hc' with h5 | h5
            · rw [h5, lab_swp_left]; exact (Finset.mem_filter.1 hd).2
            · rw [lab_swp_of_ne (ne_of_mem_of_not_mem h5 hc) (ne_of_mem_of_not_mem (hS hc') hdW)]
              exact hL' c' h5
        have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
        omega
    rw [Finset.card_insert_of_notMem hc, pow_succ]
    have hm : 0 < m := by have := Finset.card_pos.2 ⟨c, hcW⟩; omega
    have h3 : (Finset.univ.filter fun L : R.Coord ≃ Fin m => ∀ c ∈ S, m < 2 * R.lab L c).card ≤
        4 * (Finset.univ.filter fun L : R.Coord ≃ Fin m => ∀ c' ∈ insert c S, m < 2 * R.lab L c').card := by
      refine Nat.le_of_mul_le_mul_left ?_ hm
      calc _ ≤ 4 * ((m + 3) / 4) * _ := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (((m + 3) / 4) * _) := by ring
        _ ≤ 4 * (m * _) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    calc _ ≤ _ := h1
      _ ≤ 4 ^ S.card * (4 * _) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring

variable {B : ℕ} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {W : Finset R.Coord} {V : Finset (Fin (m + 1))}
  {nxt : R.Coord → R.Coord} {A : Finset R.Coord}

/-- The factor lost in one step is at most `128`. -/
theorem settled_step_le (hs : R.StarData B F W V nxt A) {D : Finset (Fin (m + 1))} (hD : D ⊆ V) {v : Fin (m + 1)}
    (hv : v ∈ V) (hvD : ∀ u ∈ D, R.depth v ≤ R.depth u) (hρ : 1024 * B ^ 2 * (V.card + Z.card) ≤ m)
    (hA : 3 * m ≤ 4 * A.card)
    (H : Finset R.Coord) (hH : ∀ h ∈ H, h.1 ∉ V ∧ h ∉ W ∧ R.par h.1 ≠ v ∧ R.par h.1 ∈ V) (hq : m ≤ 16 * H.card) :
    (R.Settled F Z W D).card ≤ 128 * (R.Settled F Z W (insert v D)).card := by
  have hvr : v ≠ R.root := fun h => hs.root_notMem (h ▸ hv)
  have hm : 0 < m := by
    have h1 := Finset.card_pos.2 ⟨v, hv⟩
    have h2 : 1 ≤ 1024 * B ^ 2 * (V.card + Z.card) := by
      have := hs.one_le_B
      exact Nat.succ_le_of_lt (by positivity)
    omega
  have h1 := settled_step (D := D) (Z := Z) hs hD (e := ⟨v, hvr⟩) hv (fun h => by
    have h2 := hvD _ h
    have h3 := R.depth_par _ hvr
    simp only at h2
    omega) ((m + 3) / 4) H.card (fun L _ => by
      have h2 := card_big_ge L
      have h3 : (Finset.univ.filter fun d => m < 2 * R.lab L d) ⊆ (A.filter fun d => m < 2 * R.lab L d) ∪ Aᶜ := by
        intro d hd
        by_cases hdA : d ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hdA, (Finset.mem_filter.1 hd).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_compl.2 hdA)
      have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
      have h5 := Finset.card_add_card_compl A
      rw [R.card_coord] at h5
      omega) H hH le_rfl
  simp only at h1
  obtain ⟨X, hX⟩ : ∃ X, X = 8 * B ^ 2 * (V.card + Z.card) * m := ⟨_, rfl⟩
  rw [← hX] at h1
  have h2 : 128 * X ≤ m * m := by
    have h3 : 128 * X = 1024 * B ^ 2 * (V.card + Z.card) * m := by rw [hX]; ring
    rw [h3]
    exact Nat.mul_le_mul_right _ hρ
  have h3 : m * m ≤ 64 * ((m + 3) / 4 * H.card) := by
    calc m * m ≤ (4 * ((m + 3) / 4)) * (16 * H.card) := Nat.mul_le_mul (by omega) hq
      _ = _ := by ring
  have h4 : m ^ 2 ≤ 128 * ((m + 3) / 4 * H.card - X) := by rw [pow_two]; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m ^ 2 by positivity)
  calc _ ≤ 128 * ((m + 3) / 4 * H.card - X) * _ := Nat.mul_le_mul_right _ h4
    _ = 128 * (((m + 3) / 4 * H.card - X) * _) := by ring
    _ ≤ 128 * (m ^ 2 * _) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

/-- All vertices in `V'` can be settled one after the other. -/
theorem settled_all (hs : R.StarData B F W V nxt A) {V' : Finset (Fin (m + 1))} (hV' : V' ⊆ V)
    (hρ : 1024 * B ^ 2 * (V.card + Z.card) ≤ m) (hA : 3 * m ≤ 4 * A.card)
    (hH : ∀ v ∈ V', ∃ H : Finset R.Coord, (∀ h ∈ H, h.1 ∉ V ∧ h ∉ W ∧ R.par h.1 ≠ v ∧ R.par h.1 ∈ V) ∧ m ≤ 16 * H.card) :
    (R.Settled F Z W ∅).card ≤ 128 ^ V'.card * (R.Settled F Z W V').card := by
  have key : ∀ D : Finset (Fin (m + 1)), D ⊆ V' →
      (R.Settled F Z W ∅).card ≤ 128 ^ D.card * (R.Settled F Z W D).card := by
    intro D
    induction D using Finset.induction_on_min_value R.depth with
    | empty => intro _; simp
    | insert v D hv hmin ih =>
      intro hD
      have hD' := (Finset.subset_insert _ _).trans hD
      have hvV := hD (Finset.mem_insert_self _ _)
      obtain ⟨H, h1, h2⟩ := hH v hvV
      have h3 := settled_step_le (Z := Z) hs (hD'.trans hV') (hV' hvV) hmin hρ hA H h1 h2
      rw [Finset.card_insert_of_notMem hv, pow_succ, mul_assoc]
      exact (ih hD').trans (Nat.mul_le_mul_left _ h3)
  exact key V' subset_rfl

/-- The label of the edge at a leaf outside `V` is the sum there. -/
theorem sm_leaf {L : R.Coord ≃ Fin m} {v : Fin (m + 1)} (h : (R.star v).card = 1) :
    ∃ c, R.star v = {c} ∧ R.sm L v = R.lab L c := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
  exact ⟨c, hc, by rw [sm, hc, Finset.sum_singleton]⟩

theorem leaf_unique (hm : 2 ≤ m) {v w : Fin (m + 1)} {c : R.Coord} (hv : R.star v = {c}) (hw : R.star w = {c}) :
    v = w := by
  have h1 : c ∈ R.star v := by rw [hv]; exact Finset.mem_singleton_self _
  have h2 : c ∈ R.star w := by rw [hw]; exact Finset.mem_singleton_self _
  have h3 : (R.star v).card = 1 := by rw [hv, Finset.card_singleton]
  have h4 : (R.star w).card = 1 := by rw [hw, Finset.card_singleton]
  rcases R.mem_star.1 h1 with h | h <;> rcases R.mem_star.1 h2 with h' | h'
  · exact h.symm.trans h'
  · rw [← h] at h3; rw [← h'] at h4; exact absurd h4 (star_par_ne_one hm h3)
  · rw [← h] at h3; rw [← h'] at h4; exact absurd h3 (star_par_ne_one hm h4)
  · exact h.symm.trans h'

/-- If all vertices of `V` but the large ones are settled, the labeling is good. -/
theorem settled_good (hm : 2 ≤ m) (hs : R.StarData B F W V nxt A) {V' : Finset (Fin (m + 1))}
    (hF : ∀ v, ∀ a ∈ F v, a ≠ 0 → m < a) (hZ : ∀ z ∈ Z, m < z)
    {L : R.Coord ≃ Fin m} (hL : L ∈ R.Settled F Z W V') (Y : ℕ)
    (hlarge : ∀ v ∈ V, v ∉ V' → (∀ u, u ≠ v → R.sm L u + Y < R.sm L v) ∧ Y < R.sm L v)
    (hYF : ∀ v, ∀ a ∈ F v, a ≤ Y) (hYZ : ∀ z ∈ Z, z ≤ Y) : R.Good F Z (R.lab L) := by
  obtain ⟨-, l1, l2, l3⟩ := Finset.mem_filter.1 hL
  have hleaf : ∀ v, v ∉ V → (R.star v).card = 1 ∧ F v = {0} := fun v hv => by
    have h1 := not_or.1 fun h => hv ((hs.mem_V v).2 h)
    exact ⟨not_not.1 h1.1, not_not.1 h1.2⟩
  -- the sum at a vertex other than a leaf is larger than `m`
  have hbig : ∀ v, (R.star v).card ≠ 1 → m < R.sm L v := by
    intro v hv
    obtain ⟨c, hc, c', hc', hne, h1, h2⟩ := hs.big v hv
    have h3 := l1 c hc
    have h4 := l1 c' hc'
    have h5 : ∑ d ∈ {c, c'}, R.lab L d ≤ R.sm L v :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))
    rw [Finset.sum_pair hne] at h5
    omega
  -- a leaf outside `V` against another vertex
  have hlf : ∀ v, v ∉ V → ∀ w, v ≠ w → ∀ b ∈ F w, R.sm L v ≠ R.sm L w + b := by
    intro v hv w hvw b hb h
    obtain ⟨c, hc, h1⟩ := sm_leaf (L := L) (hleaf v hv).1
    have h2 := lab_le L c
    by_cases hw : (R.star w).card = 1
    · obtain ⟨c', hc', h3⟩ := sm_leaf (L := L) hw
      by_cases hb0 : b = 0
      · rw [h1, h3, hb0, add_zero] at h
        have := lab_inj h
        subst this
        exact hvw (leaf_unique hm hc hc')
      · have := hF w b hb hb0
        omega
    · have := hbig w hw
      omega
  refine ⟨fun v w a ha b hb h => ?_, fun v a ha h => ?_⟩
  · rw [vsum_lab, vsum_lab] at h
    by_cases hvw : v = w
    · subst hvw
      exact ⟨rfl, by omega⟩
    · exfalso
      by_cases hv : v ∈ V
      · by_cases hw : w ∈ V
        · by_cases hv' : v ∈ V'
          · by_cases hw' : w ∈ V'
            · exact hvw (l2 v hv' w hw' a ha b hb h).1
            · have h1 := (hlarge w hw hw').1 v hvw
              have h2 := hYF v a ha
              omega
          · have h1 := (hlarge v hv hv').1 w (Ne.symm hvw)
            have h2 := hYF w b hb
            omega
        · rw [(hleaf w hw).2, Finset.mem_singleton] at hb
          rw [hb, add_zero] at h
          exact hlf w hw v (Ne.symm hvw) a ha h.symm
      · rw [(hleaf v hv).2, Finset.mem_singleton] at ha
        rw [ha, add_zero] at h
        exact hlf v hv w hvw b hb h
  · rw [vsum_lab] at h
    by_cases hv : v ∈ V
    · by_cases hv' : v ∈ V'
      · exact l3 v hv' a ha h
      · have h1 := (hlarge v hv hv').2
        have h2 := hYZ _ h
        omega
    · obtain ⟨c, hc, h1⟩ := sm_leaf (L := L) (hleaf v hv).1
      rw [(hleaf v hv).2, Finset.mem_singleton] at ha
      have h2 := lab_le L c
      have h3 := hZ _ h
      omega

end Rooting

end AntimagicTrees
