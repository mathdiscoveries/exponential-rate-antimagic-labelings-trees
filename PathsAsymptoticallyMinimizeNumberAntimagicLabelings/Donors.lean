/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Core

/-!
# The donors

A tree with many vertices that are not leaves has many donors. If all but a few of these vertices have a leaf
among their children, the donors are edges at leaves. Otherwise the donors are edges that join two retained
vertices. This takes the place of the claim on donor candidates in Section 5 of the
written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- A bound for the number of elements with a property, for every instance that decides the property. -/
theorem card_filter_le_of {α : Type*} [Fintype α] {p : α → Prop} {_ : DecidablePred p} {A : Finset α}
    (h : ∀ v, p v → v ∈ A) : (Finset.univ.filter p).card ≤ A.card :=
  Finset.card_le_card fun v hv => h v (Finset.mem_filter.1 hv).2

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable (R : Rooting T)

/-- The vertices with at least two edges that are not retained. -/
def notRet (K Δ ϱ : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun v => (R.star v).card ≠ 1 ∧ ¬ ∃ c ∈ R.Ret K Δ ϱ, c.1 = v

/-- The vertices that are not leaves. -/
def inn : Finset (Fin (m + 1)) := Finset.univ.filter fun v => (R.star v).card ≠ 1

/-- The vertices that are not leaves and have no leaf among their children. -/
def noLeaf : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun v => (R.star v).card ≠ 1 ∧ ¬ ∃ c : R.Coord, R.par c.1 = v ∧ (R.star c.1).card = 1

variable {R}

theorem card_notRet_le (hT : T.IsTree) {K Δ ϱ : ℕ} (hK : 0 < K) (hΔ : 0 < Δ)
    (h : Δ * (Finset.univ.filter fun v => R.depth v % Δ = ϱ).card ≤ m + 1) :
    ((R.notRet K Δ ϱ).card : ℝ) ≤ 1 + 2 * m / K + (m + 1) / Δ := by
  have h1 : R.notRet K Δ ϱ ⊆ ({R.root} : Finset (Fin (m + 1))) ∪ ((Finset.univ.filter fun v => K < T.degree v) ∪
      Finset.univ.filter fun v => R.depth v % Δ = ϱ) := by
    intro v hv
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hv
    by_contra hno
    obtain ⟨h4, h5⟩ := not_or.1 fun h4 => hno (Finset.mem_union.2 h4)
    obtain ⟨h6, h7⟩ := not_or.1 fun h4 => h5 (Finset.mem_union.2 h4)
    have h8 : v ≠ R.root := fun h8 => h4 (Finset.mem_singleton.2 h8)
    have h9 : ¬ K < T.degree v := fun h9 => h6 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h9⟩)
    have h10 : ¬ R.depth v % Δ = ϱ := fun h9 => h7 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h9⟩)
    rw [R.degree_eq_card_star] at h9
    exact h3 ⟨⟨v, h8⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, not_lt.1 h9, h10⟩, rfl⟩
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_singleton] at h2
  have h3 := card_high_le hT K
  have h4 : ((Finset.univ.filter fun v => K < T.degree v).card : ℝ) ≤ 2 * m / K := by
    rw [le_div_iff₀ (by exact_mod_cast hK), mul_comm]
    exact_mod_cast h3
  have h5 : ((Finset.univ.filter fun v => R.depth v % Δ = ϱ).card : ℝ) ≤ (m + 1) / Δ := by
    rw [le_div_iff₀ (by exact_mod_cast hΔ), mul_comm]
    exact_mod_cast h
  have h6 : ((R.notRet K Δ ϱ).card : ℝ) ≤ 1 + ((Finset.univ.filter fun v => K < T.degree v).card +
    (Finset.univ.filter fun v => R.depth v % Δ = ϱ).card) := by exact_mod_cast h2
  linarith

/-- Edges with different upper ends, one for each of `n` given vertices. -/
theorem exists_donors {V : Finset (Fin (m + 1))} {f : Fin (m + 1) → R.Coord} (hf : ∀ v ∈ V, R.par (f v).1 = v) {n : ℕ}
    (hn : n ≤ V.card) : ∃ Dn : Finset R.Coord, Dn.card = n ∧ (∀ d ∈ Dn, ∃ v ∈ V, f v = d) ∧
      ∀ d ∈ Dn, ∀ d' ∈ Dn, R.par d.1 = R.par d'.1 → d = d' := by
  obtain ⟨V', hV, hc⟩ := Finset.exists_subset_card_eq hn
  refine ⟨V'.image f, ?_, fun d hd => ?_, fun d hd d' hd' h => ?_⟩
  · rw [Finset.card_image_of_injOn, hc]
    intro a ha b hb hab
    have hab' : f a = f b := hab
    rw [← hf a (hV ha), ← hf b (hV hb), hab']
  · obtain ⟨v, hv, h⟩ := Finset.mem_image.1 hd
    exact ⟨v, hV hv, h⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hd'
    rw [hf v (hV hv), hf v' (hV hv')] at h
    rw [h]

variable {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {K Δ ϱ : ℕ}

/-- **Donors at leaves.** -/
theorem cutData_leaf (hroot : (R.star R.root).card ≠ 1) (hϱ : ϱ < Δ) {τ β : ℝ} {n : ℕ} (hn1 : (n : ℝ) ≤ τ * m)
    (hn2 : τ * m / 2 ≤ n) (hn : n + (R.noLeaf.card + (R.notRet K Δ ϱ).card) ≤ R.inn.card)
    (hb : 2 * ((Finset.univ.filter fun v => F v ≠ {0}).card : ℝ) + Z.card + R.noLeaf.card + (R.notRet K Δ ϱ).card ≤ β * m) :
    ∃ Dn Y lf, R.CutData F Z K Δ ϱ Dn True True Y lf τ β := by
  obtain ⟨V, hV⟩ : ∃ V, V = R.inn \ (R.noLeaf ∪ R.notRet K Δ ϱ) := ⟨_, rfl⟩
  have hVc : n ≤ V.card := by
    have h1 := Finset.le_card_sdiff (R.noLeaf ∪ R.notRet K Δ ϱ) R.inn
    have h2 := Finset.card_union_le R.noLeaf (R.notRet K Δ ϱ)
    rw [hV]
    omega
  have hVs : ∀ v ∈ V, (R.star v).card ≠ 1 ∧ (∃ c ∈ R.Ret K Δ ϱ, c.1 = v) ∧
      ∃ c : R.Coord, R.par c.1 = v ∧ (R.star c.1).card = 1 := by
    intro v hv
    rw [hV] at hv
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    have h1 := (Finset.mem_filter.1 h1).2
    obtain ⟨h3, h4⟩ := not_or.1 fun h3 => h2 (Finset.mem_union.2 h3)
    refine ⟨h1, ?_, ?_⟩
    · by_contra h5; exact h4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h5⟩)
    · by_contra h5; exact h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h5⟩)
  -- the leaves below the vertices
  have hm0 : Nonempty R.Coord := by
    by_contra h1
    rw [not_nonempty_iff] at h1
    have h2 : (R.star R.root).card = 0 := by rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty _
    have h3 : (R.inn).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a _ b _ => ?_
      have h4 : ∀ v : Fin (m + 1), v = R.root := fun v => by_contra fun h => h1.elim ⟨v, h⟩
      rw [h4 a, h4 b]
    have h4 : R.root ∈ R.noLeaf := Finset.mem_filter.2 ⟨Finset.mem_univ _, hroot, fun ⟨c, _⟩ => h1.elim c⟩
    have h5 : R.root ∈ R.notRet K Δ ϱ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hroot, fun ⟨c, _⟩ => h1.elim c⟩
    have h6 := Finset.card_pos.2 ⟨_, h4⟩
    have h7 := Finset.card_pos.2 ⟨_, h5⟩
    omega
  obtain ⟨c₀⟩ := hm0
  obtain ⟨f, hf⟩ : ∃ f : Fin (m + 1) → R.Coord, ∀ v ∈ V, R.par (f v).1 = v ∧ (R.star (f v).1).card = 1 := by
    refine ⟨fun v => if h : ∃ c : R.Coord, R.par c.1 = v ∧ (R.star c.1).card = 1 then h.choose else c₀, fun v hv => ?_⟩
    have h1 := (hVs v hv).2.2
    simp only [h1, dite_true]
    exact h1.choose_spec
  obtain ⟨Dn, hDc, hDn, hinj⟩ := exists_donors (fun v hv => (hf v hv).1) hVc
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (Fin (m + 1)), Y = Finset.univ.filter fun v => (R.star v).card ≠ 1 ∧
    ∃ c : R.Coord, R.par c.1 = v ∧ (R.star c.1).card = 1 ∧ F c.1 = {0} := ⟨_, rfl⟩
  refine ⟨Dn, Y, fun v => if h : ∃ c : R.Coord, R.par c.1 = v ∧ (R.star c.1).card = 1 ∧ F c.1 = {0} then h.choose else c₀,
    hroot, hϱ, ?_, hinj, fun _ _ _ _ _ => trivial, fun _ => trivial, ?_, by rw [hDc]; exact hn1, by rw [hDc]; exact hn2, ?_⟩
  · intro d hd w hw hw1
    obtain ⟨v, hv, rfl⟩ := hDn d hd
    obtain ⟨h1, h2⟩ := hf v hv
    rcases R.mem_star.1 hw with h3 | h3
    · exact absurd (h3 ▸ h2) hw1
    · rw [← h3, h1]; exact (hVs v hv).2.1
  · intro v hv
    rw [hY] at hv
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hv
    simp only [h2, dite_true]
    exact ⟨h2.choose_spec.1, h2.choose_spec.2.1, h2.choose_spec.2.2, h1⟩
  · -- a vertex outside `Y` with a leaf below it has a leaf with a nontrivial list below it
    have h0 : ((Finset.univ.filter fun v => F v ≠ {0}) ∪ (R.notRet K Δ ϱ ∪ (R.noLeaf ∪
        ((Finset.univ.filter fun v => F v ≠ {0}).image fun v => R.par v)))).card ≤ _ :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)) _)) _)
    refine (add_le_add_left (Nat.cast_le.2 ((card_filter_le_of fun v hv => ?_).trans h0)) _).trans ?_
    swap
    · push_cast
      linarith
    · rcases hv with h2 | ⟨-, h2⟩ | ⟨h2, h3 | ⟨-, h3⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
      · exact absurd trivial h2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩))
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        by_cases h4 : ∃ c : R.Coord, R.par c.1 = v ∧ (R.star c.1).card = 1
        · obtain ⟨c, h5, h6⟩ := h4
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h7 => ?_⟩, h5⟩)
          exact h3 (hY ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, c, h5, h6, h7⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h4⟩)

/-- **Donors between retained vertices.** -/
theorem cutData_inner (hroot : (R.star R.root).card ≠ 1) (hϱ : ϱ < Δ) {τ β : ℝ} {n : ℕ} (hn1 : (n : ℝ) ≤ τ * m)
    (hn2 : τ * m / 2 ≤ n) (hn : n + 2 * (R.notRet K Δ ϱ).card ≤ R.noLeaf.card) (two : Prop)
    (hb : ((Finset.univ.filter fun v => F v ≠ {0}).card : ℝ) + Z.card + (R.notRet K Δ ϱ).card +
      (if two then 0 else (numDegree T 1 : ℝ)) ≤ β * m) :
    ∃ Dn Y lf, R.CutData F Z K Δ ϱ Dn two False Y lf τ β := by
  obtain ⟨V, hV⟩ : ∃ V, V = R.noLeaf \ (R.notRet K Δ ϱ ∪ (R.notRet K Δ ϱ).image R.par) := ⟨_, rfl⟩
  have hVc : n ≤ V.card := by
    have h1 := Finset.le_card_sdiff (R.notRet K Δ ϱ ∪ (R.notRet K Δ ϱ).image R.par) R.noLeaf
    have h2 := Finset.card_union_le (R.notRet K Δ ϱ) ((R.notRet K Δ ϱ).image R.par)
    have h3 := Finset.card_image_le (s := R.notRet K Δ ϱ) (f := R.par)
    rw [hV]
    omega
  have hVs : ∀ v ∈ V, (∃ c ∈ R.Ret K Δ ϱ, c.1 = v) ∧ ∃ c ∈ R.Ret K Δ ϱ, R.par c.1 = v := by
    intro v hv
    rw [hV] at hv
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨-, h1, h0⟩ := Finset.mem_filter.1 h1
    obtain ⟨h3, h4⟩ := not_or.1 fun h3 => h2 (Finset.mem_union.2 h3)
    have h5 : ∃ c ∈ R.Ret K Δ ϱ, c.1 = v := by
      by_contra h5; exact h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h5⟩)
    refine ⟨h5, ?_⟩
    obtain ⟨c, hc, rfl⟩ := h5
    -- there is a lower edge
    have h6 : (R.children c.1).Nonempty := by
      by_contra h6
      rw [Finset.not_nonempty_iff_eq_empty] at h6
      rw [R.star_eq c, h6] at h1
      simp at h1
    obtain ⟨d, hd⟩ := h6
    have h7 := R.mem_children.1 hd
    have h8 : (R.star d.1).card ≠ 1 := fun h8 => h0 ⟨d, h7, h8⟩
    by_cases h9 : d ∈ R.Ret K Δ ϱ
    · exact ⟨d, h9, h7⟩
    · refine absurd (Finset.mem_image.2 ⟨d.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h8, ?_⟩, h7⟩) h4
      rintro ⟨c', h10, h11⟩
      exact h9 (Subtype.ext h11 ▸ h10)
  have hm0 : Nonempty R.Coord := by
    by_contra h1
    rw [not_nonempty_iff] at h1
    have h3 : (R.noLeaf).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a _ b _ => ?_
      have h4 : ∀ v : Fin (m + 1), v = R.root := fun v => by_contra fun h => h1.elim ⟨v, h⟩
      rw [h4 a, h4 b]
    have h5 : R.root ∈ R.notRet K Δ ϱ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hroot, fun ⟨c, _⟩ => h1.elim c⟩
    have h7 := Finset.card_pos.2 ⟨_, h5⟩
    omega
  obtain ⟨c₀⟩ := hm0
  obtain ⟨f, hf⟩ : ∃ f : Fin (m + 1) → R.Coord, ∀ v ∈ V, f v ∈ R.Ret K Δ ϱ ∧ R.par (f v).1 = v := by
    refine ⟨fun v => if h : ∃ c ∈ R.Ret K Δ ϱ, R.par c.1 = v then h.choose else c₀, fun v hv => ?_⟩
    have h1 := (hVs v hv).2
    simp only [h1, dite_true]
    exact h1.choose_spec
  obtain ⟨Dn, hDc, hDn, hinj⟩ := exists_donors (fun v hv => (hf v hv).2) hVc
  have hends : ∀ d ∈ Dn, ∀ w, d ∈ R.star w → ∃ c ∈ R.Ret K Δ ϱ, c.1 = w := by
    intro d hd w hw
    obtain ⟨v, hv, rfl⟩ := hDn d hd
    obtain ⟨h1, h2⟩ := hf v hv
    rcases R.mem_star.1 hw with h3 | h3
    · exact ⟨_, h1, h3⟩
    · rw [← h3, h2]; exact (hVs v hv).1
  refine ⟨Dn, ∅, fun _ => c₀, hroot, hϱ, fun d hd w hw _ => hends d hd w hw, hinj, ?_, fun h => h.elim,
    fun v hv => absurd hv (Finset.notMem_empty v), by rw [hDc]; exact hn1, by rw [hDc]; exact hn2, ?_⟩
  · intro d hd w hw h1
    obtain ⟨c, h2, rfl⟩ := hends d hd w hw
    exact (Finset.mem_filter.1 h2).2.1 h1
  · have h0 : ((Finset.univ.filter fun v => F v ≠ {0}) ∪ (R.notRet K Δ ϱ ∪
          (if two then ∅ else Finset.univ.filter fun v => T.degree v = 1))).card ≤ _ :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h4 : (((if two then ∅ else Finset.univ.filter fun v => T.degree v = 1 : Finset (Fin (m + 1))).card : ℕ) : ℝ) =
        if two then 0 else (numDegree T 1 : ℝ) := by
      by_cases h5 : two
      · rw [ite_eq_left h5, ite_eq_left h5]; simp
      · rw [ite_eq_right h5, ite_eq_right h5, numDegree]
    refine (add_le_add_left (Nat.cast_le.2 ((card_filter_le_of fun v hv => ?_).trans h0)) _).trans ?_
    swap
    · push_cast
      rw [h4]
      linarith
    · rcases hv with h2 | ⟨h2, h3⟩ | ⟨h2, h3 | ⟨h3, -⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        rw [ite_eq_right h3]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [R.degree_eq_card_star]; exact h2⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩))
      · exact h3.elim

end Rooting

end AntimagicTrees
