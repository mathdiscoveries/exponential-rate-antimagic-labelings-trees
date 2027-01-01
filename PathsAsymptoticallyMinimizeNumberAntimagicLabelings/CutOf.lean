/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.CleanCount
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Pieces
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeCost

/-!
# The cut of a tree with given donors

The cut that the lower bound uses, for given numbers `K`, `Δ`, `ϱ` and given donors, and the laws of
its sums for large `m`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The laws of the sums hold up to `η` for large `m`. -/
theorem IsPotential.exists_laws {u v : ℝ → ℝ} {M : ℝ} (h : IsPotential u v M) (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → Rooting.Cut.Laws u v (grid u v m) K η := by
  obtain ⟨m₁, h1⟩ := h.grid_sum_le hη
  have h2 : ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → ∀ {I : Type} [Fintype I] (S : Finset I), S.card = d + 1 →
      ∀ k : ℕ, ∀ s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m),
        (m : ℝ) * uE (fun X : I → Fin m => if val S X = k then (1 : ℝ) else 0) ≤ uniformSum (d + 1) s + η :=
    fun d => uniform_sum_le d hη
  choose f hf using h2
  refine ⟨m₁ + ∑ d ∈ Finset.range K, f d, fun m hm hm1 => ⟨h1 m (by omega) hm1, ?_⟩⟩
  intro I _ A hA hAK k s hs
  obtain ⟨d, hd⟩ : ∃ d, A.card = d + 1 := ⟨A.card - 1, by omega⟩
  have h3 : f d ≤ ∑ d ∈ Finset.range K, f d :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  rw [hd]
  exact hf d m (by omega) hm1 A hd k s hs

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable (R : Rooting T)

/-- The lower edge at a vertex with two edges that is not the root. -/
def low (v : R.Coord) : R.Coord := if h : (R.children v.1).Nonempty then h.choose else v

variable {R}

theorem par_low {v : R.Coord} (h : (R.star v.1).card = 2) : R.par (R.low v).1 = v.1 := by
  have h1 : (R.children v.1).Nonempty := by
    rw [R.star_eq v, Finset.card_insert_of_notMem (R.self_notMem_children v)] at h
    exact Finset.card_pos.1 (by omega)
  rw [low, dite_eq_left h1]
  exact R.mem_children.1 h1.choose_spec

variable (R)

/-- The coordinates that belong to leaves. -/
def leaves : Finset R.Coord := Finset.univ.filter fun c => (R.star c.1).card = 1

/-- The cut with the retained vertices `Ret K Δ ϱ` and the donors `Dn`. The labels at the leaves have type `A` if `two`
holds. -/
def cut (K Δ ϱ : ℕ) (Dn : Finset R.Coord) (two : Prop) : R.Cut where
  S := R.Ret K Δ ϱ
  pc := R.pc (R.Ret K Δ ϱ) Δ
  Dn := Dn
  ch := R.low
  EA := if two then R.leaves else ∅

/-- The conditions on the cut, the donors and the leaves next to retained vertices. In all three lists of vertices that
have to be repaired there are few vertices. -/
structure CutData (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (K Δ ϱ : ℕ) (Dn : Finset R.Coord) (two lt : Prop)
    (Y : Finset (Fin (m + 1))) (lf : Fin (m + 1) → R.Coord) (τ β : ℝ) : Prop where
  root : (R.star R.root).card ≠ 1
  lt_Δ : ϱ < Δ
  dn_end : ∀ d ∈ Dn, ∀ w, d ∈ R.star w → (R.star w).card ≠ 1 → ∃ v ∈ R.Ret K Δ ϱ, v.1 = w
  par_inj : ∀ d ∈ Dn, ∀ d' ∈ Dn, R.par d.1 = R.par d'.1 → d = d'
  leaf : ∀ d ∈ Dn, ∀ w, d ∈ R.star w → (R.star w).card = 1 → lt
  lt_two : lt → two
  lf_spec : ∀ v ∈ Y, R.par (lf v).1 = v ∧ (R.star (lf v).1).card = 1 ∧ F (lf v).1 = {0} ∧ (R.star v).card ≠ 1
  card_Dn_le : (Dn.card : ℝ) ≤ τ * m
  le_card_Dn : τ * m / 2 ≤ Dn.card
  bad_le : ((Finset.univ.filter fun v => F v ≠ {0} ∨ ((R.star v).card = 1 ∧ ¬ two) ∨ ((R.star v).card ≠ 1 ∧
    ((¬ ∃ c ∈ R.Ret K Δ ϱ, c.1 = v) ∨ (lt ∧ v ∉ Y)))).card : ℝ) + Z.card ≤ β * m

variable {R}

theorem card_leaves (h : (R.star R.root).card ≠ 1) : R.leaves.card = numDegree T 1 := by
  rw [leaves, numDegree]
  refine Finset.card_bij (fun c _ => c.1) (fun c hc => ?_) (fun _ _ _ _ h => Subtype.ext h) fun v hv => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [R.degree_eq_card_star]; exact (Finset.mem_filter.1 hc).2⟩
  · have h1 := (Finset.mem_filter.1 hv).2
    rw [R.degree_eq_card_star] at h1
    exact ⟨⟨v, fun h2 => h (h2 ▸ h1)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩

variable {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {K Δ ϱ : ℕ} {Dn : Finset R.Coord} {two lt : Prop}
  {Y : Finset (Fin (m + 1))} {lf : Fin (m + 1) → R.Coord} {τ β : ℝ}

theorem CutData.ok (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β) : (R.cut K Δ ϱ Dn two).Ok K ((K + 1) ^ Δ) where
  star_pc _ hv _ hc := pc_star h.lt_Δ hv hc
  card_ne _ hv := (Finset.mem_filter.1 hv).2.1
  card_le _ hv := (Finset.mem_filter.1 hv).2.2.1
  fibre q := card_pc_le q
  ch_par _ _ hv := par_low hv
  dn_end := h.dn_end
  par_inj := h.par_inj

/-- Few vertices are not settled at the beginning. -/
theorem CutData.card_bad_le (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β) (Qs : Finset (R.cut K Δ ϱ Dn two).Row) :
    (Cut.bad (R.cut K Δ ϱ Dn two) Qs lt F Y).card ≤ (Finset.univ.filter fun v => F v ≠ {0} ∨
      ((R.star v).card = 1 ∧ ¬ two) ∨ ((R.star v).card ≠ 1 ∧
        ((¬ ∃ c ∈ R.Ret K Δ ϱ, c.1 = v) ∨ (lt ∧ v ∉ Y)))).card +
      (Finset.univ.filter fun c => (R.cut K Δ ϱ Dn two).rowOf c ∉ Qs).card := by
  refine (Finset.card_le_card (t := (Finset.univ.filter fun v => F v ≠ {0} ∨
      ((R.star v).card = 1 ∧ ¬ two) ∨ ((R.star v).card ≠ 1 ∧
        ((¬ ∃ c ∈ R.Ret K Δ ϱ, c.1 = v) ∨ (lt ∧ v ∉ Y)))) ∪
      (Finset.univ.filter fun c => (R.cut K Δ ϱ Dn two).rowOf c ∉ Qs).image fun c => c.1) fun v hv => ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  by_contra hno
  obtain ⟨h1, h2⟩ := not_or.1 fun h3 => hno (Finset.mem_union.2 h3)
  have h3 := fun h4 => h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)
  obtain ⟨k1, k2⟩ := not_or.1 h3
  obtain ⟨k3, k4⟩ := not_or.1 k2
  have hrow : ∀ c : R.Coord, c.1 = v → (R.cut K Δ ϱ Dn two).rowOf c ∈ Qs := fun c hc => by
    by_contra h5
    exact h2 (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩, hc⟩)
  refine (Finset.mem_filter.1 hv).2 ⟨not_not.1 k1, ?_⟩
  by_cases h5 : (R.star v).card = 1
  · have h6 : two := by by_contra h6; exact k3 ⟨h5, h6⟩
    have h7 : v ≠ R.root := fun h7 => h.root (h7 ▸ h5)
    refine Or.inl ⟨⟨v, h7⟩, rfl, h5, ?_, hrow _ rfl⟩
    change _ ∈ if two then R.leaves else ∅
    rw [ite_eq_left h6]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩
  · obtain ⟨h6, h7⟩ := not_or.1 fun h6 => k4 ⟨h5, h6⟩
    obtain ⟨c, h8, h9⟩ := not_not.1 h6
    exact Or.inr ⟨⟨c, h8, h9, hrow c h9⟩, fun hl => by by_contra h10; exact h7 ⟨hl, h10⟩⟩

end Rooting

end AntimagicTrees
