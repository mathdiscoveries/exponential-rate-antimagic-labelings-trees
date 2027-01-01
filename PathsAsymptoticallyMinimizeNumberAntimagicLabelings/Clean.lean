/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeOk
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SwitchCount
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedMain

/-!
# From the greedy process to the repair

A labeling that the greedy process builds on many pieces is an initial labeling of the repair: the sums at the
retained vertices of the finished pieces are different, they differ from the labels of type `A` at the leaves of
these pieces (`CleanLeaf`) because the types differ, and for every test `(z, J)` with `1 ≤ z ≤ m` and at most `2 B`
offsets in `J` many donors pass it; which donors these are may depend on the test (the beginning of Section 7 of the
written proof).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

/-- Membership in a union, for every instance that decides equality. -/
theorem mem_coe_union {α : Type*} {_ : DecidableEq α} {s t : Finset α} {a : α} (h : a ∈ s ∨ a ∈ t) :
    a ∈ ((s ∪ t : Finset α) : Set α) := Finset.mem_coe.2 (Finset.mem_union.2 h)

/-- A list of at most `n` elements runs through a given set of at most `n` elements. -/
theorem exists_list {α : Type*} [Inhabited α] {n : ℕ} (s : Finset α) (hs : s.card ≤ n) :
    ∃ h : Fin n → α, ∀ a ∈ s, ∃ i, h i = a := by
  refine ⟨fun i => if hi : (i : ℕ) < s.card then (s.equivFin.symm ⟨i, hi⟩ : α) else default, fun a ha => ?_⟩
  have h1 := (s.equivFin ⟨a, ha⟩).2
  refine ⟨⟨s.equivFin ⟨a, ha⟩, h1.trans_le hs⟩, ?_⟩
  simp only [h1, dite_true, Fin.eta, Equiv.symm_apply_apply]

namespace Rooting

variable {R : Rooting T}

theorem sm_eq_pv (L : R.Coord ≃ Fin m) (v : Fin (m + 1)) : R.sm L v = pv (R.star v, 0) L := rfl

theorem rst_add_eq_pv (L : R.Coord ≃ Fin m) (v : Fin (m + 1)) (e : R.Coord) (z : ℕ) :
    R.rst L v e + z = pv ((R.star v).erase e, z) L := rfl

theorem lab_add_eq_pv (L : R.Coord ≃ Fin m) (c : R.Coord) (z : ℕ) : R.lab L c + z = pv ({c}, z) L := by
  simp [pv, val, lab]

theorem lab_eq_pv (L : R.Coord ≃ Fin m) (c : R.Coord) : R.lab L c = pv ({c}, 0) L := lab_add_eq_pv L c 0

/-- Two vertices with a common pair of edges are equal. -/
theorem eq_of_two {c c' : R.Coord} (hne : c ≠ c') {v w : Fin (m + 1)} (h1 : c ∈ R.star v) (h2 : c' ∈ R.star v)
    (h3 : c ∈ R.star w) (h4 : c' ∈ R.star w) : v = w := by
  by_contra hvw
  have hcc : c.1 ≠ c'.1 := fun h => hne (Subtype.ext h)
  have d1 := R.depth_par c.1 c.2
  have d2 := R.depth_par c'.1 c'.2
  rcases R.mem_star.1 h1 with a1 | a1 <;> rcases R.mem_star.1 h2 with a2 | a2 <;>
    rcases R.mem_star.1 h3 with a3 | a3 <;> rcases R.mem_star.1 h4 with a4 | a4
  all_goals first
    | exact hcc (a1.trans a2.symm)
    | exact hcc (a3.trans a4.symm)
    | exact hvw (a1.symm.trans a3)
    | exact hvw (a2.symm.trans a4)
    | (have e1 := congrArg R.depth a1
       have e2 := congrArg R.depth a2
       have e3 := congrArg R.depth a3
       have e4 := congrArg R.depth a4
       omega)

theorem star_injective {v w : Fin (m + 1)} (hv : (R.star v).card ≠ 1) (h0 : (R.star v).Nonempty)
    (h : R.star v = R.star w) : v = w := by
  have h1 : 1 < (R.star v).card := by have := Finset.card_pos.2 h0; omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.1 h1
  exact eq_of_two hab ha hb (h ▸ ha) (h ▸ hb)

namespace Cut

variable {G : R.Cut} {K r₀ : ℕ} {g : Fin m → Fin m → ℝ} {α ξ : ℝ} {N B : ℕ}

/-- A leaf whose label has type `A`, in a finished piece. -/
def CleanLeaf (G : R.Cut) (Qs : Finset G.Row) (v : Fin (m + 1)) : Prop :=
  ∃ c : R.Coord, c.1 = v ∧ (R.star v).card = 1 ∧ c ∈ G.EA ∧ G.rowOf c ∈ Qs

/-- A retained vertex in a finished piece. -/
def CleanSum (G : R.Cut) (Qs : Finset G.Row) (v : Fin (m + 1)) : Prop := ∃ c ∈ G.S, c.1 = v ∧ G.rowOf c ∈ Qs

theorem CleanSum.card_ne (h : G.Ok K r₀) {Qs : Finset G.Row} {v : Fin (m + 1)} (hv : CleanSum G Qs v) :
    (R.star v).card ≠ 1 := by
  obtain ⟨c, h1, rfl, -⟩ := hv
  exact h.card_ne c h1

theorem CleanSum.nonempty {Qs : Finset G.Row} {v : Fin (m + 1)} (hv : CleanSum G Qs v) : (R.star v).Nonempty := by
  obtain ⟨c, h1, rfl, -⟩ := hv
  exact ⟨c, mem_star_self c⟩

variable {ω : Fin N → Ty} {Qs : Finset G.Row} {a : ℝ} {L₀ : R.Coord ≃ Fin m}

theorem form_label (c : R.Coord) : (({c}, 0) : Finset R.Coord × ℕ) ∈ (G.model g α ξ N B).forms (G.rowOf c) :=
  mem_forms.2 ⟨mem_sets.2 (Or.inl ⟨c, rfl, rfl⟩), rfl⟩

theorem form_sum {v : R.Coord} (hv : v ∈ G.S) :
    ((R.star v.1, 0) : Finset R.Coord × ℕ) ∈ (G.model g α ξ N B).forms (G.rowOf v) :=
  mem_forms.2 ⟨mem_sets.2 (Or.inr (Or.inl ⟨v, hv, rfl, rfl⟩)), rfl⟩

theorem form_rest {d : R.Coord} (hd : d ∈ G.Dn) {w : Fin (m + 1)} (hw : d ∈ R.star w) (hw1 : (R.star w).card ≠ 1) :
    (((R.star w).erase d, 0) : Finset R.Coord × ℕ) ∈ (G.model g α ξ N B).forms (G.rowOf d) :=
  mem_forms.2 ⟨mem_sets.2 (Or.inr (Or.inr ⟨d, hd, rfl, mem_rests.2 ⟨w, hw, hw1, rfl⟩⟩)), rfl⟩

section Init

variable (hin : (G.model g α ξ N B).Init ω Qs a L₀)
include hin

theorem ty_sum (h : G.Ok K r₀) {v : Fin (m + 1)} (hv : CleanSum G Qs v) : tyAt ω (R.sm L₀ v) = Ty.U := by
  have h0 := hv.card_ne h
  obtain ⟨c, h1, rfl, h2⟩ := hv
  have h3 := (hin.vld _ h2).2 _ (form_sum h1)
  simp only [model, h0, ite_false] at h3
  exact h3

theorem ty_leaf {v : Fin (m + 1)} (hv : CleanLeaf G Qs v) : tyAt ω (R.sm L₀ v) = Ty.A := by
  obtain ⟨c, rfl, h0, h1, h2⟩ := hv
  have h3 := (hin.vld _ h2).2 _ (form_label c)
  have h4 : ({c} : Finset R.Coord) ⊆ G.EA := Finset.singleton_subset_iff.2 h1
  simp only [model, Finset.card_singleton, h4, ite_true] at h3
  rw [sm_eq_pv, star_eq_of_card (mem_star_self c) h0]
  exact h3

/-- The sums at the retained vertices of the finished pieces are different. -/
theorem sm_inj (h : G.Ok K r₀) {v w : Fin (m + 1)} (hv : CleanSum G Qs v) (hw : CleanSum G Qs w)
    (hvw : R.sm L₀ v = R.sm L₀ w) : v = w := by
  have k1 := hv.card_ne h
  have k2 := hw.card_ne h
  have k3 := hv.nonempty
  obtain ⟨c, h1, rfl, h2⟩ := hv
  obtain ⟨c', h3, rfl, h4⟩ := hw
  have l1 : (G.model g α ξ N B).lab (R.star c.1, 0) = false := by simp [model, k1]
  have l2 : (G.model g α ξ N B).lab (R.star c'.1, 0) = false := by simp [model, k2]
  by_cases h5 : G.rowOf c = G.rowOf c'
  · have h7 : ((R.star c'.1, 0) : Finset R.Coord × ℕ) ∈ (G.model g α ξ N B).forms (G.rowOf c) := by
      rw [h5]; exact form_sum h3
    have h6 := (hin.vld _ h2).1 (Finset.mem_coe.2 (form_sum h1)) (Finset.mem_coe.2 h7) (by exact hvw)
    exact star_injective k1 k3 (Prod.ext_iff.1 h6).1
  · exact absurd hvw (hin.sep _ h2 _ h4 h5 _ (form_sum h1) _ (form_sum h3) (l1.trans l2.symm))

omit hin in
/-- At most two edges have a given nonempty set of other edges at an end. -/
theorem card_of_rest (D : Finset R.Coord) {s : Finset R.Coord} (hs : s.Nonempty) :
    (D.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).erase d = s).card ≤ 2 := by
  obtain ⟨c, hc⟩ := hs
  have h1 : (D.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).erase d = s) ⊆
      ({c.1, R.par c.1} : Finset (Fin (m + 1))).biUnion fun w =>
        D.filter fun d => d ∈ R.star w ∧ (R.star w).erase d = s := by
    intro d hd
    obtain ⟨h2, w, h3, h4⟩ := Finset.mem_filter.1 hd
    have h5 : c ∈ R.star w := Finset.mem_of_mem_erase (h4 ▸ hc)
    exact Finset.mem_biUnion.2 ⟨w, mem_star_iff.1 h5, Finset.mem_filter.2 ⟨h2, h3, h4⟩⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => ?_).trans
    ((mul_one _).trans_le Finset.card_le_two))
  refine Finset.card_le_one.2 fun d hd d' hd' => ?_
  obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hd
  obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hd'
  by_contra hne
  have h6 : d ∈ (R.star w).erase d' := Finset.mem_erase.2 ⟨hne, h2⟩
  rw [h5, ← h3] at h6
  exact Finset.notMem_erase _ _ h6

/-- A value is the sum at an end without the donor for at most eight donors. -/
theorem sep_donors (f : ℕ) : ((G.Dn.filter fun d => G.rowOf d ∈ Qs).filter fun d =>
    ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d = f).card ≤ 8 := by
  obtain ⟨D, hD⟩ : ∃ D, D = G.Dn.filter fun d => G.rowOf d ∈ Qs := ⟨_, rfl⟩
  rw [← hD]
  -- the donors for which the form is a label or not
  have key : ∀ b : Bool, (D.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d = f ∧
      decide (((R.star w).erase d).card = 1) = b).card ≤ 2 := by
    intro b
    by_cases h0 : (D.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d = f ∧
      decide (((R.star w).erase d).card = 1) = b).Nonempty
    · obtain ⟨d, hd⟩ := h0
      obtain ⟨h1, w, h2, h3, h4, h5⟩ := Finset.mem_filter.1 hd
      rw [hD] at h1
      obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h1
      have hne : ((R.star w).erase d).Nonempty := rests_nonempty (mem_rests.2 ⟨w, h2, h3, rfl⟩)
      refine (Finset.card_le_card fun d' hd' => ?_).trans (card_of_rest D hne)
      obtain ⟨k1, w', k2, k3, k4, k5⟩ := Finset.mem_filter.1 hd'
      refine Finset.mem_filter.2 ⟨k1, w', k2, ?_⟩
      rw [hD] at k1
      obtain ⟨k6, k7⟩ := Finset.mem_filter.1 k1
      have hval : pv ((R.star w').erase d', 0) L₀ = pv ((R.star w).erase d, 0) L₀ := by
        rw [← rst_add_eq_pv, ← rst_add_eq_pv, k4, h4]
      by_cases h8 : G.rowOf d' = G.rowOf d
      · have h9 := (hin.vld _ k7).1 (Finset.mem_coe.2 (form_rest k6 k2 k3))
          (Finset.mem_coe.2 (h8 ▸ form_rest h6 h2 h3)) hval
        exact (Prod.ext_iff.1 h9).1
      · exact absurd hval (hin.sep _ k7 _ h7 h8 _ (form_rest k6 k2 k3) _ (form_rest h6 h2 h3) (k5.trans h5.symm))
    · rw [Finset.not_nonempty_iff_eq_empty.1 h0]; simp
  refine (Finset.card_le_card (t := (D.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d = f ∧
      decide (((R.star w).erase d).card = 1) = true) ∪ (D.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧
      R.rst L₀ w d = f ∧ decide (((R.star w).erase d).card = 1) = false)) fun d hd => ?_).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add (key true) (key false)).trans (by norm_num)))
  obtain ⟨h1, w, h2, h3, h4⟩ := Finset.mem_filter.1 hd
  cases h5 : decide (((R.star w).erase d).card = 1)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, w, h2, h3, h4, h5⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, w, h2, h3, h4, h5⟩)

/-- A donor that passes a test of the typed model passes the test of the repair. The old sums `Vs` have type `U`, the
old labels at leaves have type `A`. -/
theorem passes_of_pass (h : G.Ok K r₀) (hN : (K + 2) * m ≤ N) (hroot : (R.star R.root).card ≠ 1)
    {Vs Vl : Finset ℕ} (hVs : ∀ x ∈ Vs, tyAt ω x = Ty.U ∧ x < N) (hVl : ∀ x ∈ Vl, tyAt ω x = Ty.A ∧ x < N)
    {z : Fin m} {l : Fin (2 * B) → Fin (N + 1)} {J : Finset ℕ}
    (hl : ∀ j ∈ J, j ≤ N → ∃ i, (l i : ℕ) = j) (d : {d // d ∈ G.Dn})
    (hp : (G.model g α ξ N B).Pass ω (z, l) d L₀) : R.Passes L₀ Vs Vl ((z : ℕ) + 1) J d.1 := by
  obtain ⟨p1', p2, p3⟩ := hp
  have p1 : ∀ p q, p ∈ (G.model g α ξ N B).forms (G.rowOf d.1) ∨ p ∈ (G.model g α ξ N B).ext (z, l) d →
      q ∈ (G.model g α ξ N B).forms (G.rowOf d.1) ∨ q ∈ (G.model g α ξ N B).ext (z, l) d →
      pv p L₀ = pv q L₀ → p = q := fun p q h1 h2 h3 =>
    p1' (mem_coe_union h1) (mem_coe_union h2) h3
  have hf : ∀ x ∈ Vs ∪ Vl, tyAt ω x ≠ Ty.H ∧ x < N := fun x hx => by
    rcases Finset.mem_union.1 hx with h1 | h1
    · exact ⟨by rw [(hVs x h1).1]; decide, (hVs x h1).2⟩
    · exact ⟨by rw [(hVl x h1).1]; decide, (hVl x h1).2⟩
  have e1 : ∀ w, d.1 ∈ R.star w → (R.star w).card ≠ 1 → (((R.star w).erase d.1, (z : ℕ) + 1) : Finset R.Coord × ℕ) ∈
      (G.model g α ξ N B).ext (z, l) d := fun w h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, mem_rests.2 ⟨w, h1, h2, rfl⟩, rfl⟩)
  have e2 : ∀ j ∈ J, j ≠ 0 → j ≤ N → (({d.1}, j) : Finset R.Coord × ℕ) ∈ (G.model g α ξ N B).ext (z, l) d := by
    intro j hj h1 h2
    obtain ⟨i, hi⟩ := hl j hj h2
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, by rw [hi]⟩, h1⟩)
  have e3 : ∀ w, d.1 ∈ R.star w → (R.star w).card ≠ 1 → R.rst L₀ w d.1 + ((z : ℕ) + 1) ≤ N := by
    intro w h1 h2
    obtain ⟨v, hv, rfl⟩ := h.dn_end d.1 d.2 w h1 h2
    have h3 : R.rst L₀ v.1 d.1 ≤ K * m := by
      refine (Finset.sum_le_card_nsmul _ _ m fun c _ => lab_le L₀ c).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans (h.card_le v hv))
    have h4 := z.2
    have h5 : (K + 2) * m = K * m + 2 * m := by ring
    omega
  have fd : (({d.1}, 0) : Finset R.Coord × ℕ) ∈ (G.model g α ξ N B).forms (G.rowOf d.1) := form_label d.1
  have hnot : ∀ w, ({d.1} : Finset R.Coord) ≠ (R.star w).erase d.1 := fun w h1 =>
    Finset.notMem_erase d.1 (R.star w) (h1 ▸ Finset.mem_singleton_self _)
  refine ⟨fun h1 => ?_, fun j hj hj0 h1 => ?_, fun w h1 h2 => ⟨fun h3 => ?_, fun h3 => ?_, fun j hj h3 => ?_⟩,
    fun w w' h1 h2 h3 h4 => ?_⟩
  · have h2 := (p2 _ fd).2 rfl
    rw [← lab_eq_pv] at h2
    exact h2 (hVs _ h1).1
  · by_cases h2 : j ≤ N
    · have h3 := p3 _ (e2 j hj hj0 h2)
      rw [← lab_add_eq_pv] at h3
      exact (hf _ h1).1 h3
    · have := (hf _ h1).2
      omega
  · have h4 := p3 _ (e1 w h1 h2)
    rw [← rst_add_eq_pv] at h4
    exact (hf _ h3).1 h4
  · have h4 := p1 _ _ (Or.inr (e1 w h1 h2))
      (Or.inl fd) (h3.trans (lab_eq_pv _ _))
    exact hnot w (Prod.ext_iff.1 h4).1.symm
  · by_cases h5 : j ≤ N
    · by_cases h6 : j = 0
      · subst h6
        have h4 := p1 _ _ (Or.inr (e1 w h1 h2))
          (Or.inl fd) (h3.symm.trans (lab_add_eq_pv _ _ _))
        exact hnot w (Prod.ext_iff.1 h4).1.symm
      · have h4 := p1 _ _ (Or.inr (e1 w h1 h2))
          (Or.inr (e2 j hj h6 h5)) (h3.symm.trans (lab_add_eq_pv _ _ _))
        exact hnot w (Prod.ext_iff.1 h4).1.symm
    · have h6 := e3 w h1 h2
      have h7 := lab_pos L₀ d.1
      omega
  · have pos : ∀ w w', d.1 ∈ R.star w → d.1 ∈ R.star w' → w ≠ w' → (R.star w).card = 1 → (R.star w').card ≠ 1 := by
      intro w w' h1 h2 h3 h5 h6
      have aux : ∀ v, d.1 ∈ R.star v → (R.star v).card = 1 → v = d.1.1 := by
        intro v k1 k2
        have k3 : v ≠ R.root := fun k4 => hroot (k4 ▸ k2)
        have k4 : (⟨v, k3⟩ : R.Coord) ∈ R.star v := mem_star_self ⟨v, k3⟩
        rw [star_eq_of_card k1 k2, Finset.mem_singleton] at k4
        rw [← k4]
      exact h3 ((aux w h1 h5).trans (aux w' h2 h6).symm)
    by_cases h5 : (R.star w).card = 1
    · have h6 := rst_pos (L := L₀) h2 (pos w w' h1 h2 h3 h5)
      rw [rst_of_card h1 h5] at h4
      omega
    · by_cases h6 : (R.star w').card = 1
      · have h7 := rst_pos (L := L₀) h1 h5
        rw [rst_of_card h2 h6] at h4
        omega
      · have h7 := p1 _ _ (Or.inl (form_rest d.2 h1 h5))
          (Or.inl (form_rest d.2 h2 h6)) h4
        have h8 : (R.star w).erase d.1 = (R.star w').erase d.1 := (Prod.ext_iff.1 h7).1
        obtain ⟨c, hc⟩ := rests_nonempty (mem_rests.2 ⟨w, h1, h5, rfl⟩)
        have hc' := h8 ▸ hc
        exact h3 (eq_of_two (Finset.ne_of_mem_erase hc) (Finset.mem_of_mem_erase hc) h1 (Finset.mem_of_mem_erase hc') h2)

/-- **The initial labeling of the repair.** -/
theorem exists_src (h : G.Ok K r₀) (hN : (K + 2) * m ≤ N) (hm : 1 ≤ m) (hroot : (R.star R.root).card ≠ 1) {lt : Prop}
    (hlt : ∀ d ∈ G.Dn, ∀ w, d ∈ R.star w → (R.star w).card = 1 → lt)
    {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} (hZ : ∀ z ∈ Z, m < z) {M : Finset R.Coord} {D : Finset (Fin (m + 1))}
    (hF : ∀ v ∈ D, F v = {0})
    (hD : ∀ v ∈ D, CleanLeaf G Qs v ∨ CleanSum G Qs v ∧ R.sm L₀ v ∉ Z ∧ (lt → ∀ e ∈ M, R.sm L₀ v ≠ R.lab L₀ e))
    {p : ℕ} (hp : (p : ℝ) ≤ a) :
    ∃ Dn Vs Vl, R.Src lt B Dn Vs Vl L₀ p ∧ R.State lt B F Z M Vs Vl L₀ L₀ D 0 := by
  have hty : ∀ v ∈ D, ((R.star v).card = 1 → CleanLeaf G Qs v) ∧ ((R.star v).card ≠ 1 → CleanSum G Qs v ∧
      R.sm L₀ v ∉ Z ∧ (lt → ∀ e ∈ M, R.sm L₀ v ≠ R.lab L₀ e)) := by
    intro v hv
    rcases hD v hv with h1 | h1
    · exact ⟨fun _ => h1, fun h2 => absurd h1.choose_spec.2.1 h2⟩
    · exact ⟨fun h2 => absurd h2 (h1.1.card_ne h), fun _ => h1⟩
  have hleafval : ∀ v, CleanLeaf G Qs v → ∃ c : R.Coord, c.1 = v ∧ R.star v = {c} ∧ R.sm L₀ v = R.lab L₀ c := by
    rintro v ⟨c, rfl, h1, -, -⟩
    have h2 := star_eq_of_card (mem_star_self c) h1
    exact ⟨c, rfl, h2, by rw [sm, h2, Finset.sum_singleton]⟩
  have hKN : K * m < N := lt_of_lt_of_le (by have : (K + 2) * m = K * m + 2 * m := by ring
                                             omega) hN
  have hsum_lt : ∀ v, CleanSum G Qs v → R.sm L₀ v < N := by
    rintro v ⟨c, h1, rfl, -⟩
    refine lt_of_le_of_lt ((Finset.sum_le_card_nsmul _ _ m fun c _ => lab_le L₀ c).trans ?_) hKN
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.card_le c h1)
  have hleaf_lt : ∀ v, CleanLeaf G Qs v → R.sm L₀ v < N ∧ R.sm L₀ v ≤ m := by
    intro v h1
    obtain ⟨c, h2, h3, h4⟩ := hleafval v h1
    have h5 := lab_le L₀ c
    have h6 : (K + 2) * m = K * m + 2 * m := by ring
    omega
  obtain ⟨Vs, hVs⟩ : ∃ Vs, Vs = (D.filter fun v => (R.star v).card ≠ 1).image (R.sm L₀) := ⟨_, rfl⟩
  obtain ⟨Vl, hVl⟩ : ∃ Vl, Vl = (D.filter fun v => (R.star v).card = 1).image (R.sm L₀) := ⟨_, rfl⟩
  have hVs1 : ∀ x ∈ Vs, tyAt ω x = Ty.U ∧ x < N := by
    intro x hx
    rw [hVs] at hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    have h3 := ((hty v h1).2 h2).1
    exact ⟨ty_sum hin h h3, hsum_lt v h3⟩
  have hVl1 : ∀ x ∈ Vl, tyAt ω x = Ty.A ∧ x < N := by
    intro x hx
    rw [hVl] at hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    have h3 := (hty v h1).1 h2
    exact ⟨ty_leaf hin h3, (hleaf_lt v h3).1⟩
  -- all sums at settled vertices are different
  have hinj : ∀ v ∈ D, ∀ w ∈ D, R.sm L₀ v = R.sm L₀ w → v = w := by
    intro v hv w hw hvw
    rcases hD v hv with h1 | h1 <;> rcases hD w hw with h2 | h2
    · obtain ⟨c, h3, -, h4⟩ := hleafval v h1
      obtain ⟨c', h5, -, h6⟩ := hleafval w h2
      rw [h4, h6] at hvw
      rw [← h3, ← h5, lab_inj hvw]
    · have h3 := ty_leaf hin h1
      rw [hvw, ty_sum hin h h2.1] at h3
      exact absurd h3 (by decide)
    · have h3 := ty_leaf hin h2
      rw [← hvw, ty_sum hin h h1.1] at h3
      exact absurd h3 (by decide)
    · exact sm_inj hin h h1.1 h2.1 hvw
  refine ⟨G.Dn.filter fun d => G.rowOf d ∈ Qs, Vs, Vl, ⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact fun d hd d' hd' => h.par_inj d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1
  · exact fun d hd => hlt d (Finset.mem_filter.1 hd).1
  · exact fun f => sep_donors hin f
  · intro z hz1 hz2 J hJ
    obtain ⟨l, hl⟩ := exists_list (J.filter (· ≤ N)) ((Finset.card_filter_le _ _).trans hJ)
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    have h1 := hin.many (⟨z', by omega⟩, fun i => ⟨min (l i) N, by omega⟩)
    have h2 := hp.trans h1
    have h3 := (Nat.cast_le (α := ℝ)).1 h2
    refine h3.trans (Finset.card_le_card_of_injOn (fun g' => g'.1) (fun d hd => ?_) fun x _ y _ hxy => Subtype.ext hxy)
    obtain ⟨h4, h5⟩ := of_mem_filter (Finset.mem_coe.1 hd)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨d.2, h4⟩, ?_⟩)
    refine passes_of_pass hin h hN hroot hVs1 hVl1 (z := ⟨z', by omega⟩) (l := fun i => ⟨min (l i) N, by omega⟩)
      (fun j hj hjN => ?_) d h5
    obtain ⟨i, hi⟩ := hl j (Finset.mem_filter.2 ⟨hj, hjN⟩)
    exact ⟨i, by simp only [hi]; omega⟩
  · intro v hv w hw a ha b hb hab
    rw [hF v hv, Finset.mem_singleton] at ha
    rw [hF w hw, Finset.mem_singleton] at hb
    subst ha hb
    exact ⟨hinj v hv w hw hab, rfl⟩
  · intro v hv a ha
    rw [hF v hv, Finset.mem_singleton] at ha
    subst ha
    rcases hD v hv with h1 | h1
    · exact fun h2 => absurd (hZ _ h2) (by have := (hleaf_lt v h1).2; omega)
    · exact h1.2.1
  · intro hl e he v hv a ha hab
    rw [hF v hv, Finset.mem_singleton] at ha
    subst ha
    rcases hD v hv with h1 | h1
    · obtain ⟨c, h2, h3, h4⟩ := hleafval v h1
      rw [add_zero, h4] at hab
      rw [h3, lab_inj hab]
    · exact absurd hab (h1.2.2 hl e he)
  · refine ⟨∅, by simp, fun w hw b hb => ?_⟩
    rw [hF w hw, Finset.mem_singleton] at hb
    subst hb
    by_cases h1 : (R.star w).card = 1
    · exact Or.inr ⟨rfl, h1, hVl ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, h1⟩)⟩
    · refine Or.inl (Finset.mem_union_left _ ?_)
      rw [add_zero, hVs]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, h1⟩)
  · exact ⟨∅, by simp, fun _ _ => rfl⟩

end Init

end Cut

end Rooting

end AntimagicTrees
