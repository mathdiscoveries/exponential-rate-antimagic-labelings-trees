/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SwitchState

/-!
# The repair

The vertices that are not settled in an initial labeling are settled one after the other. A vertex `v` whose
sum may clash with the label of a marked edge is settled by one exchange at a leaf next to `v`. Every other
vertex takes two exchanges. The first one, at an edge that meets the edge at `v` in one end, makes the two
ends of the edge at `v` ready, and the second one settles both ends. If `p` donors pass each test, every exchange has
at least `p' = p - 64 B² (k + K₀)` partners, for `k` exchanges and the bound `K₀` in `RepairData`. So if `p' > 0`, the
initial labelings are at most `(m / p') ^ k` times as many as the good ones.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable (R : Rooting T)

/-- The labelings that are reached after `k` exchanges with the settled vertices `D`. -/
def Reach (lt : Prop) (B : ℕ) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (M : Finset R.Coord) (p : ℕ)
    (S : Finset (R.Coord ≃ Fin m)) (D : Finset (Fin (m + 1))) (k : ℕ) : Finset (R.Coord ≃ Fin m) :=
  Finset.univ.filter fun L => ∃ L₀ ∈ S, ∃ Dn Vs Vl, R.Src lt B Dn Vs Vl L₀ p ∧ R.State lt B F Z M Vs Vl L₀ L D k

variable {R} {lt : Prop} {B : ℕ} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {M : Finset R.Coord}
  {D : Finset (Fin (m + 1))} {k p : ℕ} {S : Finset (R.Coord ≃ Fin m)}

theorem mem_star_self (c : R.Coord) : c ∈ R.star c.1 := R.mem_star.2 (Or.inl rfl)

theorem mem_star_par (c : R.Coord) : c ∈ R.star (R.par c.1) := R.mem_star.2 (Or.inr rfl)

/-- The conditions on the data that do not change during the repair. -/
structure RepairData (R : Rooting T) (B : ℕ) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (M : Finset R.Coord)
    (K : ℕ) : Prop where
  one_le_B : 1 ≤ B
  card_le : ∀ v, (F v).card ≤ B
  lt_Z : ∀ z ∈ Z, m < z
  bound : M.card + Z.card + (Finset.univ.filter fun v => F v ≠ {0}).card + 1 ≤ K

/-- The exchange at a leaf next to `v`. -/
theorem reach_leaf {K K₀ : ℕ} (h : R.RepairData B F Z M K₀) (hk : k + K₀ ≤ K) {v : Fin (m + 1)} {e : R.Coord}
    (he : e ∈ M) (hev : R.par e.1 = v) (hleaf : (R.star e.1).card = 1) (hF : F e.1 = {0}) (hv : (R.star v).card ≠ 1) :
    (p - 64 * B ^ 2 * K) * (R.Reach lt B F Z M p S D k).card ≤ m * (R.Reach lt B F Z M p S (insert v D) (k + 1)).card := by
  refine card_switch_le e _ _ _ fun L hL => ?_
  obtain ⟨L₀, hL₀, Dn, Vs, Vl, hs, hst⟩ := (Finset.mem_filter.1 hL).2
  have hvs : e ∈ R.star v := hev ▸ mem_star_par e
  refine (hst.step hs h.one_le_B h.card_le h.lt_Z (K := K) (by have := h.bound; omega) he {v, e.1}
    (fun w hw => ?_) (fun w hw w' hw' a ha b hb hab => ?_) ∅ (by simp)).trans (Finset.card_le_card fun d hd => ?_)
  · rcases Finset.mem_insert.1 hw with h1 | h1
    · rw [h1]; exact hvs
    · rw [Finset.mem_singleton.1 h1]; exact mem_star_self e
  · have h2 := rst_pos (L := L) hvs hv
    have h3 := rst_of_card (L := L) (mem_star_self e) hleaf
    rcases Finset.mem_insert.1 hw with h1 | h1 <;> rcases Finset.mem_insert.1 hw' with h1' | h1'
    · subst h1; subst h1'
      exact ⟨rfl, by omega⟩
    · rw [Finset.mem_singleton] at h1'
      rw [h1', hF, Finset.mem_singleton] at hb
      rw [h1, h1'] at hab
      omega
    · rw [Finset.mem_singleton] at h1
      rw [h1, hF, Finset.mem_singleton] at ha
      rw [h1, h1'] at hab
      omega
    · rw [Finset.mem_singleton] at h1 h1'
      subst h1; subst h1'
      exact ⟨rfl, by omega⟩
  · obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 hd
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, L₀, hL₀, Dn, Vs, Vl, hs,
      h1.mono (fun w hw => ?_) le_rfl⟩⟩
    by_cases h2 : e ∈ R.star w
    · refine Finset.mem_union_right _ ?_
      rcases R.mem_star.1 h2 with h3 | h3
      · rw [← h3]; simp
      · rw [← h3, hev]; simp
    · rcases Finset.mem_insert.1 hw with h3 | h3
      · exact absurd (h3 ▸ hvs) h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h3, h2⟩)

/-- Every edge meets another edge in exactly one end if there are two edges. -/
theorem exists_helper (hm : 2 ≤ m) (e : R.Coord) :
    ∃ (e' : R.Coord) (s r t : Fin (m + 1)), e' ≠ e ∧ s ≠ r ∧ (∀ v, e ∈ R.star v ↔ v = s ∨ v = r) ∧
      (∀ v, e' ∈ R.star v ↔ v = s ∨ v = t) ∧ e ∉ R.star t ∧ e' ∉ R.star r := by
  have h1 : ((Finset.univ : Finset R.Coord).erase e).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, R.card_coord]
    omega
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ (fun c : R.Coord => R.depth c.1) h1
  have hce := Finset.ne_of_mem_erase hc
  have hce' : c.1 ≠ e.1 := fun h => hce (Subtype.ext h)
  have hpe := R.par_ne e.2
  have hpc := R.par_ne c.2
  have hde := R.depth_par _ e.2
  have hdc := R.depth_par _ c.2
  by_cases hroot : R.par c.1 = R.par e.1
  · refine ⟨c, R.par e.1, e.1, c.1, hce, hpe, fun v => ?_, fun v => ?_, fun h => ?_, fun h => ?_⟩
    · rw [R.mem_star]; constructor <;> rintro (h | h) <;> simp [h]
    · rw [R.mem_star, hroot]; constructor <;> rintro (h | h) <;> simp [h]
    · rcases R.mem_star.1 h with h | h
      · exact hce' h.symm
      · exact hpc (hroot.trans h)
    · rcases R.mem_star.1 h with h | h
      · exact hce' h
      · exact hpe (hroot.symm.trans h)
  · by_cases h2 : R.par c.1 = R.root
    · -- then the parent of `e` is not the root, and is closer to the root than `e`
      have h3 : R.par e.1 ≠ R.root := fun h => hroot (h2.trans h.symm)
      have h4 := hmin ⟨R.par e.1, h3⟩ (Finset.mem_erase.2 ⟨fun h => hpe (congrArg Subtype.val h), Finset.mem_univ _⟩)
      have hdp := R.depth_par _ h3
      refine ⟨⟨R.par e.1, h3⟩, R.par e.1, e.1, R.par (R.par e.1), fun h => hpe (congrArg Subtype.val h), hpe,
        fun v => ?_, fun v => ?_, fun h => ?_, fun h => ?_⟩
      · rw [R.mem_star]; constructor <;> rintro (h | h) <;> simp [h]
      · rw [R.mem_star]
        constructor <;> rintro (h | h)
        exacts [Or.inl h.symm, Or.inr h.symm, Or.inl h.symm, Or.inr h.symm]
      · rcases R.mem_star.1 h with h | h
        · have := congrArg R.depth h; omega
        · exact R.par_ne h3 h.symm
      · rcases R.mem_star.1 h with h | h
        · exact hpe h
        · have := congrArg R.depth h; simp only at this; omega
    · have h3 : R.par c.1 = e.1 := by
        by_contra h3
        have h4 := hmin ⟨R.par c.1, h2⟩ (Finset.mem_erase.2 ⟨fun h => h3 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        simp only at h4
        omega
      rw [h3] at hdc hpc
      refine ⟨c, e.1, R.par e.1, c.1, hce, hpe.symm, fun v => ?_, fun v => ?_, fun h => ?_, fun h => ?_⟩
      · rw [R.mem_star]; constructor <;> rintro (h | h) <;> simp [h]
      · rw [R.mem_star, h3]; constructor <;> rintro (h | h) <;> simp [h]
      · rcases R.mem_star.1 h with h | h
        · exact hce' h.symm
        · have := congrArg R.depth h; omega
      · rcases R.mem_star.1 h with h | h
        · have := congrArg R.depth h; omega
        · exact hroot h

/-- The two exchanges that settle an arbitrary vertex `v`, an end of the edge `e`. -/
theorem reach_pair {K K₀ : ℕ} (h : R.RepairData B F Z M K₀) (hk : k + 1 + K₀ ≤ K) {v : Fin (m + 1)} {e e' : R.Coord}
    (he : e ∈ M) (he' : e' ∈ M) (hev : e ∈ R.star v) {s r t : Fin (m + 1)} (hne : e' ≠ e) (hsr : s ≠ r)
    (h1 : ∀ v, e ∈ R.star v ↔ v = s ∨ v = r) (h2 : ∀ v, e' ∈ R.star v ↔ v = s ∨ v = t) (h3 : e ∉ R.star t)
    (h4 : e' ∉ R.star r) :
    (p - 64 * B ^ 2 * K) ^ 2 * (R.Reach lt B F Z M p S D k).card ≤
      m ^ 2 * (R.Reach lt B F Z M p S (insert v D) (k + 2)).card := by
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = (D.filter fun v => e' ∉ R.star v) ∪ {t} := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (R.Reach lt B F Z M p S D₁ (k + 1)).filter fun L =>
    ∀ a ∈ F s, ∀ b ∈ F r, R.rst L s e + a ≠ R.rst L r e + b := ⟨_, rfl⟩
  have hes : e ∈ R.star s := (h1 s).2 (Or.inl rfl)
  have her : e ∈ R.star r := (h1 r).2 (Or.inr rfl)
  have hes' : e' ∈ R.star s := (h2 s).2 (Or.inl rfl)
  have hbd := h.bound
  have step1 : (p - 64 * B ^ 2 * K) * (R.Reach lt B F Z M p S D k).card ≤ m * P.card := by
    refine card_switch_le e' _ _ _ fun L hL => ?_
    obtain ⟨L₀, hL₀, Dn, Vs, Vl, hs, hst⟩ := (Finset.mem_filter.1 hL).2
    refine (hst.step hs h.one_le_B h.card_le h.lt_Z (K := K) (by omega) he' {t} (fun w hw => ?_)
      (fun w hw w' hw' a ha b hb hab => ?_)
      (Finset.image₂ (fun a b => R.rst L r e + b + R.lab L e' - R.rst L s e - a) (F s) (F r)) ?_).trans
      (Finset.card_le_card fun d hd => ?_)
    · rw [Finset.mem_singleton.1 hw]
      exact (h2 t).2 (Or.inr rfl)
    · rw [Finset.mem_singleton] at hw hw'
      subst hw; subst hw'
      exact ⟨rfl, by omega⟩
    · refine (Finset.card_image₂_le _ _ _).trans ?_
      rw [pow_two]
      exact Nat.mul_le_mul (h.card_le s) (h.card_le r)
    · obtain ⟨-, k1, k2, k3⟩ := Finset.mem_filter.1 hd
      rw [hP]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        L₀, hL₀, Dn, Vs, Vl, hs, hD₁ ▸ k1⟩, fun a ha b hb hab => k2 ?_⟩⟩
      have hds := k3 e he s hes
      have hdr := k3 e he r her
      have hde : d ≠ e := fun h => hds (h ▸ hes)
      have l1 := sm_swp_left (L := L) hes' hds
      have l2 := sm_eq (L := L) hes'
      have l3 := sm_eq (L := L) hes
      have l4 := sm_eq (L := R.swp e' d L) hes
      rw [lab_swp_of_ne hne.symm hde.symm] at l4
      have l5 : R.rst (R.swp e' d L) r e = R.rst L r e := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc' := Finset.mem_of_mem_erase hc
        exact lab_swp_of_ne (ne_of_mem_of_not_mem hc' h4) (ne_of_mem_of_not_mem hc' hdr) L
      rw [l5] at hab
      refine Finset.mem_image₂.2 ⟨a, ha, b, hb, ?_⟩
      omega
  have step2 : (p - 64 * B ^ 2 * K) * P.card ≤ m * (R.Reach lt B F Z M p S (insert v D) (k + 2)).card := by
    refine card_switch_le e _ _ _ fun L hL => ?_
    rw [hP] at hL
    obtain ⟨hL, hrd⟩ := Finset.mem_filter.1 hL
    obtain ⟨L₀, hL₀, Dn, Vs, Vl, hs, hst⟩ := (Finset.mem_filter.1 hL).2
    refine (hst.step hs h.one_le_B h.card_le h.lt_Z (K := K) (by omega) he {s, r} (fun w hw => ?_)
      (fun w hw w' hw' a ha b hb hab => ?_) ∅ (by simp)).trans (Finset.card_le_card fun d hd => ?_)
    · refine (h1 w).2 ?_
      simpa using hw
    · rw [Finset.mem_insert, Finset.mem_singleton] at hw hw'
      rcases hw with hw | hw <;> rcases hw' with hw' | hw' <;> subst hw <;> subst hw'
      · exact ⟨rfl, by omega⟩
      · exact absurd hab (hrd a ha b hb)
      · exact absurd hab.symm (hrd b hb a ha)
      · exact ⟨rfl, by omega⟩
    · obtain ⟨-, k1, -⟩ := Finset.mem_filter.1 hd
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, L₀, hL₀, Dn, Vs, Vl, hs,
        k1.mono (fun w hw => ?_) le_rfl⟩⟩
      by_cases l1 : e ∈ R.star w
      · refine Finset.mem_union_right _ ?_
        simpa using (h1 w).1 l1
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨?_, l1⟩)
        have l2 : w ∈ D := by
          rcases Finset.mem_insert.1 hw with l3 | l3
          · exact absurd (l3 ▸ hev) l1
          · exact l3
        rw [hD₁]
        by_cases l3 : e' ∈ R.star w
        · rcases (h2 w).1 l3 with l4 | l4
          · exact absurd (l4 ▸ hes) l1
          · exact Finset.mem_union_right _ (Finset.mem_singleton.2 l4)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨l2, l3⟩)
  calc _ = (p - 64 * B ^ 2 * K) * ((p - 64 * B ^ 2 * K) * (R.Reach lt B F Z M p S D k).card) := by ring
    _ ≤ (p - 64 * B ^ 2 * K) * (m * P.card) := Nat.mul_le_mul_left _ step1
    _ = m * ((p - 64 * B ^ 2 * K) * P.card) := by ring
    _ ≤ m * (m * (R.Reach lt B F Z M p S (insert v D) (k + 2)).card) := Nat.mul_le_mul_left _ step2
    _ = _ := by ring

/-- A sequence of steps, one for each vertex of `W`. -/
theorem reach_iterate (c q₁ q₂ : ℕ) (W : Finset (Fin (m + 1))) (k₁ : ℕ)
    (h : ∀ v ∈ W, ∀ D k, k + c ≤ k₁ + c * W.card →
      q₁ ^ c * (R.Reach lt B F Z M p S D k).card ≤ q₂ ^ c * (R.Reach lt B F Z M p S (insert v D) (k + c)).card) :
    q₁ ^ (c * W.card) * (R.Reach lt B F Z M p S D k₁).card ≤
      q₂ ^ (c * W.card) * (R.Reach lt B F Z M p S (D ∪ W) (k₁ + c * W.card)).card := by
  have key : ∀ W' ⊆ W, q₁ ^ (c * W'.card) * (R.Reach lt B F Z M p S D k₁).card ≤
      q₂ ^ (c * W'.card) * (R.Reach lt B F Z M p S (D ∪ W') (k₁ + c * W'.card)).card := by
    intro W'
    induction W' using Finset.induction_on with
    | empty => intro _; simp
    | insert v W' hv ih =>
      intro hW
      have h1 := ih ((Finset.subset_insert _ _).trans hW)
      have h2 := Finset.card_le_card hW
      rw [Finset.card_insert_of_notMem hv] at h2 ⊢
      have h3 := Nat.mul_le_mul_left c h2
      have h4 := h v (hW (Finset.mem_insert_self _ _)) (D ∪ W') (k₁ + c * W'.card) (by rw [mul_add] at h3; omega)
      have h5 : k₁ + c * (W'.card + 1) = k₁ + c * W'.card + c := by ring
      rw [Finset.union_insert, h5]
      calc _ = q₁ ^ c * (q₁ ^ (c * W'.card) * (R.Reach lt B F Z M p S D k₁).card) := by ring
        _ ≤ q₁ ^ c * (q₂ ^ (c * W'.card) * (R.Reach lt B F Z M p S (D ∪ W') (k₁ + c * W'.card)).card) :=
            Nat.mul_le_mul_left _ h1
        _ = q₂ ^ (c * W'.card) * (q₁ ^ c * (R.Reach lt B F Z M p S (D ∪ W') (k₁ + c * W'.card)).card) := by ring
        _ ≤ q₂ ^ (c * W'.card) * (q₂ ^ c * _) := Nat.mul_le_mul_left _ h4
        _ = _ := by ring
  exact key W subset_rfl

/-- For every vertex `v` an edge `e₁ v` at `v` and another edge `e₂ v` that meets it in exactly one end, if the tree
has at least two edges. In `repair_card` the vertices in `W₁` are repaired at these edges. -/
theorem exists_marks (hm : 2 ≤ m) : ∃ e₁ e₂ : Fin (m + 1) → R.Coord, ∀ v, e₁ v ∈ R.star v ∧
    ∃ s r t : Fin (m + 1), e₂ v ≠ e₁ v ∧ s ≠ r ∧ (∀ w, e₁ v ∈ R.star w ↔ w = s ∨ w = r) ∧
      (∀ w, e₂ v ∈ R.star w ↔ w = s ∨ w = t) ∧ e₁ v ∉ R.star t ∧ e₂ v ∉ R.star r := by
  have h1 : ∀ v, ∃ e, e ∈ R.star v := by
    intro v
    by_cases hv : v = R.root
    · obtain ⟨c, hc⟩ : (R.children R.root).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have h2 : ∀ c : R.Coord, R.par c.1 ≠ R.root := fun c hc => by
          have := R.mem_children.2 hc
          rw [h] at this
          simp at this
        have h3 : (Finset.univ : Finset R.Coord).Nonempty := by
          rw [← Finset.card_pos, Finset.card_univ, R.card_coord]; omega
        obtain ⟨c, -, hmin⟩ := Finset.exists_min_image _ (fun c : R.Coord => R.depth c.1) h3
        have h4 := hmin ⟨R.par c.1, h2 c⟩ (Finset.mem_univ _)
        have h5 := R.depth_par _ c.2
        simp only at h4
        omega
      exact ⟨c, by rw [hv, R.star_root]; exact hc⟩
    · exact ⟨⟨v, hv⟩, R.mem_star.2 (Or.inl rfl)⟩
  choose e₁ he₁ using h1
  choose e₂ h2 using fun v => R.exists_helper hm (e₁ v)
  exact ⟨e₁, e₂, fun v => ⟨he₁ v, h2 v⟩⟩

/-- **The count of the repair.** The vertices outside `W₁ ∪ W₂` are settled in the labelings in `S`. For the
vertices in `W₂` a leaf `lf v` next to `v` is given. The marks `e₁`, `e₂` are the ones of `exists_marks`. Then
`p' ^ k |S| ≤ m ^ k` times the number of good labelings, for `k = |W₂| + 2 |W₁|` and
`p' = p - 64 B² (k + K₀)`, where `K₀` is the bound in `RepairData`. -/
theorem repair_card {K₀ : ℕ} {e₁ e₂ : Fin (m + 1) → R.Coord} (hmk : ∀ v, e₁ v ∈ R.star v ∧
    ∃ s r t : Fin (m + 1), e₂ v ≠ e₁ v ∧ s ≠ r ∧ (∀ w, e₁ v ∈ R.star w ↔ w = s ∨ w = r) ∧
      (∀ w, e₂ v ∈ R.star w ↔ w = s ∨ w = t) ∧ e₁ v ∉ R.star t ∧ e₂ v ∉ R.star r)
    (W₁ W₂ : Finset (Fin (m + 1))) (lf : Fin (m + 1) → R.Coord)
    (hlf : ∀ v ∈ W₂, R.par (lf v).1 = v ∧ (R.star (lf v).1).card = 1 ∧ F (lf v).1 = {0} ∧ (R.star v).card ≠ 1)
    (h : R.RepairData B F Z M K₀) (hM₂ : ∀ v ∈ W₂, lf v ∈ M) (hM₁ : ∀ v ∈ W₁, e₁ v ∈ M ∧ e₂ v ∈ M)
    (hS : ∀ L₀ ∈ S, ∃ Dn Vs Vl, R.Src lt B Dn Vs Vl L₀ p ∧ R.State lt B F Z M Vs Vl L₀ L₀ (W₁ ∪ W₂)ᶜ 0) :
    (p - 64 * B ^ 2 * (W₂.card + 2 * W₁.card + K₀)) ^ (W₂.card + 2 * W₁.card) * S.card ≤
      m ^ (W₂.card + 2 * W₁.card) * (Finset.univ.filter fun L => R.Good F Z (R.lab L)).card := by
  obtain ⟨K, hK⟩ : ∃ K, K = W₂.card + 2 * W₁.card + K₀ := ⟨_, rfl⟩
  rw [← hK]
  have s1 := reach_iterate (R := R) (lt := lt) (B := B) (F := F) (Z := Z) (M := M) (p := p) (S := S) (D := (W₁ ∪ W₂)ᶜ) 1
    (p - 64 * B ^ 2 * K) m W₂ 0 fun v hv D k hk => by
      obtain ⟨k1, k2, k3, k4⟩ := hlf v hv
      rw [pow_one, pow_one]
      exact reach_leaf h (by omega) (hM₂ v hv) k1 k2 k3 k4
  have s2 := reach_iterate (R := R) (lt := lt) (B := B) (F := F) (Z := Z) (M := M) (p := p) (S := S) (D := (W₁ ∪ W₂)ᶜ ∪ W₂) 2
    (p - 64 * B ^ 2 * K) m W₁ (0 + 1 * W₂.card) fun v hv D k hk => by
      obtain ⟨k1, s, r, t, k2, k3, k4, k5, k6, k7⟩ := hmk v
      exact reach_pair h (by omega) (hM₁ v hv).1 (hM₁ v hv).2 k1 k2 k3 k4 k5 k6 k7
  have s3 : S.card ≤ (R.Reach lt B F Z M p S (W₁ ∪ W₂)ᶜ 0).card :=
    Finset.card_le_card fun L hL => Finset.mem_filter.2 ⟨Finset.mem_univ _, L, hL, hS L hL⟩
  have s4 : (R.Reach lt B F Z M p S ((W₁ ∪ W₂)ᶜ ∪ W₂ ∪ W₁) (0 + 1 * W₂.card + 2 * W₁.card)).card ≤
      (Finset.univ.filter fun L => R.Good F Z (R.lab L)).card := by
    refine Finset.card_le_card fun L hL => ?_
    obtain ⟨L₀, -, Dn, Vs, Vl, -, hst⟩ := (Finset.mem_filter.1 hL).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hst.stl.mono fun v _ => ?_).good⟩
    simp only [Finset.mem_union, Finset.mem_compl]
    tauto
  rw [one_mul] at s1 s2 s4
  calc _ ≤ (p - 64 * B ^ 2 * K) ^ (W₂.card + 2 * W₁.card) * (R.Reach lt B F Z M p S (W₁ ∪ W₂)ᶜ 0).card :=
        Nat.mul_le_mul_left _ s3
    _ = (p - 64 * B ^ 2 * K) ^ (2 * W₁.card) * ((p - 64 * B ^ 2 * K) ^ W₂.card *
          (R.Reach lt B F Z M p S (W₁ ∪ W₂)ᶜ 0).card) := by ring
    _ ≤ (p - 64 * B ^ 2 * K) ^ (2 * W₁.card) * (m ^ W₂.card * _) := Nat.mul_le_mul_left _ s1
    _ = m ^ W₂.card * ((p - 64 * B ^ 2 * K) ^ (2 * W₁.card) * _) := by ring
    _ ≤ m ^ W₂.card * (m ^ (2 * W₁.card) * _) := Nat.mul_le_mul_left _ s2
    _ = m ^ (W₂.card + 2 * W₁.card) * _ := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ s4

end Rooting

end AntimagicTrees
