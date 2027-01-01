/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.StarStep

/-!
# Trees with few vertices other than leaves: counting the pairs

The leaves `h` are not next to the vertex `v` that is settled. For a fixed leaf `g` at most `4 B² (|V| + |Z|)`
leaves `h` fail for the reasons in `BadG`, and for a fixed `h` at most as many leaves `g` fail for the reasons in
`BadH`. If this number is small compared with `m` and there are enough leaves of both kinds, then a fixed proportion
of the pairs `(g, h)` can be used, and the settled labelings lose at most a constant factor in the step
(`settled_step_le` in `NearStar.lean`).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

/-- Double counting for a family of injective maps. -/
theorem card_act_le {Λ ι : Type*} [Fintype ι] [DecidableEq Λ] (act : ι → Λ → Λ)
    (hact : ∀ i, Function.Injective (act i)) (P P' : Finset Λ) (p : ℕ)
    (h : ∀ L ∈ P, p ≤ (Finset.univ.filter fun i => act i L ∈ P').card) : p * P.card ≤ Fintype.card ι * P'.card := by
  calc p * P.card = ∑ _L ∈ P, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ P, (Finset.univ.filter fun i => act i L ∈ P').card := Finset.sum_le_sum h
    _ = ∑ i : ι, (P.filter fun L => act i L ∈ P').card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun L i => act i L ∈ P')
    _ ≤ ∑ _i : ι, P'.card := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.card_le_card_of_injOn (act i) (fun L hL => (Finset.mem_filter.1 hL).2) (hact i).injOn
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- The count for one kind of failure. -/
theorem card_bad_le {α ι κ : Type*} (A : Finset α) (N : α → Prop) (I : Finset ι) (J : ι → Finset κ)
    (P : ι → κ → α → Prop) (q : ℕ) {_ : DecidablePred fun a => N a ∧ ∃ i ∈ I, ∃ j ∈ J i, P i j a}
    (hJ : ∀ i ∈ I, (J i).card ≤ q)
    (h : ∀ i ∈ I, ∀ j ∈ J i, ∀ a ∈ A, ∀ a' ∈ A, N a → N a' → P i j a → P i j a' → a = a') :
    (A.filter fun a => N a ∧ ∃ i ∈ I, ∃ j ∈ J i, P i j a).card ≤ I.card * q := by
  refine le_trans (Finset.card_le_card fun a ha => ?_) (card_ex_two_le (A.filter N) I J P q hJ
    fun i hi j hj a ha a' ha' => h i hi j hj a (Finset.mem_filter.1 ha).1 a' (Finset.mem_filter.1 ha').1
      (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 ha').2)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, h2⟩, h3⟩

theorem card_or_four_le {α : Type*} (A : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop) {n₁ n₂ n₃ n₄ : ℕ}
    {_ : DecidablePred P} (hP : ∀ a, P a → P₁ a ∨ P₂ a ∨ P₃ a ∨ P₄ a) (h₁ : (A.filter P₁).card ≤ n₁) (h₂ : (A.filter P₂).card ≤ n₂)
    (h₃ : (A.filter P₃).card ≤ n₃) (h₄ : (A.filter P₄).card ≤ n₄) :
    (A.filter P).card ≤ n₁ + (n₂ + (n₃ + n₄)) := by
  refine (Finset.card_le_card (t := A.filter P₁ ∪ (A.filter P₂ ∪ (A.filter P₃ ∪ A.filter P₄))) fun a ha => ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h₁ ((Finset.card_union_le _ _).trans (Nat.add_le_add h₂
      ((Finset.card_union_le _ _).trans (Nat.add_le_add h₃ h₄))))))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
  have h3 := hP a h2
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

namespace Rooting

variable {R : Rooting T} {B : ℕ} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {W : Finset R.Coord}
  {V D : Finset (Fin (m + 1))} {nxt : R.Coord → R.Coord} {A : Finset R.Coord}

theorem lab_inj_int {L : R.Coord ≃ Fin m} {c c' : R.Coord} (h : (R.lab L c : ℤ) = R.lab L c') : c = c' :=
  lab_inj (by exact_mod_cast h)

theorem badG_arith {B r z a : ℕ} (hr : 1 ≤ r) (ha : a ≤ B * (B * (r + z)) + (B * B + (r * (B * B) + r * (B * B)))) :
    a ≤ 4 * B ^ 2 * (r + z) := by
  have h1 : B * B * 1 ≤ B * B * r := Nat.mul_le_mul_left _ hr
  have h2 : 0 ≤ B * B * z := Nat.zero_le _
  have h3 : B * (B * (r + z)) = B * B * r + B * B * z := by ring
  have h4 : 4 * B ^ 2 * (r + z) = 4 * (B * B * r) + 4 * (B * B * z) := by ring
  have h5 : r * (B * B) = B * B * r := mul_comm _ _
  omega

theorem badH_arith {B r z a : ℕ} (hr : 1 ≤ r)
    (ha : a ≤ B * (B * (r + z)) + (B * (B * (r + z)) + (B * (B * (r + z)) + B * B))) :
    a ≤ 4 * B ^ 2 * (r + z) := by
  have h1 : B * B * 1 ≤ B * B * r := Nat.mul_le_mul_left _ hr
  have h2 : 0 ≤ B * B * z := Nat.zero_le _
  have h3 : B * (B * (r + z)) = B * B * r + B * B * z := by ring
  have h4 : 4 * B ^ 2 * (r + z) = 4 * (B * B * r) + 4 * (B * B * z) := by ring
  omega

theorem card_badG_le (hs : R.StarData B F W V nxt A) (L : R.Coord ≃ Fin m) {e : R.Coord} (he : e.1 ∈ V)
    (H : Finset R.Coord) (hH : ∀ h ∈ H, R.par h.1 ≠ e.1) (g : R.Coord) :
    (H.filter fun h => BadG F Z V L nxt e g h).card ≤ 4 * B ^ 2 * (V.card + Z.card) := by
  refine badG_arith (Finset.card_pos.2 ⟨_, he⟩) ?_
  have hΦ := card_oldVals_le (Z := Z) hs L
  have hprod : ∀ u u', (F u ×ˢ F u').card ≤ B * B := fun u u' => by
    rw [Finset.card_product]; exact Nat.mul_le_mul (hs.card_le _) (hs.card_le _)
  refine card_or_four_le _ _ _ _ _ _ (fun _ h => h) ?_ ?_ ?_ ?_
  · refine (card_bad_le H (fun h => R.par h.1 ≠ R.par g.1) _
      (fun _ => oldVals F Z V L) (fun (a : ℕ) f h => newSum L nxt e g h (R.par g.1) + a = f) _
      (fun _ _ => hΦ) fun a _ f _ h k0 h' k0' k1 k2 h1 h2 => ?_).trans (Nat.mul_le_mul_right _ (hs.card_le _))
    simp only [newSum, Ne.symm k1, Ne.symm k2, ite_true, ite_false] at h1 h2
    exact lab_inj_int (by linarith)
  · refine (card_bad_le H (fun h => R.par h.1 ≠ R.par g.1 ∧ R.par g.1 ≠ e.1) _
      (fun _ => F (R.par g.1)) (fun (a : ℕ) (b : ℕ) h => newSum L nxt e g h e.1 + a =
      newSum L nxt e g h (R.par g.1) + b) _
      (fun _ _ => hs.card_le _) fun a _ f _ h k0 h' k0' k1 k2 h1 h2 => ?_).trans (Nat.mul_le_mul_right _ (hs.card_le _))
    obtain ⟨k1, k3⟩ := k1
    obtain ⟨k2, -⟩ := k2
    simp only [newSum, Ne.symm k1, Ne.symm k2, k3, Ne.symm k3, Ne.symm (hH _ k0), Ne.symm (hH _ k0'), ite_true,
      ite_false] at h1 h2
    exact lab_inj_int (by linarith)
  · refine card_bad_le H (fun h => R.par h.1 ≠ R.par g.1 ∧ R.par g.1 ≠ e.1) _
      (fun k => F e.1 ×ˢ F k) (fun k (q : ℕ × ℕ) h => R.par h.1 = k ∧
      newSum L nxt e g h e.1 + q.1 = newSum L nxt e g h k + q.2) _
      (fun _ _ => hprod _ _) fun k _ q _ h k0 h' k0' k1 k2 h1 h2 => ?_
    obtain ⟨k1, k3⟩ := k1
    obtain ⟨k2, -⟩ := k2
    obtain ⟨h3, h1⟩ := h1
    obtain ⟨h4, h2⟩ := h2
    rw [← h3] at h1
    rw [← h4] at h2
    have h5 : R.sm L (R.par h.1) = R.sm L (R.par h'.1) := by rw [h3, h4]
    simp only [newSum, k1, k2, Ne.symm k3, hH _ k0, hH _ k0', Ne.symm (hH _ k0), Ne.symm (hH _ k0'), ite_true,
      ite_false, h5] at h1 h2
    exact lab_inj_int (by linarith)
  · refine card_bad_le H (fun h => R.par h.1 ≠ R.par g.1) _
      (fun k => F (R.par g.1) ×ˢ F k) (fun k (q : ℕ × ℕ) h => R.par h.1 = k ∧
      newSum L nxt e g h (R.par g.1) + q.1 = newSum L nxt e g h k + q.2) _
      (fun _ _ => hprod _ _) fun k _ q _ h k0 h' k0' k1 k2 h1 h2 => ?_
    obtain ⟨h3, h1⟩ := h1
    obtain ⟨h4, h2⟩ := h2
    rw [← h3] at h1
    rw [← h4] at h2
    have h5 : R.sm L (R.par h.1) = R.sm L (R.par h'.1) := by rw [h3, h4]
    simp only [newSum, k1, k2, Ne.symm k1, Ne.symm k2, hH _ k0, hH _ k0', ite_true,
      ite_false, h5] at h1 h2
    exact lab_inj_int (by linarith)

theorem card_badH_le (hs : R.StarData B F W V nxt A) (L : R.Coord ≃ Fin m) {e : R.Coord} (he : e.1 ∈ V)
    (G : Finset R.Coord) (hG : G ⊆ A) {h : R.Coord} (hh : R.par h.1 ≠ e.1) :
    (G.filter fun g => BadH F Z V L nxt e g h).card ≤ 4 * B ^ 2 * (V.card + Z.card) := by
  refine badH_arith (Finset.card_pos.2 ⟨_, he⟩) ?_
  have hΦ := card_oldVals_le (Z := Z) hs L
  refine card_or_four_le _ _ _ _ _ _ (fun _ h => h) ?_ ?_ ?_ ?_
  · refine (card_bad_le G (fun g => R.par g.1 ≠ e.1) _
      (fun _ => oldVals F Z V L) (fun (a : ℕ) f g => newSum L nxt e g h e.1 + a = f) _
      (fun _ _ => hΦ) fun a _ f _ g k0 g' k0' k1 k2 h1 h2 => ?_).trans (Nat.mul_le_mul_right _ (hs.card_le _))
    simp only [newSum, Ne.symm k1, Ne.symm k2, Ne.symm hh, ite_true, ite_false] at h1 h2
    exact lab_inj_int (by linarith)
  · refine (card_bad_le G (fun g => R.par g.1 = R.par h.1) _
      (fun _ => oldVals F Z V L)
      (fun (a : ℕ) f g => newSum L nxt e g h (R.par h.1) + a = f) _
      (fun _ _ => hΦ) fun a _ f _ g k0 g' k0' k1 k2 h1 h2 => ?_).trans (Nat.mul_le_mul_right _ (hs.card_le _))
    simp only [newSum, k1, k2, hh, ite_true, ite_false] at h1 h2
    exact lab_inj_int (by linarith)
  · refine (card_bad_le G (fun g => R.par g.1 ≠ R.par h.1) _
      (fun _ => oldVals F Z V L)
      (fun (a : ℕ) f g => newSum L nxt e g h (R.par h.1) + a = f) _
      (fun _ _ => hΦ) fun a _ f _ g k0 g' k0' k1 k2 h1 h2 => ?_).trans (Nat.mul_le_mul_right _ (hs.card_le _))
    simp only [newSum, Ne.symm k1, Ne.symm k2, hh, ite_true, ite_false] at h1 h2
    exact hs.nxt_inj g (hG k0) g' (hG k0') (lab_inj_int (by linarith))
  · refine (card_bad_le G (fun g => R.par g.1 = R.par h.1) _
      (fun _ => F (R.par h.1)) (fun (a : ℕ) (b : ℕ) g => newSum L nxt e g h e.1 + a =
      newSum L nxt e g h (R.par h.1) + b) _
      (fun _ _ => hs.card_le _) fun a _ f _ g k0 g' k0' k1 k2 h1 h2 => ?_).trans (Nat.mul_le_mul_right _ (hs.card_le _))
    simp only [newSum, k1, k2, hh, Ne.symm hh, ite_true, ite_false] at h1 h2
    exact lab_inj_int (by linarith)

/-- **One step.** Let `D ⊆ V` and `v ∈ V`, where the parent of `v` is not in `D`. Suppose that in every labeling in
`Settled D` at least `p` leaves in `A` have labels above `m / 2`, and that `H` has at least `q` leaves outside `V` and
`W`, all next to vertices in `V` other than `v`. Then
`(p q - 8 B² (|V| + |Z|) m) |Settled D| ≤ m² |Settled (insert v D)|`. Here `v` is the lower end of `e`. -/
theorem settled_step (hs : R.StarData B F W V nxt A) (hD : D ⊆ V) {e : R.Coord} (he : e.1 ∈ V)
    (heD : R.par e.1 ∉ D) (p q : ℕ)
    (hG : ∀ L ∈ R.Settled F Z W D, p ≤ (A.filter fun g => m < 2 * R.lab L g).card)
    (H : Finset R.Coord) (hH : ∀ h ∈ H, h.1 ∉ V ∧ h ∉ W ∧ R.par h.1 ≠ e.1 ∧ R.par h.1 ∈ V) (hq : q ≤ H.card) :
    (p * q - 8 * B ^ 2 * (V.card + Z.card) * m) * (R.Settled F Z W D).card ≤
      m ^ 2 * (R.Settled F Z W (insert e.1 D)).card := by
  have hcard : Fintype.card (R.Coord × R.Coord) = m ^ 2 := by rw [Fintype.card_prod, R.card_coord, pow_two]
  rw [← hcard]
  refine card_act_le (fun (q : R.Coord × R.Coord) L => swp2 L nxt e q.1 q.2) (fun q L L' h1 => ?_) _ _ _ fun L hL => ?_
  · have h2 := congrArg (fun L => R.swp e q.1 (R.swp (nxt q.1) q.2 L)) h1
    simpa only [swp2, swp_swp] using h2
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * B ^ 2 * (V.card + Z.card) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = A.filter fun g => m < 2 * R.lab L g := ⟨_, rfl⟩
  have hGA : G ⊆ A := by rw [hGd]; exact Finset.filter_subset _ _
  have hGm : G.card ≤ m := by exact (Finset.card_le_univ _).trans_eq R.card_coord
  have hHm : H.card ≤ m := by exact (Finset.card_le_univ _).trans_eq R.card_coord
  have hsub : G ×ˢ H ⊆ (Finset.univ.filter fun q : R.Coord × R.Coord => swp2 L nxt e q.1 q.2 ∈
      R.Settled F Z W (insert e.1 D)) ∪ ((G ×ˢ H).filter (fun q => BadG F Z V L nxt e q.1 q.2) ∪
        (G ×ˢ H).filter fun q => BadH F Z V L nxt e q.1 q.2) := by
    rintro ⟨g, h⟩ hgh
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hgh
    by_cases h3 : BadG F Z V L nxt e g h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hgh, h3⟩))
    by_cases h4 : BadH F Z V L nxt e g h
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgh, h4⟩))
    obtain ⟨k1, k2, k3, k4⟩ := hH h h2
    have h5 := not_bad e g h L k4 h3 h4
    simp only [hGd] at h1
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      swp2_mem hs hL hD he heD (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 k1 k2 h5.1 h5.2⟩)
  have h1 : ((G ×ˢ H).filter (fun q => BadG F Z V L nxt e q.1 q.2)).card ≤ m * c := by
    refine (Finset.card_le_mul_card_image (f := Prod.fst) _ c fun g _ => ?_).trans ?_
    · refine le_trans ?_ (hc ▸ card_badG_le (Z := Z) hs L he H (fun h hh => (hH h hh).2.2.1) g)
      refine Finset.card_le_card_of_injOn Prod.snd (fun q hq => ?_) fun q hq q' hq' h => ?_
      · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
        obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(Finset.mem_product.1 h4).2, h3 ▸ h5⟩)
      · exact Prod.ext ((Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.trans
          (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.symm) h
    · rw [mul_comm]
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq R.card_coord)
  have h2 : ((G ×ˢ H).filter (fun q => BadH F Z V L nxt e q.1 q.2)).card ≤ m * c := by
    refine (Finset.card_le_mul_card_image (f := Prod.snd) _ c fun h hh => ?_).trans ?_
    · obtain ⟨q, hq, hqh⟩ := Finset.mem_image.1 hh
      have hhH : h ∈ H := hqh ▸ (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2
      refine le_trans ?_ (hc ▸ card_badH_le (Z := Z) hs L he G hGA (hH h hhH).2.2.1)
      refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq q' hq' h => ?_
      · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
        obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(Finset.mem_product.1 h4).1, h3 ▸ h5⟩)
      · exact Prod.ext h ((Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.trans
          (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.symm)
    · rw [mul_comm]
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq R.card_coord)
  have h3 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) _))
  rw [Finset.card_product] at h3
  have h4 : p * q ≤ G.card * H.card := Nat.mul_le_mul (hGd ▸ hG L hL) hq
  have h5 : 8 * B ^ 2 * (V.card + Z.card) * m = m * c + m * c := by rw [hc]; ring
  omega

end Rooting

end AntimagicTrees
