/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Clean

/-!
# Counting the good labelings that the repair produces

The vertices that are not settled in an initial labeling form two sets `V₁` and `V₂`. The initial labelings are
sorted by these sets, and the repair is applied to every class (the end of Section 7 of the written proof).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The subsets with at most `w` elements. -/
def smallSets (α : Type*) [Fintype α] (w : ℕ) : Finset (Finset α) := Finset.univ.filter fun W => W.card ≤ w

/-- A bound for the number of small subsets that becomes `exp (o(n))` for `w = o(n)`. -/
theorem card_smallSets_le (α : Type*) [Fintype α] (w : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ((smallSets α w).card : ℝ) ≤ Real.exp (x * Fintype.card α + w * Real.log x⁻¹) := by
  have h1 : ((smallSets α w).card : ℝ) * x ^ w ≤ (1 + x) ^ Fintype.card α := by
    have h2 : ∑ W : Finset α, x ^ W.card = (1 + x) ^ Fintype.card α := by
      have h3 := Finset.sum_pow_mul_eq_add_pow x 1 (Finset.univ : Finset α)
      rw [Finset.powerset_univ, Finset.card_univ, add_comm x 1] at h3
      simpa using h3
    rw [← h2, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun W hW => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (smallSets α w)) fun W _ _ => by positivity)
    exact pow_le_pow_of_le_one hx.le hx1 (Finset.mem_filter.1 hW).2
  have h2 : (1 + x) ^ Fintype.card α ≤ Real.exp (x * Fintype.card α) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
  have h3 : Real.exp (w * Real.log x⁻¹) = (x ^ w)⁻¹ := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity), inv_pow]
  rw [Real.exp_add, h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h1.trans h2

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

namespace Cut

variable {R : Rooting T} {G : R.Cut} {K r₀ : ℕ} {g : Fin m → Fin m → ℝ} {α ξ : ℝ} {N B : ℕ}

/-- The vertices that are not settled for a reason that does not depend on the labeling. -/
def bad (G : R.Cut) (Qs : Finset G.Row) (lt : Prop) (F : Fin (m + 1) → Finset ℕ) (Y : Finset (Fin (m + 1))) :
    Finset (Fin (m + 1)) :=
  Finset.univ.filter fun v => ¬ (F v = {0} ∧ (CleanLeaf G Qs v ∨ CleanSum G Qs v ∧ (lt → v ∈ Y)))

/-- The first set of vertices to be repaired: also the vertices with a sum in `Z`. -/
def V₁ (G : R.Cut) (Qs : Finset G.Row) (lt : Prop) (F : Fin (m + 1) → Finset ℕ) (Y : Finset (Fin (m + 1)))
    (Z : Finset ℕ) (L : R.Coord ≃ Fin m) : Finset (Fin (m + 1)) :=
  bad G Qs lt F Y ∪ Finset.univ.filter fun v => CleanSum G Qs v ∧ R.sm L v ∈ Z

/-- The second set of vertices to be repaired: their sums are labels of the edges in `M`. -/
def V₂ (G : R.Cut) (Qs : Finset G.Row) (lt : Prop) (V : Finset (Fin (m + 1))) (M : Finset R.Coord)
    (L : R.Coord ≃ Fin m) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun v => v ∉ V ∧ lt ∧ CleanSum G Qs v ∧ ∃ e ∈ M, R.lab L e = R.sm L v

variable {ω : Fin N → Ty} {Qs : Finset G.Row} {a : ℝ}

theorem card_V₁_le (h : G.Ok K r₀) {L : R.Coord ≃ Fin m} (hin : (G.model g α ξ N B).Init ω Qs a L) (lt : Prop)
    (F : Fin (m + 1) → Finset ℕ) (Y : Finset (Fin (m + 1))) (Z : Finset ℕ) :
    (V₁ G Qs lt F Y Z L).card ≤ (bad G Qs lt F Y).card + Z.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine Finset.card_le_card_of_injOn (R.sm L) (fun v hv => (Finset.mem_filter.1 hv).2.2) fun v hv w hw hvw => ?_
  exact sm_inj hin h (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hw).2.1 hvw

theorem card_V₂_le (h : G.Ok K r₀) {L : R.Coord ≃ Fin m} (hin : (G.model g α ξ N B).Init ω Qs a L) (lt : Prop)
    (V : Finset (Fin (m + 1))) (M : Finset R.Coord) : (V₂ G Qs lt V M L).card ≤ M.card := by
  refine (Finset.card_le_card_of_injOn (t := M.image (R.lab L)) (R.sm L) (fun v hv => ?_) fun v hv w hw hvw => ?_).trans
    Finset.card_image_le
  · obtain ⟨-, -, -, -, e, he, h1⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, he, h1⟩)
  · exact sm_inj hin h (Finset.mem_filter.1 hv).2.2.2.1 (Finset.mem_filter.1 hw).2.2.2.1 hvw

/-- **The count.** At most `4 w` exchanges repair an initial labeling, and `q` donors are available for each. -/
theorem card_inits_le (h : G.Ok K r₀) (hN : (K + 2) * m ≤ N) (hm : 2 ≤ m) (hroot : (R.star R.root).card ≠ 1) {lt : Prop}
    (hlt : ∀ d ∈ G.Dn, ∀ w, d ∈ R.star w → (R.star w).card = 1 → lt)
    (hEA : lt → ∀ c : R.Coord, (R.star c.1).card = 1 → c ∈ G.EA) (hB : 1 ≤ B)
    {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} (hF : ∀ v, (F v).card ≤ B) (hZ : ∀ z ∈ Z, m < z)
    {Y : Finset (Fin (m + 1))} {lf : Fin (m + 1) → R.Coord}
    (hlf : ∀ v ∈ Y, R.par (lf v).1 = v ∧ (R.star (lf v).1).card = 1 ∧ F (lf v).1 = {0} ∧ (R.star v).card ≠ 1)
    {p w q : ℕ} (hp : (p : ℝ) ≤ a) (hpm : p ≤ m) (hw : (bad G Qs lt F Y).card + Z.card ≤ w)
    (hq : q + 64 * B ^ 2 * (10 * w + 1) ≤ p) :
    q ^ (4 * w) * (TModel.Ok.inits (G.model g α ξ N B) N Qs a).card ≤
      (smallSets (Fin (m + 1)) (2 * w)).card ^ 2 * (m ^ (4 * w) *
        (Finset.univ.filter fun L => R.Good F Z (R.lab L)).card) := by
  obtain ⟨e₁, e₂, hmk⟩ := R.exists_marks hm
  obtain ⟨S, hS⟩ : ∃ S, S = TModel.Ok.inits (G.model g α ξ N B) N Qs a := ⟨_, rfl⟩
  obtain ⟨mk, hmkd⟩ : ∃ mk : Finset (Fin (m + 1)) → Finset R.Coord, mk = fun V => V.image e₁ ∪ V.image e₂ := ⟨_, rfl⟩
  have hmkc : ∀ V, (mk V).card ≤ 2 * V.card := fun V => by
    rw [hmkd]
    change (V.image e₁ ∪ V.image e₂).card ≤ _
    have h1 := Finset.card_union_le (V.image e₁) (V.image e₂)
    have h2 := Finset.card_image_le (s := V) (f := e₁)
    have h3 := Finset.card_image_le (s := V) (f := e₂)
    omega
  obtain ⟨f, hf⟩ : ∃ f : (R.Coord ≃ Fin m) → Finset (Fin (m + 1)) × Finset (Fin (m + 1)),
    f = fun L => (V₁ G Qs lt F Y Z L, V₂ G Qs lt (V₁ G Qs lt F Y Z L) (mk (V₁ G Qs lt F Y Z L)) L) := ⟨_, rfl⟩
  have hinit : ∀ L ∈ S, ∃ ω : Fin N → Ty, (G.model g α ξ N B).Init ω Qs a L := fun L hL => by
    rw [hS] at hL
    exact of_mem_filter (p := fun σ : R.Coord ≃ Fin m => ∃ ω : Fin N → Ty, (G.model g α ξ N B).Init ω Qs a σ) hL
  have hsize : ∀ L ∈ S, (f L).1.card ≤ w ∧ (f L).2.card ≤ 2 * w := by
    intro L hL
    obtain ⟨ω, hin⟩ := hinit L hL
    rw [hf]
    have h1 := card_V₁_le h hin lt F Y Z
    have h2 := card_V₂_le h hin lt (V₁ G Qs lt F Y Z L) (mk (V₁ G Qs lt F Y Z L))
    have h3 := hmkc (V₁ G Qs lt F Y Z L)
    exact ⟨h1.trans hw, h2.trans (h3.trans (Nat.mul_le_mul_left _ (h1.trans hw)))⟩
  obtain ⟨good, hgood⟩ : ∃ n, n = (Finset.univ.filter fun L => R.Good F Z (R.lab L)).card := ⟨_, rfl⟩
  rw [← hgood, ← hS]
  -- one class of labelings
  have key : ∀ W : Finset (Fin (m + 1)) × Finset (Fin (m + 1)),
      q ^ (4 * w) * (S.filter fun L => f L = W).card ≤ m ^ (4 * w) * good := by
    rintro ⟨W₁, W₂⟩
    obtain ⟨S', hS'⟩ : ∃ S', S' = S.filter fun L => f L = (W₁, W₂) := ⟨_, rfl⟩
    rw [← hS']
    by_cases h0 : S'.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 h0]; simp
    have hmem : ∀ L ∈ S', L ∈ S ∧ V₁ G Qs lt F Y Z L = W₁ ∧ V₂ G Qs lt W₁ (mk W₁) L = W₂ := by
      intro L hL
      rw [hS'] at hL
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hL
      rw [hf] at h2
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      simp only at h3 h4
      rw [h3] at h4
      exact ⟨h1, h3, h4⟩
    obtain ⟨L₁, hL₁⟩ := h0
    obtain ⟨a1, a2, a3⟩ := hmem L₁ hL₁
    have hs := hsize L₁ a1
    have hf1 : f L₁ = (W₁, W₂) := by
      rw [hS'] at hL₁
      exact (Finset.mem_filter.1 hL₁).2
    rw [hf1] at hs
    obtain ⟨s1, s2⟩ := hs
    simp only at s1 s2
    have hW2 : ∀ v ∈ W₂, v ∉ W₁ ∧ lt ∧ CleanSum G Qs v := by
      intro v hv
      rw [← a3] at hv
      obtain ⟨-, h1, h2, h3, -⟩ := Finset.mem_filter.1 hv
      exact ⟨h1, h2, h3⟩
    have hW1 : ∀ v, v ∉ W₁ → F v = {0} ∧ (CleanLeaf G Qs v ∨ CleanSum G Qs v ∧ (lt → v ∈ Y)) := by
      intro v hv
      by_contra h1
      exact hv (a2 ▸ Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))
    have hWY : ∀ v ∈ W₂, v ∈ Y := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := hW2 v hv
      rcases (hW1 v h1).2 with h4 | h4
      · exact absurd h4.choose_spec.2.1 (h3.card_ne h)
      · exact h4.2 h2
    obtain ⟨M, hM⟩ : ∃ M, M = mk W₁ ∪ W₂.image lf := ⟨_, rfl⟩
    have hMc : M.card ≤ 4 * w := by
      rw [hM]
      have h1 := Finset.card_union_le (mk W₁) (W₂.image lf)
      have h2 := Finset.card_image_le (s := W₂) (f := lf)
      have h3 := hmkc W₁
      omega
    have hFb : (Finset.univ.filter fun v => F v ≠ {0}).card ≤ (bad G Qs lt F Y).card :=
      Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h1 => (Finset.mem_filter.1 hv).2 h1.1⟩
    have hrep := repair_card (R := R) (lt := lt) (p := p) (S := S') (K₀ := 6 * w + 1) (M := M) (F := F) (Z := Z) (B := B) hmk W₁ W₂ lf
      (fun v hv => hlf v (hWY v hv)) ⟨hB, hF, hZ, by omega⟩
      (fun v hv => hM ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
      (fun v hv => by
        rw [hM, hmkd]
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)),
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩) ?_
    · rw [← hgood] at hrep
      obtain ⟨k, hk⟩ : ∃ k, k = W₂.card + 2 * W₁.card := ⟨_, rfl⟩
      rw [← hk] at hrep
      have hk4 : k ≤ 4 * w := by omega
      have h1 : q ≤ p - 64 * B ^ 2 * (k + (6 * w + 1)) := by
        have h2 : 64 * B ^ 2 * (k + (6 * w + 1)) ≤ 64 * B ^ 2 * (10 * w + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 := (Nat.mul_le_mul_right S'.card (Nat.pow_le_pow_left h1 k)).trans hrep
      have h3 : q ^ (4 * w - k) ≤ m ^ (4 * w - k) := Nat.pow_le_pow_left (by omega) _
      calc q ^ (4 * w) * S'.card = q ^ (4 * w - k) * (q ^ k * S'.card) := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ m ^ (4 * w - k) * (m ^ k * good) := Nat.mul_le_mul h3 h2
        _ = m ^ (4 * w) * good := by rw [← mul_assoc, ← pow_add]; congr 2; omega
    · intro L₀ hL₀
      obtain ⟨b1, b2, b3⟩ := hmem L₀ hL₀
      obtain ⟨ω, hin⟩ := hinit L₀ b1
      refine exists_src hin h hN (by omega) hroot hlt hZ (fun v hv => ?_) (fun v hv => ?_) hp
      · exact (hW1 v fun h1 => (Finset.mem_compl.1 hv) (Finset.mem_union_left _ h1)).1
      · have h1 : v ∉ W₁ := fun h1 => (Finset.mem_compl.1 hv) (Finset.mem_union_left _ h1)
        have h2 : v ∉ W₂ := fun h1 => (Finset.mem_compl.1 hv) (Finset.mem_union_right _ h1)
        rcases (hW1 v h1).2 with h3 | ⟨h3, -⟩
        · exact Or.inl h3
        · refine Or.inr ⟨h3, fun h4 => h1 ?_, fun hl e he h4 => ?_⟩
          · exact b2 ▸ Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩)
          · rw [hM] at he
            rcases Finset.mem_union.1 he with h5 | h5
            · exact h2 (b3 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, hl, h3, e, h5, h4.symm⟩)
            · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 h5
              obtain ⟨c, c1, c2, c3⟩ := (hW2 v' hv').2.2
              obtain ⟨d1, d2, -, -⟩ := hlf v' (hWY v' hv')
              have h6 : CleanLeaf G Qs (lf v').1 := by
                refine ⟨lf v', rfl, d2, hEA hl _ d2, ?_⟩
                have h7 : lf v' ∈ R.star c.1 := R.mem_star.2 (Or.inr (d1.trans c2.symm))
                have h8 : G.rowOf (lf v') = G.rowOf c := Subtype.ext (h.star_pc c c1 _ h7)
                rw [h8]; exact c3
              have h7 := ty_leaf hin h6
              have h8 : R.sm L₀ (lf v').1 = R.lab L₀ (lf v') := by
                rw [sm, star_eq_of_card (mem_star_self (lf v')) d2, Finset.sum_singleton]
              rw [h8, ← h4, ty_sum hin h h3] at h7
              exact absurd h7 (by decide)
  -- the sum over the classes
  have hsum : S.card = ∑ W ∈ smallSets (Fin (m + 1)) (2 * w) ×ˢ smallSets (Fin (m + 1)) (2 * w),
      (S.filter fun L => f L = W).card := by
    refine Finset.card_eq_sum_card_fiberwise fun L hL => ?_
    obtain ⟨h1, h2⟩ := hsize L hL
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩)
  rw [hsum, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun W _ => key W).trans_eq ?_
  rw [Finset.card_product, smul_eq_mul]
  ring

end Cut

end Rooting

end AntimagicTrees
