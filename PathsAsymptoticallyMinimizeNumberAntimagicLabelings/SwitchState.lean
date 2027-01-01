/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Switch

/-!
# One step of the repair

An initial labeling `L₀` has a set of donors, and for every label `z` and every small set `J` of offsets many
donors pass the test `(z, J)`: with the label `z` in place of its own label `x` the sums at the donor stay new,
and the values `x + j` are new. An exchange changes only few values and labels. If `p` donors pass each test, then
at least `p - 64 B² K` donors can still be used, where `K` bounds the total number of exchanges, marked edges,
elements of `Z` and vertices with a nontrivial list, plus one. This is the counting in Section 7 of the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable (R : Rooting T)

/-- The donor `d` passes the test `(z, J)` for the labeling `L`: the label `x` avoids the old sums `Vs`, the values
`x + j` with `j ≠ 0` in `J` and the changed sums at the ends of `d` that are not leaves avoid `Vs` and the old labels
`Vl` at leaves, the changed sums differ from `x` and from the values `x + j`, and the sums without `d` at its two ends
are different. -/
def Passes (L : R.Coord ≃ Fin m) (Vs Vl : Finset ℕ) (z : ℕ) (J : Finset ℕ) (d : R.Coord) : Prop :=
  R.lab L d ∉ Vs ∧ (∀ j ∈ J, j ≠ 0 → R.lab L d + j ∉ Vs ∪ Vl) ∧
    (∀ w, d ∈ R.star w → (R.star w).card ≠ 1 → R.rst L w d + z ∉ Vs ∪ Vl ∧ R.rst L w d + z ≠ R.lab L d ∧
      ∀ j ∈ J, R.lab L d + j ≠ R.rst L w d + z) ∧
    ∀ w w', d ∈ R.star w → d ∈ R.star w' → w ≠ w' → R.rst L w d ≠ R.rst L w' d

/-- The donors of an initial labeling. At least `p` of them pass each test. -/
structure Src (lt : Prop) (B : ℕ) (Dn : Finset R.Coord) (Vs Vl : Finset ℕ) (L : R.Coord ≃ Fin m) (p : ℕ) : Prop where
  /-- Different donors have different parents. -/
  par_inj : ∀ d ∈ Dn, ∀ d' ∈ Dn, R.par d.1 = R.par d'.1 → d = d'
  /-- The donors are not leaves unless `lt` holds. -/
  leaf : ∀ d ∈ Dn, ∀ w, d ∈ R.star w → (R.star w).card = 1 → lt
  /-- A value is the sum at an end without the donor for at most eight donors. -/
  sep : ∀ f, (Dn.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L w d = f).card ≤ 8
  /-- Many donors pass each test. -/
  many : ∀ z, 1 ≤ z → z ≤ m → ∀ J : Finset ℕ, J.card ≤ 2 * B → p ≤ (Dn.filter (R.Passes L Vs Vl z J)).card

/-- The state after `k` exchanges, with the settled vertices `D`. -/
structure State (lt : Prop) (B : ℕ) (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ) (M : Finset R.Coord) (Vs Vl : Finset ℕ)
    (L₀ L : R.Coord ≃ Fin m) (D : Finset (Fin (m + 1))) (k : ℕ) : Prop where
  /-- The vertices in `D` are settled. -/
  stl : R.Stl lt F Z M D L
  /-- At most `4 B k` values are neither old sums nor old labels at leaves. -/
  vals : ∃ Nw : Finset ℕ, Nw.card ≤ 4 * B * k ∧ ∀ w ∈ D, ∀ b ∈ F w, R.sm L w + b ∈ Vs ∪ Nw ∨
    (b = 0 ∧ (R.star w).card = 1 ∧ R.sm L w ∈ Vl)
  /-- At most `2 k` labels have changed. -/
  ch : ∃ Ch : Finset R.Coord, Ch.card ≤ 2 * k ∧ ∀ c, c ∉ Ch → L c = L₀ c

variable {R} {lt : Prop} {B : ℕ} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {M : Finset R.Coord} {Vs Vl : Finset ℕ}
  {L₀ L : R.Coord ≃ Fin m} {D : Finset (Fin (m + 1))} {k p : ℕ} {Dn : Finset R.Coord}

theorem State.mono {D' : Finset (Fin (m + 1))} {k' : ℕ} (h : R.State lt B F Z M Vs Vl L₀ L D k) (hD : D' ⊆ D)
    (hk : k ≤ k') : R.State lt B F Z M Vs Vl L₀ L D' k' := by
  obtain ⟨Nw, h1, h2⟩ := h.vals
  obtain ⟨Ch, h3, h4⟩ := h.ch
  exact ⟨h.stl.mono hD, ⟨Nw, h1.trans (Nat.mul_le_mul_left _ hk), fun w hw => h2 w (hD hw)⟩,
    ⟨Ch, h3.trans (Nat.mul_le_mul_left _ hk), h4⟩⟩

/-- Few donors touch a set of vertices. -/
theorem Src.card_touch_le (hs : R.Src lt B Dn Vs Vl L₀ p) (U : Finset (Fin (m + 1))) :
    (Dn.filter fun d => ∃ w ∈ U, d ∈ R.star w).card ≤ 2 * U.card := by
  have h1 : (Dn.filter fun d => ∃ w ∈ U, d ∈ R.star w) ⊆ U.biUnion fun w => Dn.filter fun d => d ∈ R.star w := by
    intro d hd
    obtain ⟨h2, w, h3, h4⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_biUnion.2 ⟨w, h3, Finset.mem_filter.2 ⟨h2, h4⟩⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 2 fun w _ => ?_).trans
    (mul_comm _ _).le)
  have h2 : (Dn.filter fun d => d ∈ R.star w) ⊆ (Dn.filter fun d => d.1 = w) ∪ (Dn.filter fun d => R.par d.1 = w) := by
    intro d hd
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hd
    rcases R.mem_star.1 h4 with h5 | h5
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h3, h5⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, h5⟩)
  refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_ : _ ≤ 1 + 1))
  · refine Finset.card_le_one.2 fun d hd d' hd' => ?_
    exact Subtype.ext ((Finset.mem_filter.1 hd).2.trans (Finset.mem_filter.1 hd').2.symm)
  · refine Finset.card_le_one.2 fun d hd d' hd' => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hd
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hd'
    exact hs.par_inj d h3 d' h5 (h4.trans h6.symm)

/-- Few donors have a label in a small set. -/
theorem card_lab_mem_le (L : R.Coord ≃ Fin m) (Dn : Finset R.Coord) (X : Finset ℕ) :
    (Dn.filter fun d => R.lab L d ∈ X).card ≤ X.card :=
  Finset.card_le_card_of_injOn (R.lab L) (fun _ hd => (Finset.mem_filter.1 hd).2) fun _ _ _ _ h => lab_inj h

/-- For few donors a changed sum lies in a small set. -/
theorem Src.card_rst_le (hs : R.Src lt B Dn Vs Vl L₀ p) (X : Finset ℕ) (z : ℕ) :
    (Dn.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d + z ∈ X).card ≤ 8 * X.card := by
  have h1 : (Dn.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d + z ∈ X) ⊆
      X.biUnion fun f => Dn.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d = f - z := by
    intro d hd
    obtain ⟨h2, w, h3, h4, h5⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_biUnion.2 ⟨_, h5, Finset.mem_filter.2 ⟨h2, w, h3, h4, by omega⟩⟩
  exact (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 8 fun f _ => hs.sep _).trans
    (mul_comm _ _).le)

/-- The offsets of the settled ends of an edge. -/
def offs (F : Fin (m + 1) → Finset ℕ) (L : R.Coord ≃ Fin m) (e : R.Coord) (E : Finset (Fin (m + 1))) : Finset ℕ :=
  E.biUnion fun v => (F v).image fun a => R.rst L v e + a

theorem mem_offs {e : R.Coord} {E : Finset (Fin (m + 1))} {v : Fin (m + 1)} (hv : v ∈ E) {a : ℕ} (ha : a ∈ F v) :
    R.rst L v e + a ∈ offs F L e E := Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image_of_mem _ ha⟩

theorem card_offs_le (hB : ∀ v, (F v).card ≤ B) {e : R.Coord} {E : Finset (Fin (m + 1))}
    (hE : ∀ v ∈ E, e ∈ R.star v) : (offs F L e E).card ≤ 2 * B := by
  refine (Finset.card_biUnion_le_card_mul _ _ B fun v _ => Finset.card_image_le.trans (hB v)).trans ?_
  refine Nat.mul_le_mul_right _ ((Finset.card_le_card (t := {e.1, R.par e.1}) fun v hv => ?_).trans Finset.card_le_two)
  exact mem_star_iff.1 (hE v hv)

theorem count_arith' {B K k M Z V U Fb Ex : ℕ} (hB : 1 ≤ B) (hK : k + M + Z + V + 1 ≤ K)
    (hU : U ≤ 2 * (2 * k + M) + V) (hF : Fb ≤ 4 * B * k + Z + M) (hE : Ex ≤ B ^ 2) :
    2 * U + (Ex + 2 * B + (2 * B + 1) * Fb) + 8 * Fb ≤ 64 * B ^ 2 * K := by
  have h1 : U ≤ 4 * K := by omega
  have h2 : Fb ≤ 4 * B * K := by nlinarith
  have h3 : B ≤ B ^ 2 := by nlinarith
  have h4 : 1 ≤ K := by omega
  have h5 : (2 * B + 1) * Fb ≤ 3 * B * (4 * B * K) := Nat.mul_le_mul (by omega) h2
  have h6 : B * K ≤ B ^ 2 * K := Nat.mul_le_mul_right _ h3
  have h7 : 1 * K ≤ B ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have h8 : B ^ 2 * 1 ≤ B ^ 2 * K := Nat.mul_le_mul_left _ h4
  have h9 : 3 * B * (4 * B * K) = 12 * (B ^ 2 * K) := by ring
  have h10 : 4 * B * K = 4 * (B * K) := by ring
  have h11 : 64 * B ^ 2 * K = 64 * (B ^ 2 * K) := by ring
  omega

/-- **One step.** An edge `e ∈ M` whose ends in `E` can be settled together has many donors. The set `Ex` of
forbidden donor labels serves to prepare the next step. -/
theorem State.step (h : R.State lt B F Z M Vs Vl L₀ L D k) (hs : R.Src lt B Dn Vs Vl L₀ p) (hB1 : 1 ≤ B)
    (hB : ∀ v, (F v).card ≤ B) (hZ : ∀ z ∈ Z, m < z) {K : ℕ}
    (hK : k + M.card + Z.card + (Finset.univ.filter fun v => F v ≠ {0}).card + 1 ≤ K) {e : R.Coord} (he : e ∈ M)
    (E : Finset (Fin (m + 1))) (hE : ∀ v ∈ E, e ∈ R.star v)
    (hready : ∀ v ∈ E, ∀ w ∈ E, ∀ a ∈ F v, ∀ b ∈ F w, R.rst L v e + a = R.rst L w e + b → v = w ∧ a = b)
    (Ex : Finset ℕ) (hEx : Ex.card ≤ B ^ 2) :
    p - 64 * B ^ 2 * K ≤ (Finset.univ.filter fun d =>
      R.State lt B F Z M Vs Vl L₀ (R.swp e d L) ((D.filter fun v => e ∉ R.star v) ∪ E) (k + 1) ∧
        R.lab L d ∉ Ex ∧ ∀ c ∈ M, ∀ w, c ∈ R.star w → d ∉ R.star w).card := by
  obtain ⟨Nw, hNw, hvals⟩ := h.vals
  obtain ⟨Ch, hCh, hch⟩ := h.ch
  obtain ⟨z, hz⟩ : ∃ z, z = R.lab L e := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = offs F L e E := ⟨_, rfl⟩
  have hJc : J.card ≤ 2 * B := by rw [hJ]; exact card_offs_le hB hE
  obtain ⟨Fb, hFb⟩ : ∃ Fb, Fb = Nw ∪ Z ∪ M.image (R.lab L) := ⟨_, rfl⟩
  have hFbc : Fb.card ≤ 4 * B * k + Z.card + M.card := by
    rw [hFb]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) Finset.card_image_le)
    exact Nat.add_le_add_right hNw _
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin (m + 1)), U = ((Ch ∪ M).biUnion fun c => {c.1, R.par c.1}) ∪
      Finset.univ.filter fun v => F v ≠ {0} := ⟨_, rfl⟩
  have hUc : U.card ≤ 2 * (2 * k + M.card) + (Finset.univ.filter fun v => F v ≠ {0}).card := by
    rw [hU]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_biUnion_le_card_mul _ _ 2 fun c _ => Finset.card_le_two).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hCh _))
  obtain ⟨X, hX⟩ : ∃ X : Finset ℕ, X = Ex ∪ J.image (fun j => z - j) ∪
      Finset.image₂ (fun j f => f - j) (insert 0 J) Fb := ⟨_, rfl⟩
  have hXc : X.card ≤ Ex.card + 2 * B + (2 * B + 1) * Fb.card := by
    rw [hX]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans hJc) _)) ?_)
    refine (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_right _ ?_)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hJc _)
  have hmany := hs.many z (by rw [hz]; exact lab_pos _ _) (by rw [hz]; exact lab_le _ _) J hJc
  have hsub : (Dn.filter (R.Passes L₀ Vs Vl z J)) ⊆ (Finset.univ.filter fun d =>
      R.State lt B F Z M Vs Vl L₀ (R.swp e d L) ((D.filter fun v => e ∉ R.star v) ∪ E) (k + 1) ∧
        R.lab L d ∉ Ex ∧ ∀ c ∈ M, ∀ w, c ∈ R.star w → d ∉ R.star w) ∪
      ((Dn.filter fun d => ∃ w ∈ U, d ∈ R.star w) ∪ (Dn.filter fun d => R.lab L₀ d ∈ X) ∪
        Dn.filter fun d => ∃ w, d ∈ R.star w ∧ (R.star w).card ≠ 1 ∧ R.rst L₀ w d + z ∈ Fb) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
    by_contra hcon
    rw [Finset.mem_union, not_or, Finset.mem_union, not_or, Finset.mem_union, not_or] at hcon
    obtain ⟨c1, ⟨c2, c3⟩, c4⟩ := hcon
    refine c1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    have c2' : ∀ w, d ∈ R.star w → w ∉ U := fun w hw hwU => c2 (Finset.mem_filter.2 ⟨hd1, w, hwU, hw⟩)
    have c3' : R.lab L₀ d ∉ X := fun h' => c3 (Finset.mem_filter.2 ⟨hd1, h'⟩)
    have c4' : ∀ w, d ∈ R.star w → (R.star w).card ≠ 1 → R.rst L₀ w d + z ∉ Fb := fun w hw h1 h2 =>
      c4 (Finset.mem_filter.2 ⟨hd1, w, hw, h1, h2⟩)
    -- the donor is far from the edges that matter
    have hfar : ∀ c ∈ Ch ∪ M, ∀ w, c ∈ R.star w → d ∉ R.star w := by
      intro c hc w hw hdw
      refine c2' w hdw ?_
      rw [hU]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, hc, mem_star_iff.1 hw⟩)
    have hself : ∀ c : R.Coord, c ∈ R.star c.1 := fun c => R.mem_star.2 (Or.inl rfl)
    have hd0 : ∀ w, d ∈ R.star w → ∀ c ∈ R.star w, L c = L₀ c := fun w hw c hc =>
      hch c fun h' => hfar c (Finset.mem_union_left _ h') w hc hw
    have hx : R.lab L d = R.lab L₀ d := by rw [lab, lab, hd0 d.1 (hself d) d (hself d)]
    have hy : ∀ w, d ∈ R.star w → R.rst L w d = R.rst L₀ w d := fun w hw => rst_congr (hd0 w hw)
    have hdM : d ∉ M := fun h' => hfar d (Finset.mem_union_right _ h') d.1 (hself d) (hself d)
    have hFd : ∀ w, d ∈ R.star w → F w = {0} := by
      intro w hw
      by_contra h'
      exact c2' w hw (by rw [hU]; exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
    obtain ⟨p1, p2, p3, p4⟩ := hd2
    -- the values avoid the exceptional set
    have hxF : ∀ j ∈ insert 0 J, R.lab L d + j ∉ Fb := by
      intro j hj h'
      refine c3' ?_
      rw [hX]
      refine Finset.mem_union_right _ (Finset.mem_image₂.2 ⟨j, hj, _, h', ?_⟩)
      rw [hx]
      omega
    have hNwF : Nw ⊆ Fb := by rw [hFb]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hZF : Z ⊆ Fb := by rw [hFb]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hMF : ∀ c ∈ M, R.lab L c ∈ Fb := fun c hc => by
      rw [hFb]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)
    have hxz : ∀ j ∈ J, R.lab L d + j ≠ z := by
      intro j hj h'
      refine c3' ?_
      rw [hX]
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hj, ?_⟩))
      omega
    -- the label of the donor is not an old value
    have hold : ∀ w ∈ D, d ∉ R.star w → ∀ b ∈ F w, R.sm L w + b ≠ R.lab L d := by
      intro w hw hdw b hb h'
      rcases hvals w hw b hb with h'' | ⟨h1, h2, -⟩
      · rw [h'] at h''
        rcases Finset.mem_union.1 h'' with h3 | h3
        · exact p1 (hx ▸ h3)
        · exact hxF 0 (Finset.mem_insert_self _ _) (hNwF h3)
      · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h2
        rw [h1, add_zero, sm, hc, Finset.sum_singleton] at h'
        exact hdw (by rw [hc, Finset.mem_singleton]; exact (lab_inj h').symm)
    have hstep : R.Stl lt F Z M ((D.filter fun v => e ∉ R.star v) ∪ E) (R.swp e d L) := by
      refine h.stl.step he hdM E hE hZ (fun v hv => hfar e (Finset.mem_union_right _ he) v hv) hready hFd
        (hs.leaf d hd1)
        (fun v hv a ha h' => ?_) (fun v hv a ha w hw hdw hew b hb h' => ?_) (fun v hv a ha c hc hce h' => ?_)
        (fun w hw h1 => ?_) (fun w w' hw hw' hne => ?_) (fun v hv a ha w hw h' => ?_) fun w hw hdw _ => hold w hw hdw
      · have hj : R.rst L v e + a ∈ J := hJ ▸ mem_offs hv ha
        exact hxF _ (Finset.mem_insert_of_mem hj) (hZF h')
      · have hj : R.rst L v e + a ∈ J := hJ ▸ mem_offs hv ha
        by_cases hj0 : R.rst L v e + a = 0
        · rw [hj0, add_zero] at h'
          exact hold w hw hdw b hb h'.symm
        · have h3 := p2 _ hj hj0
          rw [Finset.mem_union, not_or] at h3
          rcases hvals w hw b hb with h'' | ⟨h1, -, h2⟩
          · rcases Finset.mem_union.1 h'' with h4 | h4
            · exact h3.1 (by rw [← hx, h']; exact h4)
            · exact hxF _ (Finset.mem_insert_of_mem hj) (hNwF (by rw [h']; exact h4))
          · rw [h1, add_zero] at h'
            exact h3.2 (by rw [← hx, h']; exact h2)
      · have hj : R.rst L v e + a ∈ J := hJ ▸ mem_offs hv ha
        exact hxF _ (Finset.mem_insert_of_mem hj) (by rw [h']; exact hMF c hc)
      · have q1 := p3 w hw h1
        have q2 := c4' w hw h1
        rw [← hy w hw, hz] at q1 q2
        rw [Finset.mem_union, not_or] at q1
        refine ⟨fun h' => q2 (hZF h'), by rw [hx]; exact q1.2.1, fun c hc _ h' => q2 (by rw [h']; exact hMF c hc),
          fun w' hw' hdw' _ b hb h' => ?_⟩
        rcases hvals w' hw' b hb with h'' | ⟨h3, -, h2⟩
        · rcases Finset.mem_union.1 h'' with h4 | h4
          · exact q1.1.1 (by rw [h']; exact h4)
          · exact q2 (hNwF (by rw [h']; exact h4))
        · rw [h3, add_zero] at h'
          exact q1.1.2 (by rw [h']; exact h2)
      · rw [hy w hw, hy w' hw']
        exact p4 w w' hw hw' hne
      · have hj : R.rst L v e + a ∈ J := hJ ▸ mem_offs hv ha
        by_cases h1 : (R.star w).card = 1
        · rw [rst_of_card hw h1, zero_add, ← hz] at h'
          exact hxz _ hj h'
        · rw [hx, hy w hw, ← hz] at h'
          exact (p3 w hw h1).2.2 _ hj h'
    refine ⟨⟨hstep, ?_, ?_⟩, fun h' => ?_, fun c hc => hfar c (Finset.mem_union_right _ hc)⟩
    · refine ⟨Nw ∪ ({e.1, R.par e.1} ∪ {d.1, R.par d.1} : Finset (Fin (m + 1))).biUnion fun v =>
        (F v).image fun a => R.sm (R.swp e d L) v + a, ?_, fun w hw b hb => ?_⟩
      · refine (Finset.card_union_le _ _).trans ?_
        rw [mul_add, mul_one]
        refine Nat.add_le_add hNw ((Finset.card_biUnion_le_card_mul _ _ B fun v _ =>
          Finset.card_image_le.trans (hB v)).trans (Nat.mul_le_mul_right _ ?_))
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two Finset.card_le_two)
      · by_cases h1 : e ∈ R.star w ∨ d ∈ R.star w
        · refine Or.inl (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, ?_,
            Finset.mem_image_of_mem _ hb⟩)))
          rcases h1 with h1 | h1
          · exact Finset.mem_union_left _ (mem_star_iff.1 h1)
          · exact Finset.mem_union_right _ (mem_star_iff.1 h1)
        · rw [not_or] at h1
          rw [sm_swp_of_notMem h1.1 h1.2]
          rcases Finset.mem_union.1 hw with h2 | h2
          · rcases hvals w (Finset.mem_filter.1 h2).1 b hb with h3 | h3
            · rcases Finset.mem_union.1 h3 with h4 | h4
              · exact Or.inl (Finset.mem_union_left _ h4)
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_left _ h4))
            · exact Or.inr h3
          · exact absurd (hE w h2) h1.1
    · refine ⟨insert e (insert d Ch), ?_, fun c hc => ?_⟩
      · have h1 := Finset.card_insert_le e (insert d Ch)
        have h2 := Finset.card_insert_le d Ch
        omega
      · rw [Finset.mem_insert, not_or, Finset.mem_insert, not_or] at hc
        rw [swp_of_ne hc.1 hc.2.1]
        exact hch c hc.2.2
    · refine c3' ?_
      rw [hX, ← hx]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ h')
  have h1 := (hmany.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
  have h2 := (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hs.card_touch_le U) (card_lab_mem_le L₀ Dn X))) (hs.card_rst_le Fb z))
  have h3 := count_arith' hB1 hK hUc hFbc hEx
  omega

end Rooting

end AntimagicTrees
