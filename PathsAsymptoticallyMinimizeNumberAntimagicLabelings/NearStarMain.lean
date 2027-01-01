/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.NearStar
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The lower bound for trees with few vertices other than leaves

The theorem `near_star` of this file gives `log (N / m!) ≥ -δ m`, which is enough for (A), for large `m`, trees in
which at most `η m` vertices are not leaves, and lists `F` and sets `Z` that satisfy `IsSparseData B C η F Z`. Here `η`
and the bound for `m` depend on `B`, `C` and `δ`.
Section 9 of the written proof treats these trees by labeling the edges in a suitable order, followed by exchanges.
Here exchanges of labels alone are used.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- A map that sends every element with a partner in its class to another element of the class. -/
theorem exists_next {α β : Type*} [Fintype α] (s : Finset α) (f : α → β) :
    ∃ nxt : α → α, (∀ a ∈ s, (∃ b ∈ s, b ≠ a ∧ f b = f a) → nxt a ∈ s ∧ nxt a ≠ a ∧ f (nxt a) = f a) ∧
      ∀ a ∈ s, ∀ b ∈ s, nxt a = nxt b → a = b := by
  choose σ hσ using fun y : β => (s.filter fun a => f a = y).exists_cycleOn
  have hmem : ∀ a ∈ s, σ (f a) a ∈ s ∧ f (σ (f a) a) = f a := fun a ha => by
    have h1 : a ∈ ((s.filter fun b => f b = f a : Finset α) : Set α) :=
      Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ha, rfl⟩)
    have h2 := (hσ (f a)).1.apply_mem_iff.2 h1
    exact Finset.mem_filter.1 (Finset.mem_coe.1 h2)
  refine ⟨fun a => σ (f a) a, fun a ha hb => ⟨(hmem a ha).1, ?_, (hmem a ha).2⟩, fun a ha b hb h => ?_⟩
  · obtain ⟨b, hb, hba, hfb⟩ := hb
    refine (hσ (f a)).1.apply_ne ⟨a, ?_, b, ?_, hba.symm⟩ ?_
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ha, rfl⟩)
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hb, hfb⟩)
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ha, rfl⟩)
  · have h1 : f a = f b := by rw [← (hmem a ha).2, ← (hmem b hb).2]; exact congrArg f h
    simp only [h1] at h
    exact (σ (f b)).injective h

variable {m : ℕ}

/-- The good labelings are at least the proportion `2048 ^ (-r)` of all, where `r` is the number of vertices that are
not leaves or have a nontrivial list. -/
theorem near_star_count {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree) (hm : 2 ≤ m) {B : ℕ} (hB : 1 ≤ B)
    {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} (hFc : ∀ v, (F v).card ≤ B)
    (hF : ∀ v, ∀ a ∈ F v, a ≠ 0 → m < a) (hZ : ∀ z ∈ Z, m < z) (Y : ℕ) (hYF : ∀ v, ∀ a ∈ F v, a ≤ Y)
    (hYZ : ∀ z ∈ Z, z ≤ Y) (hY : 8 * Y + 16 * m < m * m) (V : Finset (Fin (m + 1)))
    (hV : ∀ v, v ∈ V ↔ T.degree v ≠ 1 ∨ F v ≠ {0}) (hρ : 1024 * B ^ 2 * (V.card + Z.card) ≤ m) :
    m.factorial ≤ 2048 ^ V.card * goodCount T F Z := by
  have hr : 1024 * V.card ≤ m := by
    refine le_trans ?_ hρ
    have h1 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
    calc 1024 * V.card = 1024 * 1 * V.card := by ring
      _ ≤ 1024 * B ^ 2 * (V.card + Z.card) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
  -- the root is a leaf with a trivial list
  obtain ⟨r, hrV⟩ : ∃ r, r ∉ V := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun v _ => h v : (Finset.univ : Finset (Fin (m + 1))) ⊆ V)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨R, hR⟩ := exists_rooting hT r
  have hV' : ∀ v, v ∈ V ↔ (R.star v).card ≠ 1 ∨ F v ≠ {0} := fun v => by rw [hV, R.degree_eq_card_star]
  -- two edges at every vertex other than a leaf
  have h2 : ∀ v, ∃ P : Finset R.Coord, P ⊆ R.star v ∧ P.card ≤ 2 ∧ ((R.star v).card ≠ 1 → P.card = 2) := by
    intro v
    have h3 := R.star_card_pos (by omega) v
    by_cases h4 : (R.star v).card = 1
    · exact ⟨∅, Finset.empty_subset _, by simp, fun h => absurd h4 h⟩
    · obtain ⟨P, h5, h6⟩ := Finset.exists_subset_card_eq (show 2 ≤ (R.star v).card by omega)
      exact ⟨P, h5, h6.le, fun _ => h6⟩
  choose P hP1 hP2 hP3 using h2
  obtain ⟨W, hW⟩ : ∃ W, W = V.biUnion P := ⟨_, rfl⟩
  have hWc : W.card ≤ 2 * V.card := by
    rw [hW, mul_comm]; exact Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hP2 v
  -- the free leaves
  obtain ⟨fr, hfr⟩ : ∃ fr : Finset R.Coord, fr = Finset.univ.filter fun c => c.1 ∉ V ∧ c ∉ W := ⟨_, rfl⟩
  have hfr' : ∀ c, c ∈ fr ↔ c.1 ∉ V ∧ c ∉ W := fun c => by rw [hfr]; simp
  have hfrc : m ≤ fr.card + 3 * V.card := by
    have h3 : (Finset.univ : Finset R.Coord) ⊆ fr ∪ ((Finset.univ.filter fun c : R.Coord => c.1 ∈ V) ∪ W) := by
      intro c _
      by_cases h4 : c.1 ∈ V
      · simp [h4]
      · by_cases h5 : c ∈ W
        · simp [h5]
        · exact Finset.mem_union_left _ ((hfr' c).2 ⟨h4, h5⟩)
    have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_univ, R.card_coord] at h4
    have h5 : (Finset.univ.filter fun c : R.Coord => c.1 ∈ V).card ≤ V.card :=
      Finset.card_le_card_of_injOn (fun c => c.1) (fun c hc => (Finset.mem_filter.1 hc).2)
        fun _ _ _ _ h => Subtype.ext h
    omega
  have hparV : ∀ c : R.Coord, c.1 ∉ V → R.par c.1 ∈ V := by
    intro c hc
    have h3 := not_or.1 fun h => hc ((hV' _).2 h)
    exact (hV' _).2 (Or.inl (Rooting.star_par_ne_one hm (not_not.1 h3.1)))
  obtain ⟨nxt, hn1, hn2⟩ := exists_next fr fun c => R.par c.1
  obtain ⟨A, hA⟩ : ∃ A : Finset R.Coord, A = fr.filter fun g => ∃ g' ∈ fr, g' ≠ g ∧ R.par g'.1 = R.par g.1 :=
    ⟨_, rfl⟩
  have hAc : fr.card ≤ A.card + V.card := by
    have h3 := Finset.card_filter_add_card_filter_not (s := fr) fun g => ∃ g' ∈ fr, g' ≠ g ∧ R.par g'.1 = R.par g.1
    rw [← hA] at h3
    have h4 : (fr.filter fun g => ¬ ∃ g' ∈ fr, g' ≠ g ∧ R.par g'.1 = R.par g.1).card ≤ V.card := by
      refine Finset.card_le_card_of_injOn (fun g => R.par g.1) (fun g hg => ?_) fun g hg g' hg' h => ?_
      · exact hparV g ((hfr' g).1 (Finset.mem_filter.1 hg).1).1
      · by_contra h5
        exact (Finset.mem_filter.1 hg).2 ⟨g', (Finset.mem_filter.1 hg').1, Ne.symm h5, h.symm⟩
    omega
  have hs : R.StarData B F W V nxt A := by
    refine ⟨hB, hFc, hV', hR ▸ hrV, fun v hv => ?_, fun g hg => ?_, fun g hg g' hg' h => ?_⟩
    · obtain ⟨c, c', h3, h4⟩ := Finset.card_eq_two.1 (hP3 v hv)
      have h5 : c ∈ P v := by rw [h4]; simp
      have h6 : c' ∈ P v := by rw [h4]; simp
      have h7 : v ∈ V := (hV' v).2 (Or.inl hv)
      exact ⟨c, hW ▸ Finset.mem_biUnion.2 ⟨v, h7, h5⟩, c', hW ▸ Finset.mem_biUnion.2 ⟨v, h7, h6⟩, h3, hP1 v h5, hP1 v h6⟩
    · rw [hA] at hg
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hg
      obtain ⟨h5, h6, h7⟩ := hn1 g h3 h4
      exact ⟨((hfr' g).1 h3).1, ((hfr' g).1 h3).2, ((hfr' _).1 h5).1, ((hfr' _).1 h5).2, h6, h7⟩
    · rw [hA] at hg hg'
      exact hn2 g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1 h
  -- the vertices that can be settled
  obtain ⟨V', hV'd⟩ : ∃ V', V' = V.filter fun v => m ≤ 16 * (fr.filter fun h => R.par h.1 ≠ v).card := ⟨_, rfl⟩
  have hVV : V' ⊆ V := by rw [hV'd]; exact Finset.filter_subset _ _
  have hall := Rooting.settled_all (Z := Z) hs hVV hρ (by omega) fun v hv => by
    rw [hV'd] at hv
    refine ⟨fr.filter fun h => R.par h.1 ≠ v, fun h hh => ?_, (Finset.mem_filter.1 hv).2⟩
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hh
    exact ⟨((hfr' h).1 h3).1, ((hfr' h).1 h3).2, h4, hparV h ((hfr' h).1 h3).1⟩
  have hstart : m.factorial ≤ 4 ^ (2 * V.card) * (R.Settled F Z W ∅).card := by
    refine (Rooting.card_big_labelings W (by omega) W subset_rfl).trans ?_
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hWc) (Finset.card_le_card fun L hL => ?_)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hL).2, by simp, by simp⟩
  have hend : (R.Settled F Z W V').card ≤ goodCount T F Z := by
    rw [R.goodCount_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card fun L hL => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    refine Rooting.settled_good hm hs hF hZ hL Y (fun v hv hv' => ?_) hYF hYZ
    -- the sum at a vertex with very many leaves
    have h3 : 16 * (fr.filter fun h => R.par h.1 ≠ v).card < m := by
      by_contra h4
      rw [hV'd] at hv'
      exact hv' (Finset.mem_filter.2 ⟨hv, by omega⟩)
    obtain ⟨N, hN⟩ : ∃ N, N = fr.filter fun h => R.par h.1 = v := ⟨_, rfl⟩
    have h4 : N.card + (fr.filter fun h => R.par h.1 ≠ v).card = fr.card := by
      rw [hN]; exact Finset.card_filter_add_card_filter_not _
    have h5 : 7 * m ≤ 8 * N.card := by omega
    have hNm : N.card ≤ m := (Finset.card_le_univ _).trans_eq R.card_coord
    have hNs : N ⊆ R.star v := fun c hc => by
      rw [hN] at hc
      exact R.mem_star.2 (Or.inr (Finset.mem_filter.1 hc).2)
    have h6 : N.card * N.card ≤ 2 * R.sm L v + m := by
      have h7 := card_mul_card_le_sum (N.image (R.lab L))
      rw [Finset.card_image_of_injective _ fun _ _ h => Rooting.lab_inj h,
        Finset.sum_image fun _ _ _ _ h => Rooting.lab_inj h] at h7
      have h8 : ∑ c ∈ N, R.lab L c ≤ R.sm L v := Finset.sum_le_sum_of_subset hNs
      omega
    have h7 : 49 * (m * m) ≤ 64 * (N.card * N.card) := by
      have := Nat.mul_le_mul h5 h5
      nlinarith
    refine ⟨fun u hu => ?_, by omega⟩
    have h8 : R.sm L u ≤ m + (m - N.card) * m := by
      by_cases huV : u ∈ V
      · have h9 : R.star u ⊆ Finset.univ \ N := fun c hc => by
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
          rw [hN] at h
          obtain ⟨k1, k2⟩ := Finset.mem_filter.1 h
          rcases R.mem_star.1 hc with k3 | k3
          · exact ((hfr' c).1 k1).1 (k3 ▸ huV)
          · exact hu (k3.symm.trans k2)
        have h10 := Finset.card_le_card h9
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, R.card_coord] at h10
        calc R.sm L u ≤ (R.star u).card * m := by
              rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun c _ => Rooting.lab_le L c
          _ ≤ (m - N.card) * m := Nat.mul_le_mul_right _ h10
          _ ≤ _ := Nat.le_add_left _ _
      · have h9 := not_or.1 fun h => huV ((hV' u).2 h)
        obtain ⟨c, -, h10⟩ := Rooting.sm_leaf (L := L) (not_not.1 h9.1)
        rw [h10]
        exact (Rooting.lab_le L c).trans (Nat.le_add_right _ _)
    have h9 : 8 * ((m - N.card) * m) ≤ m * m := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  calc m.factorial ≤ 4 ^ (2 * V.card) * (128 ^ V.card * (R.Settled F Z W V').card) :=
        hstart.trans (Nat.mul_le_mul_left _ (hall.trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hVV)))))
    _ = 2048 ^ V.card * (R.Settled F Z W V').card := by
        rw [← mul_assoc, pow_mul, ← mul_pow]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ hend

/-- **Trees with few vertices other than leaves.** For every `δ > 0` there are `η > 0` and `M`, which
depend on `B`, `C` and `δ`, such that `N > 0` and `log (N / m!) ≥ -δ m` for every tree with `m ≥ M` edges, if at most
`η m` vertices are not leaves and the lists `F` and the set `Z` satisfy `IsSparseData B C η F Z`. -/
theorem near_star {B : ℕ} (hB : 1 ≤ B) {C δ : ℝ} (hC : 1 < C) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∀ (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ), IsSparseData B C η F Z →
        ((Finset.univ.filter fun v => T.degree v ≠ 1).card : ℝ) ≤ η * m →
          0 < goodCount T F Z ∧ -(δ * m) ≤ Real.log (goodCount T F Z / m.factorial) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine ⟨min (δ / 16) (1 / (3072 * B ^ 2)), by positivity, ⌈8 * C⌉₊ + 20, fun m hm T hT F Z hFZ hn => ?_⟩
  set η := min (δ / 16) (1 / (3072 * (B : ℝ) ^ 2)) with hη
  have hm10 : 10 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hCm : 8 * C + 20 ≤ m := by
    have h1 := Nat.le_ceil (8 * C)
    have h2 : ((⌈8 * C⌉₊ + 20 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at h2
    linarith
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin (m + 1)), V = Finset.univ.filter fun v => T.degree v ≠ 1 ∨ F v ≠ {0} := ⟨_, rfl⟩
  have hsp := hFZ.sparse
  have hVc : (V.card : ℝ) + Z.card ≤ 2 * η * m := by
    have h1 : V.card ≤ (Finset.univ.filter fun v => T.degree v ≠ 1).card +
        (Finset.univ.filter fun v => F v ≠ {0}).card := by
      rw [hV, Finset.filter_or]; exact Finset.card_union_le _ _
    have h2 : (V.card : ℝ) ≤ (Finset.univ.filter fun v => T.degree v ≠ 1).card +
        (Finset.univ.filter fun v => F v ≠ {0}).card := by exact_mod_cast h1
    linarith
  have hZ0 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
  have hη1 : η ≤ δ / 16 := min_le_left _ _
  have hη2 : η * (3072 * (B : ℝ) ^ 2) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hρ : 1024 * B ^ 2 * (V.card + Z.card) ≤ m := by
    have h1 : 1024 * (B : ℝ) ^ 2 * (V.card + Z.card) ≤ m := by
      have h2 := mul_le_mul_of_nonneg_left hVc (show (0 : ℝ) ≤ 1024 * (B : ℝ) ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right hη2 hm0.le
      linarith
    exact_mod_cast h1
  have hYle : ((⌊C * m⌋₊ : ℕ) : ℝ) ≤ C * m := Nat.floor_le (by positivity)
  have h0 := near_star_count hT (by omega) hB hFZ.card_le (fun v a ha h => (hFZ.offset_range v a ha h).1)
    (fun z hz => (hFZ.forbidden_range z hz).1) ⌊C * m⌋₊ (fun v a ha => by
      by_cases h : a = 0
      · rw [h]; exact Nat.zero_le _
      · exact Nat.le_floor (hFZ.offset_range v a ha h).2)
    (fun z hz => Nat.le_floor (hFZ.forbidden_range z hz).2) (by
      have h1 : 8 * ((⌊C * m⌋₊ : ℕ) : ℝ) + 16 * m < m * m := by nlinarith
      exact_mod_cast h1) V (fun v => by rw [hV]; simp) hρ
  have hfac : 0 < m.factorial := Nat.factorial_pos m
  have hpos : 0 < goodCount T F Z := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, mul_zero] at h0
    omega
  refine ⟨hpos, ?_⟩
  have hfac' : (0 : ℝ) < m.factorial := by exact_mod_cast hfac
  have hpos' : (0 : ℝ) < goodCount T F Z := by exact_mod_cast hpos
  have h1 : (m.factorial : ℝ) ≤ 2048 ^ V.card * goodCount T F Z := by exact_mod_cast h0
  have h2 : Real.log m.factorial ≤ V.card * Real.log 2048 + Real.log (goodCount T F Z) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) hpos'.ne']
    exact Real.log_le_log hfac' h1
  have h3 : Real.log 2048 ≤ 8 := by
    have h4 : Real.log 2048 = 11 * Real.log 2 := by
      rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    rw [h4]; linarith
  rw [Real.log_div hpos'.ne' hfac'.ne']
  have h4 : (V.card : ℝ) * Real.log 2048 ≤ V.card * 8 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have h5 := mul_le_mul_of_nonneg_right hη1 hm0.le
  linarith

end AntimagicTrees
