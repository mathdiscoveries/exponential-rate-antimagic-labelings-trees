/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeOk
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SumLaws

/-!
# The load of the sums in the model of a tree

The load of an integer `k` is the sum of the probabilities that a sum has the value `k`. The sums at the retained
vertices contribute at most the function `load` of the rate at the points of the interval of `k`, up to
a small error, and the additional forms for the donors contribute little, since there are few donors.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- A sum of nonnegative terms over a set that is covered by the values of a map. -/
theorem sum_le_of_cover {α ι : Type*} (s : Finset α) (t : Finset ι) (φ : ι → α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (h : ∀ a ∈ s, ∃ i ∈ t, φ i = a) : ∑ a ∈ s, f a ≤ ∑ i ∈ t, f (φ i) := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ t.image φ, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
          obtain ⟨i, hi, h1⟩ := h a ha
          exact Finset.mem_image.2 ⟨i, hi, h1⟩) fun a _ _ => hf a
    _ ≤ ∑ a ∈ t.image φ, ∑ i ∈ t.filter fun i => φ i = a, f (φ i) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨i, hi, h1⟩ := Finset.mem_image.1 ha
        have h2 := Finset.single_le_sum (f := fun i => f (φ i)) (fun i _ => hf _)
          (Finset.mem_filter.2 ⟨hi, h1⟩ : i ∈ t.filter fun i => φ i = a)
        simp only [h1] at h2
        exact h2
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

namespace Cut

variable {R : Rooting T} {G : R.Cut} {K r₀ : ℕ} {g : Fin m → Fin m → ℝ} {α ξ : ℝ} {N B : ℕ} {E C : ℝ} {r : ℕ}

/-- The probability of the value `k` of the sum over `s` in the piece of `c`. -/
def mu (G : R.Cut) (g : Fin m → Fin m → ℝ) (c : R.Coord) (s : Finset R.Coord) (k : ℕ) : ℝ :=
  uE fun X => (∏ v ∈ G.twosAt (G.pc c), R.fac G.ch g v X) * if val s X = k then 1 else 0

/-- The part of the load that comes from the sums at the retained vertices. -/
def mainLoad (G : R.Cut) (g : Fin m → Fin m → ℝ) (k : ℕ) : ℝ := ∑ v ∈ G.S, mu G g v (R.star v.1) k

/-- The part of the load that comes from the forms for the donors. -/
def donorLoad (G : R.Cut) (g : Fin m → Fin m → ℝ) (k : ℕ) : ℝ := ∑ d ∈ G.Dn, ∑ s ∈ rests d, mu G g d s k

theorem fac_pos (hn : Num G K r₀ g α ξ N B E C r) (v : R.Coord) (X : R.Coord → Fin m) : 0 < R.fac G.ch g v X :=
  (inv_pos.2 (by linarith [hn.one_le_E])).trans_le (hn.g_ge _ _)

theorem mu_nonneg (hn : Num G K r₀ g α ξ N B E C r) (c : R.Coord) (s : Finset R.Coord) (k : ℕ) : 0 ≤ mu G g c s k :=
  uE_nonneg hn.one_le_m fun X => mul_nonneg (Finset.prod_nonneg fun v _ => (fac_pos hn v X).le)
    (by split_ifs <;> norm_num)

theorem uE_prod_one (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (q : R.Coord) :
    uE (fun X => ∏ v ∈ G.twosAt q, R.fac G.ch g v X) = 1 := by
  have h1 := peel_down (R := R) (ch := G.ch) hn.one_le_m hn.row (G.twosAt q)
    (fun v hv => h.ch_par v (mem_twosAt.1 hv).1 (mem_twosAt.1 hv).2.1) (fun _ => 1) fun v _ X t => rfl
  simp only [mul_one] at h1
  rw [uE_const hn.one_le_m] at h1
  exact h1

/-- The probabilities of different values add up to at most one. -/
theorem sum_mu_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (c : R.Coord) (s : Finset R.Coord) (A : Finset ℕ) :
    ∑ k ∈ A, mu G g c s k ≤ 1 := by
  rw [← uE_prod_one h hn (G.pc c)]
  simp only [mu]
  rw [← uE_sum]
  refine uE_mono hn.one_le_m fun X => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  have h1 : 0 ≤ ∏ v ∈ G.twosAt (G.pc c), R.fac G.ch g v X := Finset.prod_nonneg fun v _ => (fac_pos hn v X).le
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact h1

/-- The load is at most the sum of the two parts. -/
theorem loadAt_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (k : ℕ) :
    loadAt G g α ξ N B k ≤ mainLoad G g k + donorLoad G g k := by
  have h1 : ∀ q : G.Row, (∑ p ∈ (G.model g α ξ N B).forms q, if p.1.card = 1 then 0 else
      uE fun X => (G.model g α ξ N B).Φ q X * if pv p X = k then 1 else 0) ≤
      (∑ v ∈ G.S.filter fun v => G.rowOf v = q, mu G g v (R.star v.1) k) +
        ∑ d ∈ G.Dn.filter fun d => G.rowOf d = q, ∑ s ∈ rests d, mu G g d s k := by
    intro q
    obtain ⟨f, hf⟩ : ∃ f : Finset R.Coord → ℝ, f = fun s => uE fun X => (∏ v ∈ G.twosAt q.1, R.fac G.ch g v X) *
        if val s X = k then 1 else 0 := ⟨_, rfl⟩
    have hf0 : ∀ s, 0 ≤ f s := fun s => by
      rw [hf]
      exact uE_nonneg hn.one_le_m fun X => mul_nonneg (Finset.prod_nonneg fun v _ => (fac_pos hn v X).le)
        (by split_ifs <;> norm_num)
    have hfmu : ∀ c, G.rowOf c = q → ∀ s, f s = mu G g c s k := fun c hc s => by
      have h2 : G.pc c = q.1 := congrArg Subtype.val hc
      rw [hf, mu, h2]
    have h2 : (∑ p ∈ (G.model g α ξ N B).forms q, if p.1.card = 1 then 0 else
        uE fun X => (G.model g α ξ N B).Φ q X * if pv p X = k then 1 else 0) =
        ∑ s ∈ (G.sets q.1).filter fun s => ¬ s.card = 1, f s := by
      change ∑ p ∈ (G.sets q.1).image (fun s => (s, 0)), _ = _
      rw [Finset.sum_image fun s _ s' _ h => (Prod.ext_iff.1 h).1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h3 : s.card = 1
      · simp [h3]
      · simp only [h3, ite_false, not_false_eq_true, ite_true, hf, pv, add_zero]
        rfl
    rw [h2]
    have h3 : (G.sets q.1).filter (fun s => ¬ s.card = 1) ⊆
        ((G.S.filter fun v => G.rowOf v = q).image fun v => R.star v.1) ∪
          (G.Dn.filter fun d => G.rowOf d = q).biUnion rests := by
      intro s hs
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hs
      rcases mem_sets.1 h4 with ⟨c, -, rfl⟩ | ⟨v, hv, h6, rfl⟩ | ⟨d, hd, h6, h7⟩
      · exact absurd (Finset.card_singleton c) h5
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, Subtype.ext h6⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, Finset.mem_filter.2 ⟨hd, Subtype.ext h6⟩, h7⟩)
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun s _ _ => hf0 s).trans ?_
    have h4 := Finset.sum_union_inter (s₁ := (G.S.filter fun v => G.rowOf v = q).image fun v => R.star v.1)
      (s₂ := (G.Dn.filter fun d => G.rowOf d = q).biUnion rests) (f := f)
    have h5 := Finset.sum_nonneg fun s (_ : s ∈ ((G.S.filter fun v => G.rowOf v = q).image fun v => R.star v.1) ∩
      (G.Dn.filter fun d => G.rowOf d = q).biUnion rests) => hf0 s
    have h6 : ∑ s ∈ (G.S.filter fun v => G.rowOf v = q).image (fun v => R.star v.1), f s ≤
        ∑ v ∈ G.S.filter fun v => G.rowOf v = q, mu G g v (R.star v.1) k := by
      refine (sum_le_of_cover _ (G.S.filter fun v => G.rowOf v = q) (fun v => R.star v.1) f hf0 fun s hs => ?_).trans_eq ?_
      · obtain ⟨v, hv, h7⟩ := Finset.mem_image.1 hs; exact ⟨v, hv, h7⟩
      · exact Finset.sum_congr rfl fun v hv => hfmu v (Finset.mem_filter.1 hv).2 _
    have h7 : ∑ s ∈ (G.Dn.filter fun d => G.rowOf d = q).biUnion rests, f s ≤
        ∑ d ∈ G.Dn.filter fun d => G.rowOf d = q, ∑ s ∈ rests d, mu G g d s k := by
      have h8 := sum_le_of_cover ((G.Dn.filter fun d => G.rowOf d = q).biUnion rests)
        ((G.Dn.filter fun d => G.rowOf d = q).sigma fun d => rests d) (fun x => x.2) f hf0 fun s hs => by
          obtain ⟨d, hd, h7⟩ := Finset.mem_biUnion.1 hs
          exact ⟨⟨d, s⟩, Finset.mem_sigma.2 ⟨hd, h7⟩, rfl⟩
      refine h8.trans_eq ?_
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun s _ => hfmu d (Finset.mem_filter.1 hd).2 s
    linarith
  rw [loadAt, mainLoad, donorLoad, ← Finset.sum_fiberwise_of_maps_to (s := G.S) (t := Finset.univ) (g := G.rowOf)
    fun _ _ => Finset.mem_univ _, ← Finset.sum_fiberwise_of_maps_to (s := G.Dn) (t := Finset.univ) (g := G.rowOf)
    fun _ _ => Finset.mem_univ _, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => h1 q

/-- The indicator of a value of a form does not depend on the other coordinates. -/
theorem free_val {c : R.Coord} {s : Finset R.Coord} (hc : c ∉ s) (k : ℕ) :
    Free c fun X : R.Coord → Fin m => if val s X = k then (1 : ℝ) else 0 := fun X t => by
  have h1 : val s (Function.update X c t) = val s X :=
    Finset.sum_congr rfl fun c' hc' => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hc' hc)]
  simp only [h1]

/-- Only the factor at `v` matters for a form with places at `v`. -/
theorem mu_eq (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) {c v : R.Coord} (hv : v ∈ G.S) (hc : G.pc c = G.pc v)
    {s : Finset R.Coord} (hs : s ⊆ R.star v.1) (k : ℕ) :
    mu G g c s k = uE fun X => (if (R.star v.1).card = 2 then R.fac G.ch g v X else 1) *
      if val s X = k then 1 else 0 := by
  rw [mu, hc, peel_star hn.one_le_m hn.row hn.col (G.twosAt (G.pc v))
    (fun v hv => h.ch_par v (mem_twosAt.1 hv).1 (mem_twosAt.1 hv).2.1) v
    (fun X => if val s X = k then (1 : ℝ) else 0) fun c' hc' => free_val (fun h' => hc' (hs h')) k]
  have h1 : v ∈ G.twosAt (G.pc v) ↔ (R.star v.1).card = 2 := by rw [mem_twosAt]; simp [hv]
  simp only [h1]

/-- A form for a donor has every value with probability at most `E / m`. -/
theorem mu_rest_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) {d : R.Coord} (hd : d ∈ G.Dn)
    {s : Finset R.Coord} (hs : s ∈ rests d) (k : ℕ) : mu G g d s k ≤ E * (m : ℝ)⁻¹ := by
  obtain ⟨w, h1, h2, h3⟩ := mem_rests.1 hs
  obtain ⟨v, hv, rfl⟩ := h.dn_end d hd w h1 h2
  rw [mu_eq h hn hv (h.star_pc v hv d h1) (h3 ▸ Finset.erase_subset _ _) k]
  refine (uE_mono hn.one_le_m fun X => mul_le_mul_of_nonneg_right (b := (if (R.star v.1).card = 2 then R.fac G.ch g v X else 1))
    (c := E) ?_ (by split_ifs <;> norm_num)).trans ?_
  · split_ifs
    · exact hn.g_le _ _
    · exact hn.one_le_E
  · rw [uE_mul_left]
    exact mul_le_mul_of_nonneg_left (uE_val_le hn.one_le_m (rests_nonempty hs) k) (by linarith [hn.one_le_E])

theorem donorLoad_nonneg (hn : Num G K r₀ g α ξ N B E C r) (k : ℕ) : 0 ≤ donorLoad G g k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mu_nonneg hn _ _ _

theorem donorLoad_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (k : ℕ) :
    donorLoad G g k ≤ 2 * G.Dn.card * (E * (m : ℝ)⁻¹) := by
  have hE := hn.one_le_E
  have h1 : ∀ d ∈ G.Dn, ∑ s ∈ rests d, mu G g d s k ≤ 2 * (E * (m : ℝ)⁻¹) := by
    intro d hd
    refine (Finset.sum_le_card_nsmul _ _ _ fun s hs => mu_rest_le h hn hd hs k).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_rests d) (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_
  rw [nsmul_eq_mul]; ring

theorem sum_donorLoad_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (A : Finset ℕ) :
    ∑ k ∈ A, donorLoad G g k ≤ 2 * G.Dn.card := by
  simp only [donorLoad]
  rw [Finset.sum_comm]
  have h1 : ∀ d ∈ G.Dn, ∑ k ∈ A, ∑ s ∈ rests d, mu G g d s k ≤ 2 := by
    intro d _
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun s _ => sum_mu_le h hn d s A).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast card_rests d
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_
  rw [nsmul_eq_mul]; ring

theorem sum_mainLoad_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (A : Finset ℕ) :
    ∑ k ∈ A, mainLoad G g k ≤ m := by
  simp only [mainLoad]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => sum_mu_le h hn v _ A).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_univ _).trans_eq R.card_coord

/-- The bounds for the laws of the sums, with error `η`, for the integers `k` and all numbers of edges up to `K`. -/
structure Laws (u v : ℝ → ℝ) (g : Fin m → Fin m → ℝ) (K : ℕ) (η : ℝ) : Prop where
  /-- The law of the sum of two labels with the density `g`. -/
  two : ∀ k : ℕ, ∀ s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m),
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (if (i : ℕ) + 1 + ((j : ℕ) + 1) = k then g i j else 0) ≤
      sumDensity (prodDensity u v) s + η
  /-- The law of the sum of `d` independent labels. -/
  many : ∀ {I : Type} [Fintype I] (A : Finset I), 3 ≤ A.card → A.card ≤ K → ∀ k : ℕ,
    ∀ s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m),
      (m : ℝ) * uE (fun X : I → Fin m => if val A X = k then (1 : ℝ) else 0) ≤ uniformSum A.card s + η

/-- The law of the sum at a retained vertex. -/
theorem mu_star_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) {u w : ℝ → ℝ} {η : ℝ} (hl : Laws u w g K η)
    {v : R.Coord} (hv : v ∈ G.S) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m)) :
    (m : ℝ) * mu G g v (R.star v.1) k ≤
      (if (R.star v.1).card = 2 then sumDensity (prodDensity u w) s else uniformSum (R.star v.1).card s) + η := by
  have hm' : (m : ℝ) ≠ 0 := by have := hn.one_le_m; positivity
  rw [mu_eq h hn hv rfl subset_rfl k]
  by_cases h2 : (R.star v.1).card = 2
  · simp only [h2, ite_true]
    have hp := h.ch_par v hv h2
    have hne : v ≠ G.ch v := fun h' => R.par_ne v.2 (by rw [← h'] at hp; exact hp)
    have hst : R.star v.1 = {v, G.ch v} := by
      refine (Finset.eq_of_subset_of_card_le (fun c hc => ?_) (by rw [h2, Finset.card_pair hne])).symm
      rcases Finset.mem_insert.1 hc with h3 | h3
      · rw [h3]; exact mem_star_self v
      · rw [Finset.mem_singleton.1 h3]; exact R.mem_star.2 (Or.inr hp)
    have h3 := uE_two hn.one_le_m hne fun i j => if (i : ℕ) + 1 + ((j : ℕ) + 1) = k then g i j else 0
    have h4 : (fun X : R.Coord → Fin m => R.fac G.ch g v X * if val (R.star v.1) X = k then (1 : ℝ) else 0) =
        fun X => if (X v : ℕ) + 1 + ((X (G.ch v) : ℕ) + 1) = k then g (X v) (X (G.ch v)) else 0 := by
      funext X
      rw [hst, val, Finset.sum_pair hne, fac]
      split_ifs <;> simp
    rw [h4, h3, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]
    exact hl.two k s hs
  · simp only [h2, ite_false, one_mul]
    have h3 := h.card_ne v hv
    have h4 := Finset.card_pos.2 ⟨v, mem_star_self v⟩
    exact hl.many (R.star v.1) (by omega) (h.card_le v hv) k s hs

/-- **The load** of the sums at the retained vertices is at most the function `load` of the rate, up to
the error `η`. -/
theorem mainLoad_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) {u w : ℝ → ℝ} {η M : ℝ} (hη : 0 ≤ η)
    (hp : IsPotential u w M) (hl : Laws u w g K η) {k : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m)) :
    mainLoad G g k ≤ load (prodDensity u w) T s + η := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hn.one_le_m
  obtain ⟨t, ht⟩ : ∃ t, t = sumDensity (prodDensity u w) s := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact hp.sumDensity_nonneg s
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun d => if d = 2 then t else uniformSum d s := ⟨_, rfl⟩
  have h1 : (m : ℝ) * mainLoad G g k ≤ ∑ v ∈ G.S, f (R.star v.1).card + m * η := by
    rw [mainLoad, Finset.mul_sum]
    refine (Finset.sum_le_sum fun v hv => mu_star_le h hn hl hv hs).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hf, ht]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hη)
    exact_mod_cast (Finset.card_le_univ _).trans_eq R.card_coord
  have hf0 : ∀ d, 2 ≤ d → 0 ≤ f d := fun d hd => by
    rw [hf]; dsimp only; split_ifs
    · exact ht0
    · exact (uniformSum_basic' (by omega)).2.1 s
  have hcard : ∀ d, ((G.S.filter fun v => (R.star v.1).card = d).card : ℝ) ≤ numDegree T d := by
    intro d
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun _ _ _ _ h => Subtype.ext h)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [R.degree_eq_card_star]
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
  have h2 : ∑ v ∈ G.S, f (R.star v.1).card ≤ numDegree T 2 * t + ∑ d ∈ Finset.Icc 3 m, (numDegree T d : ℝ) * uniformSum d s := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := G.S) (t := insert 2 (Finset.Icc 3 m)) (g := fun v => (R.star v.1).card)
      fun v hv => ?_, Finset.sum_insert (by simp)]
    · refine add_le_add ?_ (Finset.sum_le_sum fun d hd => ?_)
      · rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]
        have : f 2 = t := by rw [hf]; simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (hcard 2) ht0
      · have hd3 := (Finset.mem_Icc.1 hd).1
        rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]
        have : f d = uniformSum d s := by rw [hf]; exact ite_eq_right (by omega)
        rw [← this]
        exact mul_le_mul_of_nonneg_right (hcard d) (hf0 d (by omega))
    · have h3 := h.card_ne v hv
      have h4 := Finset.card_pos.2 ⟨v, mem_star_self v⟩
      have h5 : (R.star v.1).card ≤ m := (Finset.card_le_univ _).trans_eq R.card_coord
      rw [Finset.mem_insert, Finset.mem_Icc]
      omega
  rw [load, ← ht]
  have h3 := h1.trans (add_le_add_left h2 _)
  have h4 : (m : ℝ) * ((numDegree T 2 * t + ∑ d ∈ Finset.Icc 3 m, (numDegree T d : ℝ) * uniformSum d s) / m + η) =
      numDegree T 2 * t + ∑ d ∈ Finset.Icc 3 m, (numDegree T d : ℝ) * uniformSum d s + m * η := by
    field_simp
  exact le_of_mul_le_mul_left (h3.trans_eq h4.symm) hm'

end Cut

end Rooting

end AntimagicTrees
