/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.PathSpider
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.CountEquiv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Section 1 of the written proof: the count for the trees `B_{m,k}`

The tree is rooted at the hub. For the leg `i` write `y i` for the label at the hub and `x i` for the outer
label. An antimagic labeling has `x i + y i > m`, or `x i + y i` is one of the labels `y j`; and for `m ≥ 100` and
`10 k ≤ m` it is enough that the sums `x i + y i` are distinct and larger than `m`. Counting the choices in both
cases gives `spider_count`, for `m ≥ 100` and `1 ≤ k ≤ m / 10`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- A sum of a monotone function over a set of positive integers is least for the first integers. -/
theorem sum_range_le_sum_of_monotone (φ : ℕ → ℕ) (hφ : Monotone φ) (s : Finset ℕ) :
    (∀ y ∈ s, 1 ≤ y) → ∑ j ∈ Finset.range s.card, φ (j + 1) ≤ ∑ y ∈ s, φ y := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro h
    have h1 : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [Finset.card_insert_of_notMem h1, Finset.sum_range_succ, Finset.sum_insert h1, add_comm]
    refine Nat.add_le_add (hφ ?_) (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
    have h2 : s ⊆ Finset.Ico 1 a := fun y hy =>
      Finset.mem_Ico.2 ⟨h y (Finset.mem_insert_of_mem hy), ha y hy⟩
    have h3 := Finset.card_le_card h2
    rw [Nat.card_Ico] at h3
    have h4 := h a (Finset.mem_insert_self _ _)
    omega

theorem two_mul_sum_range (n : ℕ) : 2 * ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

section

variable {m k : ℕ} (h : 2 * k ≤ m)

/-- The two edges of a leg: `inl i` is the edge at the hub, `inr i` the outer edge. -/
def legEdge : Fin k ⊕ Fin k ↪ (spiderRooting m k h).Coord where
  toFun
    | .inl i => ⟨⟨i + 1, by omega⟩, fun h0 => by
        have := Fin.ext_iff.1 h0
        change (i : ℕ) + 1 = 0 at this
        omega⟩
    | .inr i => ⟨⟨m - k + (i + 1), by omega⟩, fun h0 => by
        have := Fin.ext_iff.1 h0
        change m - k + ((i : ℕ) + 1) = 0 at this
        omega⟩
  inj' := by
    rintro (i | i) (j | j) hij <;>
      simp only [Subtype.mk.injEq, Fin.mk.injEq] at hij <;>
      first
        | (congr 1; exact Fin.ext (by omega))
        | (exfalso; omega)

theorem vsum_leaf (x : (spiderRooting m k h).Coord → ℕ) (c : (spiderRooting m k h).Coord)
    (hc : k < (c.1 : ℕ)) : (spiderRooting m k h).vsum x c = x c := by
  rw [Rooting.vsum, show (spiderRooting m k h).star c = {c} from ?_, Finset.sum_singleton]
  ext d
  have h2 := d.1.isLt
  have h3 := c.1.isLt
  have h1 : (d.1 : ℕ) ≠ 0 := fun h' => d.2 (Fin.ext h')
  rw [spider_mem_star h, Finset.mem_singleton, Subtype.ext_iff, Fin.ext_iff]
  omega

theorem vsum_leg (x : (spiderRooting m k h).Coord → ℕ) (i : Fin k) :
    (spiderRooting m k h).vsum x (legEdge h (.inl i)) =
      x (legEdge h (.inl i)) + x (legEdge h (.inr i)) := by
  have h0 : legEdge h (.inl i) ≠ legEdge h (.inr i) := fun h1 =>
    Sum.inl_ne_inr ((legEdge h).injective h1)
  rw [Rooting.vsum, show (spiderRooting m k h).star (legEdge h (.inl i)) =
    {legEdge h (.inl i), legEdge h (.inr i)} from ?_, Finset.sum_pair h0]
  ext d
  have h2 := d.1.isLt
  have h1 : (d.1 : ℕ) ≠ 0 := fun h' => d.2 (Fin.ext h')
  rw [spider_mem_star h, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Fin.ext_iff,
    Subtype.ext_iff, Fin.ext_iff]
  simp only [legEdge, Function.Embedding.coeFn_mk]
  omega

theorem exists_leg (c : (spiderRooting m k h).Coord) (hc : (c.1 : ℕ) ≤ k) :
    ∃ i, c = legEdge h (.inl i) := by
  have h1 : (c.1 : ℕ) ≠ 0 := fun h' => c.2 (Fin.ext h')
  refine ⟨⟨c.1 - 1, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
  simp only [legEdge, Function.Embedding.coeFn_mk]
  omega

/-- The necessary condition on the two labels of a leg. -/
theorem leg_condition (L : (spiderRooting m k h).Coord ≃ Fin m)
    (hL : Function.Injective ((spiderRooting m k h).vsum ((spiderRooting m k h).lab L))) (i : Fin k) :
    m < (L (legEdge h (.inl i)) : ℕ) + 1 + (L (legEdge h (.inr i)) + 1) ∨
      ∃ j, (L (legEdge h (.inl i)) : ℕ) + 1 + (L (legEdge h (.inr i)) + 1) =
        (L (legEdge h (.inl j)) : ℕ) + 1 := by
  by_contra hcon
  rw [not_or, not_lt, not_exists] at hcon
  obtain ⟨h1, h2⟩ := hcon
  set s := (L (legEdge h (.inl i)) : ℕ) + 1 + (L (legEdge h (.inr i)) + 1) with hs
  let c := L.symm ⟨s - 1, by omega⟩
  have h3 : (spiderRooting m k h).lab L c = s := by
    rw [Rooting.lab, L.apply_symm_apply]
    simp only
    omega
  by_cases hc : k < (c.1 : ℕ)
  · have h4 := vsum_leaf h ((spiderRooting m k h).lab L) c hc
    have h5 := vsum_leg h ((spiderRooting m k h).lab L) i
    have h6 : (c : Fin (m + 1)) = legEdge h (.inl i) := hL (by rw [h4, h5, h3]; rfl)
    have h7 := i.isLt
    rw [h6] at hc
    simp only [legEdge, Function.Embedding.coeFn_mk] at hc
    omega
  · obtain ⟨j, hj⟩ := exists_leg h c (by omega)
    exact h2 j (by rw [← hj]; exact h3.symm)

/-- The sum at the hub exceeds `2 m`. -/
theorem hub_large (L : (spiderRooting m k h).Coord ≃ Fin m) (hm : 100 ≤ m) (hk : 10 * k ≤ m) :
    2 * m < (spiderRooting m k h).vsum ((spiderRooting m k h).lab L) (spiderRooting m k h).root := by
  have hinj : Function.Injective ((spiderRooting m k h).lab L) := fun a b hab =>
    L.injective (Fin.ext (by simpa [Rooting.lab] using hab))
  have h1 : ((spiderRooting m k h).star (spiderRooting m k h).root).card = m - k := by
    rw [← (spiderRooting m k h).degree_eq_card_star]
    exact spider_degree_hub h
  have h2 := sum_range_le_sum_of_monotone id monotone_id (((spiderRooting m k h).star (spiderRooting m k h).root).image ((spiderRooting m k h).lab L)) (by
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    exact Nat.succ_pos _)
  rw [Finset.sum_image fun a _ b _ hab => hinj hab, Finset.card_image_of_injective _ hinj, h1] at h2
  have h3 := two_mul_sum_range (m - k)
  have h4 : 90 * (m - k + 1) ≤ (m - k) * (m - k + 1) := Nat.mul_le_mul_right _ (by omega)
  simp only [id] at h2
  change 2 * m < ∑ c ∈ (spiderRooting m k h).star (spiderRooting m k h).root, (spiderRooting m k h).lab L c
  omega

/-- The sufficient condition on the labels of the legs. -/
theorem antimagic_of_legs (L : (spiderRooting m k h).Coord ≃ Fin m) (hm : 100 ≤ m) (hk : 10 * k ≤ m)
    (h1 : ∀ i, m < (L (legEdge h (.inl i)) : ℕ) + 1 + (L (legEdge h (.inr i)) + 1))
    (h2 : Function.Injective fun i =>
      (L (legEdge h (.inl i)) : ℕ) + 1 + (L (legEdge h (.inr i)) + 1)) :
    Function.Injective ((spiderRooting m k h).vsum ((spiderRooting m k h).lab L)) := by
  have key : ∀ v : Fin (m + 1), v = (spiderRooting m k h).root ∨ (∃ i, v = legEdge h (.inl i)) ∨
      ∃ c : (spiderRooting m k h).Coord, k < (c.1 : ℕ) ∧ v = c := by
    intro v
    by_cases hv : v = (spiderRooting m k h).root
    · exact Or.inl hv
    · by_cases hc : k < (v : ℕ)
      · exact Or.inr (Or.inr ⟨⟨v, hv⟩, hc, rfl⟩)
      · obtain ⟨i, hi⟩ := exists_leg h ⟨v, hv⟩ (by simpa using hc)
        exact Or.inr (Or.inl ⟨i, Subtype.ext_iff.1 hi⟩)
  have hhub := hub_large h L hm hk
  have hleg : ∀ i, (spiderRooting m k h).vsum ((spiderRooting m k h).lab L) (legEdge h (.inl i)) =
      (L (legEdge h (.inl i)) : ℕ) + 1 + (L (legEdge h (.inr i)) + 1) := fun i =>
    vsum_leg h ((spiderRooting m k h).lab L) i
  have hleaf : ∀ c : (spiderRooting m k h).Coord, k < (c.1 : ℕ) → (spiderRooting m k h).vsum ((spiderRooting m k h).lab L) c = (L c : ℕ) + 1 := fun c hc =>
    vsum_leaf h ((spiderRooting m k h).lab L) c hc
  have b1 : ∀ c, (L c : ℕ) < m := fun c => (L c).isLt
  intro v w hvw
  rcases key v with rfl | ⟨i, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases key w with rfl | ⟨j, rfl⟩ | ⟨d, hd, rfl⟩
  · rfl
  · rw [hleg] at hvw
    have := b1 (legEdge h (.inl j))
    have := b1 (legEdge h (.inr j))
    omega
  · rw [hleaf d hd] at hvw
    have := b1 d
    omega
  · rw [hleg] at hvw
    have := b1 (legEdge h (.inl i))
    have := b1 (legEdge h (.inr i))
    omega
  · rw [hleg, hleg] at hvw
    rw [h2 hvw]
  · rw [hleg, hleaf d hd] at hvw
    have := b1 d
    have := h1 i
    omega
  · rw [hleaf c hc] at hvw
    have := b1 c
    omega
  · rw [hleg, hleaf c hc] at hvw
    have := b1 c
    have := h1 j
    omega
  · rw [hleaf c hc, hleaf d hd] at hvw
    have h3 : L c = L d := Fin.ext (by omega)
    rw [L.injective h3]

/-! ## The upper bound -/

include h in
/-- At most `(m (m + 1 + 2 k))^k (m - 2 k)! / 2^k` antimagic labelings. -/
theorem spider_upper : 2 ^ k * antimagicCount (spider m k) ≤
    (m * (m + 1 + 2 * k)) ^ k * (m - 2 * k).factorial := by
  rw [(spiderRooting m k h).antimagicCount_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Sx : (Fin k → Fin m) → Fin k → Finset (Fin m) := fun y i =>
    Finset.univ.filter fun x => m < (y i : ℕ) + 1 + (x + 1) ∨
      ∃ j, (y i : ℕ) + 1 + (x + 1) = (y j : ℕ) + 1
  let P : Finset (Fin k ⊕ Fin k → Fin m) := Finset.univ.filter fun p =>
    ∀ i, p (.inr i) ∈ Sx (fun j => p (.inl j)) i
  have hcard : Fintype.card (spiderRooting m k h).Coord = Fintype.card (Fin m) := by
    rw [Rooting.card_coord, Fintype.card_fin]
  have h1 : (Finset.univ.filter fun L : (spiderRooting m k h).Coord ≃ Fin m =>
      Function.Injective ((spiderRooting m k h).vsum ((spiderRooting m k h).lab L))).card ≤
        P.card * (m - 2 * k).factorial := by
    have h2 := card_restrict hcard (legEdge h) P
    rw [Rooting.card_coord, Fintype.card_sum, Fintype.card_fin, ← two_mul] at h2
    refine (Finset.card_le_card fun L hL => ?_).trans
      (h2.le.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)))
    rw [Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, leg_condition h L hL.2 i⟩
  have hS : ∀ y i, (Sx y i).card ≤ (y i : ℕ) + 1 + k := by
    intro y i
    have h3 : Sx y i ⊆ (Finset.univ.filter fun x : Fin m => m < (y i : ℕ) + 1 + (x + 1)) ∪
        Finset.univ.filter fun x : Fin m => ∃ j, (y i : ℕ) + 1 + (x + 1) = (y j : ℕ) + 1 := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact (Finset.mem_filter.1 hx).2.imp (fun h => ⟨Finset.mem_univ _, h⟩) fun h => ⟨Finset.mem_univ _, h⟩
    refine (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · rw [← Finset.card_map Fin.valEmbedding]
      refine (Finset.card_le_card (t := Finset.Ico (m - (y i + 1)) m) fun n hn => ?_).trans ?_
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hn
        have := (Finset.mem_filter.1 hx).2
        have := x.isLt
        rw [Finset.mem_Ico, Fin.valEmbedding_apply]
        omega
      · rw [Nat.card_Ico]
        omega
    · refine (Finset.card_le_card_of_forall_subsingleton (t := (Finset.univ : Finset (Fin k)))
        (fun (x : Fin m) (j : Fin k) => (y i : ℕ) + 1 + ((x : ℕ) + 1) = (y j : ℕ) + 1) (fun x hx => ?_)
        fun j _ a ha b hb => ?_).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
      · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hx).2
        exact ⟨j, Finset.mem_univ _, hj⟩
      · have h4 := ha.2
        have h5 := hb.2
        exact Fin.ext (by omega)
  have hP : P.card ≤ (∑ y : Fin m, ((y : ℕ) + 1 + k)) ^ k := by
    have h4 : P.card = ∑ y : Fin k → Fin m, (Fintype.piFinset (Sx y)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_nbij' (fun p => ⟨fun j => p (.inl j), fun j => p (.inr j)⟩)
        (fun q => Sum.elim q.1 q.2) (fun p hp => ?_) (fun q hq => ?_) (fun p _ => ?_) fun q _ => ?_
      · rw [Finset.mem_coe, Finset.mem_sigma]
        exact ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 (Finset.mem_filter.1 hp).2⟩
      · rw [Finset.mem_coe, Finset.mem_sigma] at hq
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.1 hq.2⟩
      · funext j
        cases j <;> rfl
      · rfl
    rw [h4]
    calc ∑ y : Fin k → Fin m, (Fintype.piFinset (Sx y)).card
        ≤ ∑ y : Fin k → Fin m, ∏ i, ((y i : ℕ) + 1 + k) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Fintype.card_piFinset]
          exact Finset.prod_le_prod fun i _ => hS y i
      _ = (∑ y : Fin m, ((y : ℕ) + 1 + k)) ^ k := by
          rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h5 : 2 * ∑ y : Fin m, ((y : ℕ) + 1 + k) = m * (m + 1 + 2 * k) := by
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range fun j => j + 1, mul_add, two_mul_sum_range]
    simp
    ring
  calc 2 ^ k * _ ≤ 2 ^ k * ((∑ y : Fin m, ((y : ℕ) + 1 + k)) ^ k * (m - 2 * k).factorial) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ hP))
    _ = _ := by rw [← mul_assoc, ← mul_pow, h5]

/-! ## The lower bound -/

/-- The choices of the labels of the first `r` legs that keep all labels distinct and all sums `x i + y i`
distinct and larger than `m`. -/
def legChoices (m r : ℕ) : Finset (Fin r → Fin m × Fin m) := Finset.univ.filter fun p =>
  Function.Injective (Sum.elim (fun i => (p i).1) fun i => (p i).2) ∧
    (∀ i, m < ((p i).1 : ℕ) + 1 + ((p i).2 + 1)) ∧
    Function.Injective fun i => ((p i).1 : ℕ) + 1 + ((p i).2 + 1)

end

/-- The next leg: `2 c ≥ (m - 4 r)² - 2 (r + 1) m` pairs of labels are possible. -/
theorem legChoices_step (m r : ℕ) (hr : 4 * r < m) (c : ℕ)
    (hc : 2 * c + 2 * (r + 1) * m ≤ (m - 4 * r) * (m - 4 * r) + 1) :
    c * (legChoices m r).card ≤ (legChoices m (r + 1)).card := by
  let used : (Fin r → Fin m × Fin m) → Finset (Fin m) := fun p =>
    Finset.univ.image (Sum.elim (fun i => (p i).1) fun i => (p i).2)
  let E : (Fin r → Fin m × Fin m) → Finset (Fin m × Fin m) := fun p =>
    ((used p)ᶜ ×ˢ (used p)ᶜ).filter fun q => m < (q.1 : ℕ) + 1 + (q.2 + 1) ∧ q.1 ≠ q.2 ∧
      ∀ i, (q.1 : ℕ) + 1 + (q.2 + 1) ≠ ((p i).1 : ℕ) + 1 + ((p i).2 + 1)
  refine mul_card_le_of_snoc _ _ E (fun p hp => ?_) fun p hp q hq => ?_
  · have hu : (used p).card ≤ 2 * r := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      omega
    have hu' : m - 2 * r ≤ (used p)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    let G := ((used p)ᶜ ×ˢ (used p)ᶜ).filter fun q => m < (q.1 : ℕ) + 1 + (q.2 + 1)
    have hG1 : 2 * G.card ≥ (m - 4 * r) * (m - 4 * r + 1) := by
      have h1 : G.card = ∑ y ∈ (used p)ᶜ, ((used p)ᶜ.filter fun x : Fin m => m < (y : ℕ) + 1 + (x + 1)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm
      have h2 : ∀ y ∈ (used p)ᶜ, (y : ℕ) + 1 - 2 * r ≤
          ((used p)ᶜ.filter fun x : Fin m => m < (y : ℕ) + 1 + (x + 1)).card := by
        intro y _
        have h3 : (Finset.univ.filter fun x : Fin m => m < (y : ℕ) + 1 + (x + 1)) ⊆
            ((used p)ᶜ.filter fun x : Fin m => m < (y : ℕ) + 1 + (x + 1)) ∪ used p := by
          intro x hx
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
          by_cases hxu : x ∈ used p
          · exact Or.inr hxu
          · exact Or.inl ⟨hxu, (Finset.mem_filter.1 hx).2⟩
        have h4 : (y : ℕ) + 1 ≤ (Finset.univ.filter fun x : Fin m => m < (y : ℕ) + 1 + (x + 1)).card := by
          have h5 : (Finset.univ.filter fun x : Fin m => m < (y : ℕ) + 1 + (x + 1)).map Fin.valEmbedding =
              Finset.Ico (m - (y + 1)) m := by
            ext n
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
              Finset.mem_Ico]
            constructor
            · rintro ⟨x, hx, rfl⟩
              have := x.isLt
              omega
            · rintro ⟨h6, h7⟩
              exact ⟨⟨n, h7⟩, by simp only; omega, rfl⟩
          rw [← Finset.card_map Fin.valEmbedding, h5, Nat.card_Ico]
          have := y.isLt
          omega
        have h5 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
        omega
      have h3 := sum_range_le_sum_of_monotone (fun y => y - 2 * r) (fun a b hab => Nat.sub_le_sub_right hab _)
        ((used p)ᶜ.image fun y : Fin m => (y : ℕ) + 1) (by
          intro y hy
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
          exact Nat.succ_pos _)
      have hinj : Function.Injective fun y : Fin m => (y : ℕ) + 1 := fun a b hab =>
        Fin.ext (Nat.succ_injective hab)
      rw [Finset.sum_image fun a _ b _ hab => hinj hab, Finset.card_image_of_injective _ hinj] at h3
      have h4 : ∑ j ∈ Finset.range (m - 2 * r), (j + 1 - 2 * r) ≤
          ∑ j ∈ Finset.range (used p)ᶜ.card, (j + 1 - 2 * r) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hu')
      have h5 : ∑ j ∈ Finset.range (m - 4 * r), (j + 1) ≤
          ∑ j ∈ Finset.range (m - 2 * r), (j + 1 - 2 * r) := by
        rw [show m - 2 * r = 2 * r + (m - 4 * r) by omega, Finset.sum_range_add]
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) (Nat.le_add_left _ _)
        omega
      have h6 := two_mul_sum_range (m - 4 * r)
      have h7 := Finset.sum_le_sum h2
      omega
    have hG2 : G ⊆ E p ∪ ((Finset.univ.image fun x : Fin m => (x, x)) ∪
        (Finset.univ : Finset (Fin r)).biUnion fun i => Finset.univ.filter fun q : Fin m × Fin m =>
          (q.1 : ℕ) + 1 + (q.2 + 1) = ((p i).1 : ℕ) + 1 + ((p i).2 + 1)) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : q.1 = q.2
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨q.1, Finset.mem_univ _, Prod.ext rfl h1⟩))
      · by_cases h2 : ∀ i, (q.1 : ℕ) + 1 + (q.2 + 1) ≠ ((p i).1 : ℕ) + 1 + ((p i).2 + 1)
        · exact Or.inl ⟨hq.1, hq.2, h1, h2⟩
        · push Not at h2
          obtain ⟨i, hi⟩ := h2
          exact Or.inr (Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩))
    have hG3 : (Finset.univ.image fun x : Fin m => (x, x)).card ≤ m :=
      Finset.card_image_le.trans (by simp)
    have hG4 : ((Finset.univ : Finset (Fin r)).biUnion fun i => Finset.univ.filter fun q : Fin m × Fin m =>
          (q.1 : ℕ) + 1 + (q.2 + 1) = ((p i).1 : ℕ) + 1 + ((p i).2 + 1)).card ≤ r * m := by
      refine (Finset.card_biUnion_le_card_mul _ _ m fun i _ => ?_).trans (by simp)
      refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin m))) Prod.fst
        (fun _ _ => Finset.mem_univ _) fun a ha b hb hab => ?_).trans (by simp)
      have h1 := (Finset.mem_filter.1 ha).2
      have h2 := (Finset.mem_filter.1 hb).2
      rw [hab] at h1
      exact Prod.ext hab (Fin.ext (by omega))
    have h8 := (Finset.card_le_card hG2).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h9 : (m - 4 * r) * (m - 4 * r + 1) = (m - 4 * r) * (m - 4 * r) + (m - 4 * r) := by ring
    have h10 : 2 * (r + 1) * m = 2 * (r * m) + 2 * m := by ring
    omega
  · obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨hq1, hq2, hq3, hq4⟩ := Finset.mem_filter.1 hq
    rw [Finset.mem_product, Finset.mem_compl, Finset.mem_compl] at hq1
    have hne : ∀ j, Sum.elim (fun i => (p i).1) (fun i => (p i).2) j ≠ q.1 ∧
        Sum.elim (fun i => (p i).1) (fun i => (p i).2) j ≠ q.2 := fun j =>
      ⟨fun h => hq1.1 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩),
        fun h => hq1.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩)⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rintro (i | i) (j | j) hij <;> revert hij <;> refine Fin.lastCases ?_ (fun i => ?_) i <;>
        refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
      · exact fun _ => trivial
      · exact fun h => absurd h.symm (hne (.inl j)).1
      · exact fun h => absurd h (hne (.inl i)).1
      · exact fun h => by rw [Sum.inl.inj (h1 (a₁ := .inl i) (a₂ := .inl j) h)]
      · exact fun h => absurd h hq3
      · exact fun h => absurd h.symm (hne (.inr j)).1
      · exact fun h => absurd h (hne (.inl i)).2
      · exact fun h => absurd (h1 (a₁ := .inl i) (a₂ := .inr j) h) Sum.inl_ne_inr
      · exact fun h => absurd h.symm hq3
      · exact fun h => absurd h.symm (hne (.inl j)).2
      · exact fun h => absurd h (hne (.inr i)).1
      · exact fun h => absurd (h1 (a₁ := .inr i) (a₂ := .inl j) h) Sum.inr_ne_inl
      · exact fun _ => trivial
      · exact fun h => absurd h.symm (hne (.inr j)).2
      · exact fun h => absurd h (hne (.inr i)).2
      · exact fun h => by rw [Sum.inr.inj (h1 (a₁ := .inr i) (a₂ := .inr j) h)]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa only [Fin.snoc_last] using hq2
      · simpa only [Fin.snoc_castSucc] using h2 i
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
      · exact fun _ => trivial
      · exact fun h => absurd h (hq4 j)
      · exact fun h => absurd h.symm (hq4 i)
      · exact fun h => by rw [h3 h]

theorem spider_lower {m k : ℕ} (h : 2 * k ≤ m) (hm : 100 ≤ m) (hk : 10 * k ≤ m) :
    (legChoices m k).card * (m - 2 * k).factorial ≤ antimagicCount (spider m k) := by
  rw [(spiderRooting m k h).antimagicCount_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : Fintype.card (spiderRooting m k h).Coord = Fintype.card (Fin m) := by
    rw [Rooting.card_coord, Fintype.card_fin]
  let P : Finset (Fin k ⊕ Fin k → Fin m) := Finset.univ.filter fun p =>
    (fun i => (p (.inl i), p (.inr i))) ∈ legChoices m k
  have h2 := card_restrict hcard (legEdge h) P
  rw [Rooting.card_coord, Fintype.card_sum, Fintype.card_fin, ← two_mul] at h2
  refine le_trans (Nat.mul_le_mul_right _ ?_) (h2.symm.le.trans (Finset.card_le_card fun L hL => ?_))
  · refine Finset.card_le_card_of_injOn (fun p => Sum.elim (fun i => (p i).1) fun i => (p i).2)
      (fun p hp => ?_) fun p _ q _ hpq => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, (Finset.mem_filter.1 hp).2.1⟩
    · funext i
      exact Prod.ext (congrFun hpq (.inl i)) (congrFun hpq (.inr i))
  · have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hL).2).2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, antimagic_of_legs h L hm hk h4.2.1 h4.2.2⟩

end AntimagicTrees
