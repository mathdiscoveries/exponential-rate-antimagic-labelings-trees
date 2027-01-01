/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Rooted

/-!
# The path and the trees `B_{m,k}`

The path is rooted at an end and the tree `B_{m,k}` at its hub. This gives the shape of `B_{m,k}`
(`spider_spec`), the degrees that part (C) needs, and the example of Section 12 of the written proof, which
shows that the lists in part (A) have to be sparse (`sparsity_needed`).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The path rooted at the end `0`. -/
def pathRooting (m : ℕ) : Rooting (SimpleGraph.pathGraph (m + 1)) where
  root := 0
  par v := ⟨v - 1, by omega⟩
  depth v := v
  depth_par v hv := by
    have : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
    simp only
    omega
  adj_iff a b := by
    rw [SimpleGraph.pathGraph_adj]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    omega

theorem isTree_path (m : ℕ) : (SimpleGraph.pathGraph (m + 1)).IsTree := (pathRooting m).isTree

theorem pathRooting_star_card (m : ℕ) (v : Fin (m + 1)) : ((pathRooting m).star v).card ≤ 2 := by
  have h : ((pathRooting m).star v).image (fun c => (c.1 : ℕ)) ⊆ {(v : ℕ), (v : ℕ) + 1} := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hn
    have h1 : (c.1 : ℕ) ≠ 0 := fun h => c.2 (Fin.ext h)
    rw [Rooting.mem_star] at hc
    simp only [pathRooting, Fin.ext_iff] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.card_image_of_injective _ (f := fun c : (pathRooting m).Coord => (c.1 : ℕ))
    fun a b hab => Subtype.ext (Fin.ext hab)]
  exact (Finset.card_le_card h).trans Finset.card_le_two

/-- **The sparsity in (A) is needed.** On the path with `m` edges take the list `{0, m + 1}` at every vertex and
the single forbidden value `m + 1`. Then no bijection satisfies the condition of (A). -/
theorem sparsity_needed (m : ℕ) :
    goodCount (SimpleGraph.pathGraph (m + 1)) (fun _ => {0, m + 1}) {m + 1} = 0 := by
  rw [(pathRooting m).goodCount_eq, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨L, h1, h2⟩ => ?_⟩
  have hle : ∀ v, (pathRooting m).vsum ((pathRooting m).lab L) v ≤ 2 * m := by
    intro v
    refine (Finset.sum_le_card_nsmul _ _ m fun c _ => (L c).isLt).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (pathRooting_star_card m v)
  set s := (pathRooting m).vsum ((pathRooting m).lab L)
  have hinj : Function.Injective fun v => (⟨s v % (m + 1), Nat.mod_lt _ m.succ_pos⟩ : Fin (m + 1)) := by
    intro v w hvw
    have h3 : s v % (m + 1) = s w % (m + 1) := Fin.ext_iff.1 hvw
    have hv := hle v
    have hw := hle w
    have h4 := Nat.div_add_mod (s v) (m + 1)
    have h5 := Nat.div_add_mod (s w) (m + 1)
    have h6 : s v / (m + 1) < 2 := by rw [Nat.div_lt_iff_lt_mul m.succ_pos]; omega
    have h7 : s w / (m + 1) < 2 := by rw [Nat.div_lt_iff_lt_mul m.succ_pos]; omega
    have h8 : s v = s w ∨ s v + (m + 1) = s w ∨ s v = s w + (m + 1) := by
      interval_cases s v / (m + 1) <;> interval_cases s w / (m + 1) <;> omega
    rcases h8 with h8 | h8 | h8
    · exact (h1 v w 0 (by simp) 0 (by simp) (by omega)).1
    · exact (h1 v w (m + 1) (by simp) 0 (by simp) (by omega)).1
    · exact (h1 v w 0 (by simp) (m + 1) (by simp) (by omega)).1
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.1 hinj) 0
  have h3 : s v % (m + 1) = 0 := Fin.ext_iff.1 hv
  have h4 := Nat.div_add_mod (s v) (m + 1)
  have h6 : s v / (m + 1) < 2 := by rw [Nat.div_lt_iff_lt_mul m.succ_pos]; have := hle v; omega
  have h5 : s v = 0 ∨ s v = m + 1 := by
    interval_cases s v / (m + 1) <;> omega
  rcases h5 with h5 | h5
  · exact h2 v (m + 1) (by simp) (by simp [h5])
  · exact h2 v 0 (by simp) (by simp [h5])

/-- The tree `B_{m,k}` rooted at the hub. -/
def spiderRooting (m k : ℕ) (h : 2 * k ≤ m) : Rooting (spider m k) where
  root := 0
  par v := if (v : ℕ) ≤ m - k then 0 else ⟨v - (m - k), by omega⟩
  depth v := if (v : ℕ) = 0 then 0 else if (v : ℕ) ≤ m - k then 1 else 2
  depth_par v hv := by
    have h1 : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
    have h2 := v.isLt
    by_cases h3 : (v : ℕ) ≤ m - k
    · simp [h3, h1]
    · have h4 : (v : ℕ) - (m - k) ≠ 0 := by omega
      have h5 : (v : ℕ) - (m - k) ≤ m - k := by omega
      simp only [h3, h1, h4, h5, ite_true, ite_false]
  adj_iff a b := by
    have h1 := a.isLt
    have h2 := b.isLt
    rw [spider_adj]
    have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
    by_cases h3 : (a : ℕ) ≤ m - k <;> by_cases h4 : (b : ℕ) ≤ m - k <;>
      simp only [ne_eq, Fin.ext_iff, h3, h4, ite_true, ite_false, h0, and_true, and_false, false_or] <;> omega

theorem card_fin_Ioc {m a b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter fun v : Fin (m + 1) => a < (v : ℕ) ∧ (v : ℕ) ≤ b).card = b - a := by
  rw [← Nat.card_Ioc, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ioc]
  exact ⟨fun ⟨v, h1, h2⟩ => h2 ▸ h1, fun h1 => ⟨⟨n, by omega⟩, h1, rfl⟩⟩

section

variable {m k : ℕ} (h : 2 * k ≤ m)

include h

theorem spider_mem_star (v : Fin (m + 1)) (c : (spiderRooting m k h).Coord) :
    c ∈ (spiderRooting m k h).star v ↔
      (c.1 : ℕ) = v ∨ ((c.1 : ℕ) ≤ m - k ∧ (v : ℕ) = 0) ∨
        (m - k < (c.1 : ℕ) ∧ (c.1 : ℕ) = m - k + v) := by
  rw [Rooting.mem_star]
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  have h1 : (c.1 : ℕ) ≠ 0 := fun h' => c.2 (Fin.ext h')
  have h2 := c.1.isLt
  by_cases h3 : (c.1 : ℕ) ≤ m - k
  · simp only [spiderRooting, h3, ite_true, Fin.ext_iff, h0, true_and]
    omega
  · simp only [spiderRooting, h3, ite_false, Fin.ext_iff, false_and, false_or]
    omega

theorem spider_degree (v : Fin (m + 1)) : (spider m k).degree v =
    (Finset.univ.filter fun c : Fin (m + 1) => (c : ℕ) ≠ 0 ∧
      ((c : ℕ) = v ∨ ((c : ℕ) ≤ m - k ∧ (v : ℕ) = 0) ∨ (m - k < (c : ℕ) ∧ (c : ℕ) = m - k + v))).card := by
  rw [(spiderRooting m k h).degree_eq_card_star,
    ← Finset.card_map (Function.Embedding.subtype fun v => v ≠ (spiderRooting m k h).root)]
  congr 1
  ext c
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_filter, Finset.mem_univ, true_and,
    spider_mem_star h]
  constructor
  · rintro ⟨d, h1, rfl⟩
    exact ⟨fun h0 => d.2 (Fin.ext h0), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨c, fun h0 => h1 (by rw [h0]; rfl)⟩, h2, rfl⟩

theorem spider_degree_hub : (spider m k).degree 0 = m - k := by
  rw [spider_degree h]
  conv_rhs => rw [← Nat.sub_zero (m - k), ← card_fin_Ioc (m := m) (a := 0) (b := m - k) (by omega)]
  congr 1
  ext c
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, and_true]
  omega

theorem spider_degree_inner {v : Fin (m + 1)} (h1 : 1 ≤ (v : ℕ)) (h2 : (v : ℕ) ≤ k) :
    (spider m k).degree v = 2 := by
  rw [spider_degree h]
  have h3 : (Finset.univ.filter fun c : Fin (m + 1) => (c : ℕ) ≠ 0 ∧
      ((c : ℕ) = v ∨ ((c : ℕ) ≤ m - k ∧ (v : ℕ) = 0) ∨ (m - k < (c : ℕ) ∧ (c : ℕ) = m - k + v))) =
      {v, ⟨m - k + v, by omega⟩} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [h3, Finset.card_pair]
  rw [ne_eq, Fin.ext_iff]
  simp only
  omega

theorem spider_degree_leaf {v : Fin (m + 1)} (h1 : k < (v : ℕ)) : (spider m k).degree v = 1 := by
  rw [spider_degree h]
  have h3 : (Finset.univ.filter fun c : Fin (m + 1) => (c : ℕ) ≠ 0 ∧
      ((c : ℕ) = v ∨ ((c : ℕ) ≤ m - k ∧ (v : ℕ) = 0) ∨ (m - k < (c : ℕ) ∧ (c : ℕ) = m - k + v))) = {v} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    have := v.isLt
    have := c.isLt
    omega
  rw [h3, Finset.card_singleton]

end

/-- For `2 k ≤ m` the graph `spider m k` is the tree `B_{m,k}`: it is a tree, the hub `0` has `m - 2 k`
neighbours of degree one, `k` neighbours of degree two that are each joined to a vertex of degree one, and no
other neighbour, and every vertex other than the hub is either such a neighbour or the leaf beyond a neighbour
of degree two. -/
theorem spider_spec (m k : ℕ) (h : 2 * k ≤ m) :
    (spider m k).IsTree ∧ (spider m k).degree 0 = m - k ∧
      (Finset.univ.filter fun v => (spider m k).Adj 0 v ∧ (spider m k).degree v = 1).card = m - 2 * k ∧
      (Finset.univ.filter fun v => (spider m k).Adj 0 v ∧ (spider m k).degree v = 2 ∧
        ∃ u, u ≠ 0 ∧ (spider m k).Adj v u ∧ (spider m k).degree u = 1).card = k ∧
      ∀ u, u = 0 ∨ (spider m k).Adj 0 u ∨ ∃ v, (spider m k).Adj 0 v ∧ (spider m k).Adj v u := by
  have hadj : ∀ v : Fin (m + 1), (spider m k).Adj 0 v ↔ 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ m - k := by
    intro v
    have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
    rw [spider_adj]
    simp only [ne_eq, Fin.ext_iff, h0, true_and]
    omega
  have hdeg : ∀ v : Fin (m + 1), 1 ≤ (v : ℕ) → ((spider m k).degree v = 1 ↔ k < (v : ℕ)) := by
    intro v hv
    constructor
    · intro h1
      by_contra h2
      rw [spider_degree_inner h hv (by omega)] at h1
      omega
    · exact spider_degree_leaf h
  refine ⟨(spiderRooting m k h).isTree, spider_degree_hub h, ?_, ?_, fun u => ?_⟩
  · rw [show m - 2 * k = m - k - k by omega, ← card_fin_Ioc (m := m) (a := k) (b := m - k) (by omega)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hdeg v h1.1).1 h2, h1.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, h2⟩, (hdeg v (by omega)).2 h1⟩
  · conv_rhs => rw [← Nat.sub_zero k, ← card_fin_Ioc (m := m) (a := 0) (b := k) (by omega)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj]
    constructor
    · rintro ⟨h1, h2, -⟩
      refine ⟨h1.1, ?_⟩
      by_contra h3
      rw [spider_degree_leaf h (by omega)] at h2
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by omega⟩, spider_degree_inner h h1 h2, ⟨m - k + v, by omega⟩, ?_, ?_, ?_⟩
      · rw [ne_eq, Fin.ext_iff]
        have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
        simp only [h0]
        omega
      · rw [spider_adj]
        simp only [ne_eq, Fin.ext_iff, and_true]
        omega
      · exact spider_degree_leaf h (by simp only; omega)
  · have hu := u.isLt
    by_cases h0 : (u : ℕ) = 0
    · exact Or.inl (Fin.ext h0)
    · right
      by_cases h1 : (u : ℕ) ≤ m - k
      · exact Or.inl ((hadj u).2 ⟨by omega, h1⟩)
      · refine Or.inr ⟨⟨u - (m - k), by omega⟩, (hadj _).2 ⟨?_, ?_⟩, ?_⟩
        · simp only; omega
        · simp only; omega
        · rw [spider_adj]
          simp only [ne_eq, Fin.ext_iff]
          omega

end AntimagicTrees
