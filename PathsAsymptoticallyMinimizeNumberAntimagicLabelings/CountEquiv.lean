/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting bijections with prescribed values

If distinct values of a bijection between sets of `n` elements are prescribed at `j` places, the rest can be filled in
`(n - j)!` ways. The counts in `SpiderCount`, `ArrayBound` and `TypedCount` use this.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

variable {α β J : Type*} [Fintype α] [Fintype β] [Fintype J] [DecidableEq α] [DecidableEq β] [DecidableEq J]

omit [DecidableEq α] [DecidableEq β] [DecidableEq J] in
theorem exists_equiv_extend (hc : Fintype.card α = Fintype.card β) (ι : J ↪ α) (p : J → β)
    (hp : Function.Injective p) : ∃ L : α ≃ β, ∀ j, L (ι j) = p j := by
  classical
  let e0 : α ≃ β := Fintype.equivOfCardEq hc
  let a : J ≃ {x // x ∈ Set.range ι} := Equiv.ofInjective ι ι.injective
  let b : J ≃ {x // x ∈ Set.range (e0.symm ∘ p)} := Equiv.ofInjective _ (e0.symm.injective.comp hp)
  refine ⟨(Equiv.extendSubtype (a.symm.trans b)).trans e0, fun j => ?_⟩
  have h1 : ι j ∈ Set.range ι := ⟨j, rfl⟩
  have h2 : a.symm ⟨ι j, h1⟩ = j := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [Equiv.trans_apply, Equiv.extendSubtype_apply_of_mem _ _ h1, Equiv.trans_apply, h2]
  exact e0.apply_symm_apply _

omit [DecidableEq J] in
/-- The number of bijections with prescribed distinct values at the places `ι j`. -/
theorem card_fiber (hc : Fintype.card α = Fintype.card β) (ι : J ↪ α) (p : J → β)
    (hp : Function.Injective p) :
    (Finset.univ.filter fun L : α ≃ β => ∀ j, L (ι j) = p j).card =
      (Fintype.card α - Fintype.card J).factorial := by
  classical
  obtain ⟨L0, hL0⟩ := exists_equiv_extend hc ι p hp
  have e1 : {L : α ≃ β // ∀ j, L (ι j) = p j} ≃
      {f : Equiv.Perm α // ∀ a, ¬ a ∉ Set.range ι → f a = a} := by
    refine (Equiv.equivCongr (Equiv.refl α) L0.symm).subtypeEquiv fun L => ?_
    constructor
    · intro h a ha
      obtain ⟨j, rfl⟩ := not_not.1 ha
      change L0.symm (L (ι j)) = ι j
      rw [h, ← hL0, L0.symm_apply_apply]
    · intro h j
      have h1 : L0.symm (L (ι j)) = ι j := h (ι j) (not_not.2 ⟨j, rfl⟩)
      rw [← hL0, ← h1, L0.apply_symm_apply, h1]
  rw [← Fintype.card_subtype, Fintype.card_congr e1,
    Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm fun a => a ∉ Set.range ι).symm,
    Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl]
  congr 1
  exact (Fintype.card_congr (Equiv.ofInjective ι ι.injective)).symm

omit [DecidableEq J] in
/-- The number of bijections whose values at the places `ι j` form a member of `P`. -/
theorem card_restrict (hc : Fintype.card α = Fintype.card β) (ι : J ↪ α) (P : Finset (J → β)) :
    (Finset.univ.filter fun L : α ≃ β => (fun j => L (ι j)) ∈ P).card =
      (P.filter Function.Injective).card * (Fintype.card α - Fintype.card J).factorial := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun L : α ≃ β => fun j => L (ι j))
    (s := Finset.univ.filter fun L : α ≃ β => (fun j => L (ι j)) ∈ P) (t := P.filter Function.Injective)
    (fun L hL => by
      rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
      exact ⟨hL.2, L.injective.comp ι.injective⟩)
  rw [h1, Finset.sum_congr rfl fun p hp => ?_, Finset.sum_const, smul_eq_mul]
  rw [← card_fiber hc ι p (Finset.mem_filter.1 hp).2]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h j => congrFun h.2 j
  · intro h
    have h2 : (fun j => L (ι j)) = p := funext h
    exact ⟨h2 ▸ (Finset.mem_filter.1 hp).1, h2⟩

/-- Labels are chosen one after the other: if every member of `A` has at least `c` continuations in `B`, then
`B` has at least `c |A|` members. -/
theorem mul_card_le_of_snoc {β : Type*} {r c : ℕ} (A : Finset (Fin r → β)) (B : Finset (Fin (r + 1) → β))
    (E : (Fin r → β) → Finset β) (hE : ∀ x ∈ A, c ≤ (E x).card)
    (hB : ∀ x ∈ A, ∀ y ∈ E x, (Fin.snoc x y : Fin (r + 1) → β) ∈ B) : c * A.card ≤ B.card := by
  classical
  have h1 : (A.sigma E).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun q => Fin.snoc q.1 q.2) (fun q hq => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_sigma] at hq
      exact hB _ hq.1 _ hq.2
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      have h2 := Fin.snoc_injective2 h
      simp only [Sigma.mk.injEq, heq_eq_eq]
      exact h2
  refine le_trans ?_ h1
  rw [Finset.card_sigma, mul_comm]
  exact Finset.card_nsmul_le_sum _ _ _ hE

end AntimagicTrees
