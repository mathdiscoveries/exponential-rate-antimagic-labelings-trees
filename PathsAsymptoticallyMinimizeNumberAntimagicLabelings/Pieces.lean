/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SwitchCount
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeDegrees

/-!
# Cutting a tree into small pieces

The tree is cut at the vertices of large degree and at the vertices whose depth lies in one residue class
modulo `Δ`. The other vertices with at least two edges are retained, except the root. All edges at a retained vertex
lie in the same piece, every piece has at most `(K + 1) ^ Δ` edges, and for a good residue class few vertices are
omitted. Section 4 of the written proof cuts the tree in another way, with the same use.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (R : Rooting T)

namespace Rooting

/-- The retained vertices: they are not the root, have at least two and at most `K` edges, and their depth is not
in the residue class `ϱ`. -/
def Ret (K Δ ϱ : ℕ) : Finset R.Coord :=
  Finset.univ.filter fun v => (R.star v.1).card ≠ 1 ∧ (R.star v.1).card ≤ K ∧ R.depth v.1 % Δ ≠ ϱ

/-- One step towards the root inside a piece. -/
def up (S : Finset R.Coord) (i : R.Coord) : R.Coord :=
  if h : ∃ v ∈ S, v.1 = R.par i.1 then h.choose else i

variable {R} {S : Finset R.Coord}

theorem up_of_mem {v i : R.Coord} (hv : v ∈ S) (hi : R.par i.1 = v.1) : R.up S i = v := by
  have h : ∃ v ∈ S, v.1 = R.par i.1 := ⟨v, hv, hi.symm⟩
  rw [up, dite_eq_left h]
  exact Subtype.ext (h.choose_spec.2.trans hi)

theorem up_of_notMem {i : R.Coord} (hi : ∀ v ∈ S, v.1 ≠ R.par i.1) : R.up S i = i := by
  rw [up, dite_eq_right]
  rintro ⟨v, h1, h2⟩
  exact hi v h1 h2

/-- The edge that names the piece of `i`. -/
def pc (R : Rooting T) (S : Finset R.Coord) (Δ : ℕ) (i : R.Coord) : R.Coord := (R.up S)^[Δ] i

/-- After `Δ` steps the top of the piece is reached. -/
theorem up_pc {K Δ ϱ : ℕ} (hϱ : ϱ < Δ) (i : R.Coord) :
    R.up (R.Ret K Δ ϱ) (R.pc (R.Ret K Δ ϱ) Δ i) = R.pc (R.Ret K Δ ϱ) Δ i := by
  obtain ⟨S, hS⟩ : ∃ S, S = R.Ret K Δ ϱ := ⟨_, rfl⟩
  rw [← hS]
  by_contra hne
  -- no step before is trivial
  have h1 : ∀ n ≤ Δ, R.up S ((R.up S)^[n] i) ≠ (R.up S)^[n] i := by
    intro n hn h
    refine hne ?_
    have h2 : ∀ j, (R.up S)^[n + j] i = (R.up S)^[n] i := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [← add_assoc, Function.iterate_succ_apply', ih, h]
    have h3 := h2 (Δ - n)
    rw [Nat.add_sub_cancel' hn] at h3
    rw [pc, h3, h]
  have h2 : ∀ n < Δ, (R.up S)^[n + 1] i ∈ S ∧ R.depth ((R.up S)^[n + 1] i).1 + (n + 1) = R.depth i.1 := by
    intro n
    have h4 : ∀ x : R.Coord, R.up S x ≠ x → R.up S x ∈ S ∧ R.depth (R.up S x).1 + 1 = R.depth x.1 := by
      intro x hx
      by_cases h5 : ∃ v ∈ S, v.1 = R.par x.1
      · obtain ⟨v, hv, h6⟩ := h5
        rw [up_of_mem hv h6.symm]
        exact ⟨hv, by rw [R.depth_par _ x.2, h6]⟩
      · push Not at h5
        exact absurd (up_of_notMem h5) hx
    induction n with
    | zero => intro h0; exact h4 i (h1 0 (Nat.zero_le _))
    | succ n ih =>
      intro hn
      obtain ⟨h5, h6⟩ := h4 _ (h1 (n + 1) (by omega))
      rw [Function.iterate_succ_apply' _ (n + 1)]
      exact ⟨h5, by have := (ih (by omega)).2; omega⟩
  -- so the depths run through a complete residue system
  have hΔ : 0 < Δ := by omega
  have h3 := h2 (Δ - 1) (by omega)
  have h4 : ∃ n < Δ, R.depth ((R.up S)^[n + 1] i).1 % Δ = ϱ := by
    obtain ⟨d, hd⟩ : ∃ d, d = R.depth ((R.up S)^[Δ - 1 + 1] i).1 := ⟨_, rfl⟩
    rw [← hd] at h3
    refine ⟨Δ - 1 - (ϱ + Δ - d % Δ) % Δ, by omega, ?_⟩
    have h5 : (ϱ + Δ - d % Δ) % Δ < Δ := Nat.mod_lt _ hΔ
    have h6 := (h2 (Δ - 1 - (ϱ + Δ - d % Δ) % Δ) (by omega)).2
    have h7 : R.depth ((R.up S)^[Δ - 1 - (ϱ + Δ - d % Δ) % Δ + 1] i).1 = d + (ϱ + Δ - d % Δ) % Δ := by omega
    rw [h7, Nat.add_mod_mod]
    have h8 : d % Δ < Δ := Nat.mod_lt _ hΔ
    have h9 := Nat.div_add_mod d Δ
    have h10 : d + (ϱ + Δ - d % Δ) = ϱ + Δ * (d / Δ + 1) := by rw [Nat.mul_add, mul_one]; omega
    rw [h10, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hϱ]
  obtain ⟨n, hn, h5⟩ := h4
  have h6 := (h2 n hn).1
  rw [hS] at h6 h5
  exact (Finset.mem_filter.1 h6).2.2.2 h5

theorem pc_up {K Δ ϱ : ℕ} (hϱ : ϱ < Δ) (i : R.Coord) :
    R.pc (R.Ret K Δ ϱ) Δ (R.up (R.Ret K Δ ϱ) i) = R.pc (R.Ret K Δ ϱ) Δ i := by
  have h := up_pc (R := R) (K := K) hϱ i
  change R.up _ ((R.up _)^[Δ] i) = (R.up _)^[Δ] i at h
  change (R.up _)^[Δ] (R.up _ i) = (R.up _)^[Δ] i
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h]

/-- All edges at a retained vertex lie in the same piece. -/
theorem pc_star {K Δ ϱ : ℕ} (hϱ : ϱ < Δ) {v : R.Coord} (hv : v ∈ R.Ret K Δ ϱ) {c : R.Coord} (hc : c ∈ R.star v.1) :
    R.pc (R.Ret K Δ ϱ) Δ c = R.pc (R.Ret K Δ ϱ) Δ v := by
  rcases R.mem_star.1 hc with h | h
  · rw [Subtype.ext h]
  · rw [← pc_up hϱ c, up_of_mem hv h]

/-- The pieces are small. -/
theorem card_pc_le {K Δ ϱ : ℕ} (q : R.Coord) :
    (Finset.univ.filter fun i => R.pc (R.Ret K Δ ϱ) Δ i = q).card ≤ (K + 1) ^ Δ := by
  obtain ⟨S, hS⟩ : ∃ S, S = R.Ret K Δ ϱ := ⟨_, rfl⟩
  have hSK : ∀ v ∈ S, (R.star v.1).card ≤ K := fun v hv => by
    rw [hS] at hv; exact (Finset.mem_filter.1 hv).2.2.1
  rw [← hS]
  have h1 : ∀ q, (Finset.univ.filter fun i => R.up S i = q).card ≤ K + 1 := by
    intro q
    by_cases hq : q ∈ S
    · refine (Finset.card_le_card (t := insert q (R.star q.1)) fun i hi => ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hSK q hq) _))
      have h2 := (Finset.mem_filter.1 hi).2
      by_cases h3 : ∃ v ∈ S, v.1 = R.par i.1
      · obtain ⟨v, hv, h4⟩ := h3
        rw [up_of_mem hv h4.symm] at h2
        exact Finset.mem_insert_of_mem (R.mem_star.2 (Or.inr (h4.symm.trans (congrArg Subtype.val h2))))
      · push Not at h3
        rw [up_of_notMem h3] at h2
        rw [h2]; exact Finset.mem_insert_self _ _
    · refine (Finset.card_le_card (t := {q}) fun i hi => ?_).trans (by rw [Finset.card_singleton]; omega)
      have h2 := (Finset.mem_filter.1 hi).2
      by_cases h3 : ∃ v ∈ S, v.1 = R.par i.1
      · obtain ⟨v, hv, h4⟩ := h3
        rw [up_of_mem hv h4.symm] at h2
        exact absurd (h2 ▸ hv) hq
      · push Not at h3
        rw [up_of_notMem h3] at h2
        rw [h2]; exact Finset.mem_singleton_self _
  have h2 : ∀ n q, (Finset.univ.filter fun i => (R.up S)^[n] i = q).card ≤ (K + 1) ^ n := by
    intro n
    induction n with
    | zero =>
      intro q
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      exact (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm
    | succ n ih =>
      intro q
      have h3 : (Finset.univ.filter fun i => (R.up S)^[n + 1] i = q) ⊆
          (Finset.univ.filter fun j => R.up S j = q).biUnion fun j => Finset.univ.filter fun i => (R.up S)^[n] i = j := by
        intro i hi
        have h4 := (Finset.mem_filter.1 hi).2
        rw [Function.iterate_succ_apply'] at h4
        exact Finset.mem_biUnion.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      refine (Finset.card_le_card h3).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun j _ => ih j).trans ?_)
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (h1 q)
  exact h2 Δ q

/-- Few vertices have large degree. -/
theorem card_high_le (hT : T.IsTree) (K : ℕ) :
    K * (Finset.univ.filter fun v => K < T.degree v).card ≤ 2 * m := by
  rw [← sum_degree hT, mul_comm, ← smul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ K fun v hv => (Finset.mem_filter.1 hv).2.le).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Some residue class of depths contains few vertices. -/
theorem exists_residue (R : Rooting T) {Δ : ℕ} (hΔ : 0 < Δ) :
    ∃ ϱ < Δ, Δ * (Finset.univ.filter fun v => R.depth v % Δ = ϱ).card ≤ m + 1 := by
  by_contra h
  push Not at h
  have h1 : ∑ ϱ ∈ Finset.range Δ, (Finset.univ.filter fun v => R.depth v % Δ = ϱ).card = m + 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun v => R.depth v % Δ) fun v _ =>
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hΔ))]
    simp
  have h2 : ∑ _ϱ ∈ Finset.range Δ, (m + 1) < ∑ ϱ ∈ Finset.range Δ, Δ * (Finset.univ.filter fun v => R.depth v % Δ = ϱ).card :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hΔ⟩ fun ϱ hϱ => h ϱ (Finset.mem_range.1 hϱ)
  rw [← Finset.mul_sum, h1, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  exact lt_irrefl _ h2

end Rooting

end AntimagicTrees
