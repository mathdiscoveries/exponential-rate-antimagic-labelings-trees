/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Rooted
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Forms
public import Mathlib.Data.Finset.Max

/-!
# Products of densities along a tree

The labels at the two edges of a vertex `v` of degree two have the joint density `g`, a matrix whose rows and
columns have the mean one. The density of a piece of the tree is the product of these factors. This file proves
that under this density a label is uniform, and that the labels at one vertex have the joint density of the
factor at this vertex alone (Section 4 of the written proof). The factors are removed one after the
other. A factor at a vertex that is no ancestor of the given vertex is removed by a sum over its lower label,
from the bottom up, and a factor at an ancestor by a sum over its upper label, from the top down.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {I : Type*} {m : ℕ}

/-- The function `G` does not depend on the coordinate `c`. -/
def Free [DecidableEq I] (c : I) (G : (I → Fin m) → ℝ) : Prop := ∀ X t, G (Function.update X c t) = G X

theorem Free.mul [DecidableEq I] {c : I} {G H : (I → Fin m) → ℝ} (hG : Free c G) (hH : Free c H) : Free c fun X => G X * H X :=
  fun X t => by simp only [hG X t, hH X t]

theorem Free.prod [DecidableEq I] {c : I} {J : Type*} (s : Finset J) {G : J → (I → Fin m) → ℝ} (hG : ∀ j ∈ s, Free c (G j)) :
    Free c fun X => ∏ j ∈ s, G j X :=
  fun X t => Finset.prod_congr rfl fun j hj => hG j hj X t

/-- One factor with the mean one in a coordinate on which nothing else depends can be removed. -/
theorem uE_peel [inst : DecidableEq I] [Fintype I] (hm : 1 ≤ m) (c : I) {f G : (I → Fin m) → ℝ} (hf : ∀ X, ∑ t, f (Function.update X c t) = m)
    (hG : Free c G) : uE (fun X => f X * G X) = uE G := by
  have h1 : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst h1
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [uE, ← pE_avg (isProb_unif hm) c]
  congr 1
  funext X
  simp only [avg, hG X]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hf, ← mul_assoc, inv_mul_cancel₀ hm', one_mul]

variable {T : SimpleGraph (Fin (m + 1))} (R : Rooting T)

namespace Rooting

/-- The factor of the vertex `v` with the child `ch v`. -/
def fac (ch : R.Coord → R.Coord) (g : Fin m → Fin m → ℝ) (v : R.Coord) (X : R.Coord → Fin m) : ℝ := g (X v) (X (ch v))

variable {R} {ch : R.Coord → R.Coord} {g : Fin m → Fin m → ℝ}

theorem free_fac {c v : R.Coord} (h1 : c ≠ v) (h2 : c ≠ ch v) : Free c (R.fac ch g v) := fun X t => by
  rw [fac, fac, Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]

theorem depth_ch {v : R.Coord} (h : R.par (ch v).1 = v.1) : R.depth (ch v).1 = R.depth v.1 + 1 := by
  rw [R.depth_par _ (ch v).2, h]

/-- Factors are removed from the bottom up. -/
theorem peel_down (hm : 1 ≤ m) (hrow : ∀ i, ∑ j, g i j = m) (S : Finset R.Coord)
    (hch : ∀ v ∈ S, R.par (ch v).1 = v.1) (G : (R.Coord → Fin m) → ℝ) (hG : ∀ v ∈ S, Free (ch v) G) :
    uE (fun X => (∏ v ∈ S, R.fac ch g v X) * G X) = uE G := by
  induction S using Finset.induction_on_max_value (fun v : R.Coord => R.depth v.1) with
  | empty => simp
  | insert a s ha hmax ih =>
    have h1 := hch a (Finset.mem_insert_self _ _)
    have h2 := depth_ch h1
    have h3 : ∀ X, (∏ v ∈ insert a s, R.fac ch g v X) * G X =
        R.fac ch g a X * ((∏ v ∈ s, R.fac ch g v X) * G X) := fun X => by
      rw [Finset.prod_insert ha, mul_assoc]
    simp only [h3]
    rw [uE_peel hm (ch a) (fun X => ?_) (Free.mul (Free.prod s fun v hv => ?_) (hG a (Finset.mem_insert_self _ _)))]
    · exact ih (fun v hv => hch v (Finset.mem_insert_of_mem hv)) fun v hv => hG v (Finset.mem_insert_of_mem hv)
    · have h4 : a ≠ ch a := fun h => by rw [← h] at h2; omega
      simp only [fac, Function.update_self, Function.update_of_ne h4]
      exact hrow _
    · refine free_fac (fun h => ?_) fun h => ?_
      · have := hmax v hv
        rw [← h] at this
        omega
      · have h5 := hch v (Finset.mem_insert_of_mem hv)
        rw [← h, h1] at h5
        exact ha (Subtype.ext h5 ▸ hv)

/-- Factors are removed from the top down. -/
theorem peel_up (hm : 1 ≤ m) (hcol : ∀ j, ∑ i, g i j = m) (S : Finset R.Coord)
    (hch : ∀ v ∈ S, R.par (ch v).1 = v.1) (G : (R.Coord → Fin m) → ℝ) (hG : ∀ v ∈ S, Free v G) :
    uE (fun X => (∏ v ∈ S, R.fac ch g v X) * G X) = uE G := by
  induction S using Finset.induction_on_min_value (fun v : R.Coord => R.depth v.1) with
  | empty => simp
  | insert a s ha hmin ih =>
    have h1 := hch a (Finset.mem_insert_self _ _)
    have h2 := depth_ch h1
    have h3 : ∀ X, (∏ v ∈ insert a s, R.fac ch g v X) * G X =
        R.fac ch g a X * ((∏ v ∈ s, R.fac ch g v X) * G X) := fun X => by
      rw [Finset.prod_insert ha, mul_assoc]
    simp only [h3]
    rw [uE_peel hm a (fun X => ?_) (Free.mul (Free.prod s fun v hv => ?_) (hG a (Finset.mem_insert_self _ _)))]
    · exact ih (fun v hv => hch v (Finset.mem_insert_of_mem hv)) fun v hv => hG v (Finset.mem_insert_of_mem hv)
    · have h4 : ch a ≠ a := fun h => by rw [h] at h2; omega
      simp only [fac, Function.update_self, Function.update_of_ne h4]
      exact hcol _
    · refine free_fac (fun h => ha (h ▸ hv)) fun h => ?_
      have h5 := depth_ch (hch v (Finset.mem_insert_of_mem hv))
      have h6 := hmin v hv
      rw [← h] at h5
      omega

/-- `v` is an ancestor of `u` or equal to `u`. -/
def Anc (R : Rooting T) (v u : R.Coord) : Prop := ∃ n, R.par^[n] u.1 = v.1 ∧ R.depth v.1 + n = R.depth u.1

theorem anc_self (u : R.Coord) : R.Anc u u := ⟨0, rfl, rfl⟩

/-- The parent of an ancestor is an ancestor. -/
theorem Anc.par {v w u : R.Coord} (h : R.Anc w u) (hw : R.par w.1 = v.1) : R.Anc v u := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n + 1, by rw [Function.iterate_succ_apply', h1, hw], ?_⟩
  have := R.depth_par _ w.2
  rw [hw] at this
  omega

theorem Anc.depth_lt {v u : R.Coord} (h : R.Anc v u) (hne : v ≠ u) : R.depth v.1 < R.depth u.1 := by
  obtain ⟨n, h1, h2⟩ := h
  rcases Nat.eq_zero_or_pos n with h3 | h3
  · subst h3
    exact absurd (Subtype.ext h1).symm hne
  · omega

/-- All factors but the one at `u` can be removed if the function depends only on the labels at `u`. -/
theorem peel_star (hm : 1 ≤ m) (hrow : ∀ i, ∑ j, g i j = m) (hcol : ∀ j, ∑ i, g i j = m) (P : Finset R.Coord)
    (hch : ∀ v ∈ P, R.par (ch v).1 = v.1) (u : R.Coord) (G : (R.Coord → Fin m) → ℝ)
    (hG : ∀ c, c ∉ R.star u.1 → Free c G) :
    uE (fun X => (∏ v ∈ P, R.fac ch g v X) * G X) =
      uE (fun X => (if u ∈ P then R.fac ch g u X else 1) * G X) := by
  obtain ⟨G', hG'⟩ : ∃ G', G' = fun X => (if u ∈ P then R.fac ch g u X else 1) * G X := ⟨_, rfl⟩
  have hGf : ∀ c, c ∉ R.star u.1 → Free c G' := by
    intro c hc X t
    have h1 : c ≠ u := fun h => hc (h ▸ R.mem_star.2 (Or.inl rfl))
    simp only [hG', hG c hc X t]
    split_ifs with h2
    · have h3 : c ≠ ch u := fun h => hc (h ▸ R.mem_star.2 (Or.inr (hch u h2)))
      rw [free_fac h1 h3 X t]
    · rfl
  obtain ⟨U, hU⟩ : ∃ U, U = P.filter fun v => R.Anc v u ∧ v ≠ u := ⟨_, rfl⟩
  obtain ⟨Dn, hD⟩ : ∃ Dn, Dn = P.filter fun v => ¬ R.Anc v u := ⟨_, rfl⟩
  have hsplit : ∀ X, (∏ v ∈ P, R.fac ch g v X) * G X =
      (∏ v ∈ Dn, R.fac ch g v X) * ((∏ v ∈ U, R.fac ch g v X) * G' X) := by
    intro X
    rw [hG', hU, hD, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← Finset.prod_filter_not_mul_prod_filter P (fun v => R.Anc v u), mul_assoc]
    congr 1
    rw [← Finset.prod_filter_not_mul_prod_filter (P.filter fun v => R.Anc v u) (fun v => v = u), Finset.filter_filter]
    congr 1
    by_cases h1 : u ∈ P
    · have h2 : (P.filter fun v => R.Anc v u).filter (fun v => v = u) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨⟨h1, anc_self v⟩, rfl⟩⟩
      rw [h2, Finset.prod_singleton, ite_eq_left h1]
    · have h2 : (P.filter fun v => R.Anc v u).filter (fun v => v = u) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h3, -⟩, h4⟩
        exact h1 (h4 ▸ h3)
      rw [h2, Finset.prod_empty, ite_eq_right h1]
  simp only [hsplit]
  have hDm : ∀ v ∈ Dn, v ∈ P ∧ ¬ R.Anc v u := fun v hv => by rw [hD] at hv; exact Finset.mem_filter.1 hv
  have hUm : ∀ v ∈ U, v ∈ P ∧ R.Anc v u ∧ v ≠ u := fun v hv => by rw [hU] at hv; exact Finset.mem_filter.1 hv
  rw [peel_down hm hrow Dn (fun v hv => hch v (hDm v hv).1), peel_up hm hcol U (fun v hv => hch v (hUm v hv).1), hG']
  · intro v hv
    obtain ⟨h1, h2, h3⟩ := hUm v hv
    refine hGf v fun h4 => ?_
    have h5 := h2.depth_lt h3
    rcases R.mem_star.1 h4 with h6 | h6
    · exact h3 (Subtype.ext h6)
    · have := R.depth_par _ v.2
      rw [h6] at this
      omega
  · intro v hv
    obtain ⟨h1, h2⟩ := hDm v hv
    have h3 := hch v h1
    refine Free.mul (Free.prod U fun w hw => ?_) (hGf _ fun h4 => ?_)
    · obtain ⟨h4, h5, -⟩ := hUm w hw
      refine free_fac (fun h => h2 (h5.par (h ▸ h3))) fun h => ?_
      have h6 := hch w h4
      rw [← h, h3] at h6
      exact h2 (Subtype.ext h6 ▸ h5)
    · rcases R.mem_star.1 h4 with h6 | h6
      · exact h2 ((anc_self u).par (h6 ▸ h3))
      · exact h2 (Subtype.ext (h3.symm.trans h6) ▸ anc_self u)

/-- All factors can be removed if the function depends only on one label. -/
theorem peel_label (hm : 1 ≤ m) (hrow : ∀ i, ∑ j, g i j = m) (hcol : ∀ j, ∑ i, g i j = m) (P : Finset R.Coord)
    (hch : ∀ v ∈ P, R.par (ch v).1 = v.1) (u : R.Coord) (G : (R.Coord → Fin m) → ℝ) (hG : ∀ c, c ≠ u → Free c G) :
    uE (fun X => (∏ v ∈ P, R.fac ch g v X) * G X) = uE G := by
  rw [peel_star hm hrow hcol P hch u G fun c hc => hG c fun h => hc (h ▸ R.mem_star.2 (Or.inl rfl))]
  by_cases h1 : u ∈ P
  · have h2 := peel_down hm hrow {u} (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hch u h1) G fun v hv => by
      rw [Finset.mem_singleton.1 hv]
      refine hG _ fun h => ?_
      have := depth_ch (hch u h1)
      rw [h] at this
      omega
    simp only [Finset.prod_singleton] at h2
    simp only [h1, ite_true]
    exact h2
  · simp only [h1, ite_false, one_mul]

end Rooting

end AntimagicTrees
