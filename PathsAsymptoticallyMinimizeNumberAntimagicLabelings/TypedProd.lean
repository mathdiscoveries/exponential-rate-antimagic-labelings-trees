/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Forms
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Random types of the integers

Every integer below `N` has one of the types `A`, `H`, `U` of Section 4 of the written proof, independently of
the others; the integers from `N` on have the type `H`. A shifted form is a pair `p` of a set of places and an
integer, with the value `pv p X = val p.1 X + p.2`. If the values of the shifted forms in `P` are different, then
the expectation of a product of functions of their types is the product of the expectations.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The types of the integers: `A` for the labels of the pendant edges, `H` for the reserve, `U` for the sums. -/
inductive Ty
  | A
  | H
  | U
  deriving DecidableEq

instance : Fintype Ty := ⟨{Ty.A, Ty.H, Ty.U}, fun t => by cases t <;> decide⟩

theorem sum_ty (f : Ty → ℝ) : ∑ t, f t = f Ty.A + f Ty.H + f Ty.U := by
  have h : (Finset.univ : Finset Ty) = {Ty.A, Ty.H, Ty.U} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The type of the integer `k`. -/
def tyAt {N : ℕ} (ω : Fin N → Ty) (k : ℕ) : Ty := if h : k < N then ω ⟨k, h⟩ else Ty.H

/-- The distribution of the type of `k`: `pr k` for `k < N`, and the point mass at `H` from `N` on. -/
def prAt (N : ℕ) (pr : ℕ → Ty → ℝ) (k : ℕ) (t : Ty) : ℝ := if k < N then pr k t else if t = Ty.H then 1 else 0

theorem tyAt_update_of_ne {N : ℕ} (ω : Fin N → Ty) (i : Fin N) (t : Ty) {k : ℕ} (hk : k ≠ i) :
    tyAt (Function.update ω i t) k = tyAt ω k := by
  rw [tyAt, tyAt]
  split_ifs with h
  · exact Function.update_of_ne (fun h' => hk (by rw [← h'])) _ _
  · rfl

theorem tyAt_update_self {N : ℕ} (ω : Fin N → Ty) (i : Fin N) (t : Ty) :
    tyAt (Function.update ω i t) i = t := by
  rw [tyAt, dite_eq_left i.2]
  exact Function.update_self _ _ _

variable {I : Type*} [Fintype I] {m N : ℕ}

/-- The value of a shifted form. -/
def pv (p : Finset I × ℕ) (X : I → Fin m) : ℕ := val p.1 X + p.2

/-- The product over the shifted forms in `P` of a function of the type of their values. -/
def pW (P : Finset (Finset I × ℕ)) (h : Finset I × ℕ → Ty → ℝ) (X : I → Fin m) (ω : Fin N → Ty) : ℝ :=
  ∏ p ∈ P, h p (tyAt ω (pv p X))

/-- The product rule for the types at different integers. -/
theorem pE_pW {pr : ℕ → Ty → ℝ} (hpr : ∀ k, ∑ t, pr k t = 1) (P : Finset (Finset I × ℕ))
    (h : Finset I × ℕ → Ty → ℝ) (X : I → Fin m) (hinj : Set.InjOn (fun p => pv p X) P) :
    pE (fun i : Fin N => pr i) (pW P h X) = ∏ p ∈ P, ∑ t, prAt N pr (pv p X) t * h p t := by
  have h1 : ∀ ω : Fin N → Ty, pW P h X ω =
      (∏ i : Fin N, ∏ p ∈ P with pv p X = i, h p (ω i)) * ∏ p ∈ P with ¬ pv p X < N, h p Ty.H := by
    intro ω
    rw [pW, ← Finset.prod_filter_mul_prod_filter_not P (fun p => pv p X < N)]
    congr 1
    · have h2 : ∀ i : Fin N, (P.filter fun p => pv p X = i) = (P.filter fun p => pv p X < N).filter fun p => pv p X = i := by
        intro i
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨⟨h.1, h.2 ▸ i.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      simp only [h2]
      have h3 : ∀ i : Fin N, ∏ p ∈ (P.filter fun p => pv p X < N) with pv p X = i, h p (ω i) =
          ∏ p ∈ (P.filter fun p => pv p X < N) with pv p X = i, h p (tyAt ω (pv p X)) := fun i =>
        Finset.prod_congr rfl fun p hp => by
          rw [(Finset.mem_filter.1 hp).2, tyAt, dite_eq_left i.2]
      simp only [h3]
      rw [Fin.prod_univ_eq_prod_range (fun i => ∏ p ∈ (P.filter fun p => pv p X < N) with pv p X = i,
        h p (tyAt ω (pv p X))) N]
      exact (Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2) _).symm
    · exact Finset.prod_congr rfl fun p hp => by rw [tyAt, dite_eq_right (Finset.mem_filter.1 hp).2]
  have h4 : ∀ i : Fin N, ∑ t, pr i t * ∏ p ∈ P with pv p X = i, h p t =
      ∏ p ∈ P with pv p X = i, ∑ t, prAt N pr (pv p X) t * h p t := by
    intro i
    by_cases hP : ∃ p ∈ P, pv p X = i
    · obtain ⟨p, hp, hpi⟩ := hP
      have h5 : (P.filter fun p => pv p X = i) = {p} := by
        ext p'
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => hinj h.1 hp (h.2.trans hpi.symm), fun h => h ▸ ⟨hp, hpi⟩⟩
      rw [h5, Finset.prod_singleton]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_singleton, prAt, hpi, ite_eq_left i.2]
    · have h5 : (P.filter fun p => pv p X = i) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun p hp h => hP ⟨p, hp, h⟩
      simp only [h5, Finset.prod_empty, mul_one, hpr]
  rw [show pW P h X = _ from funext h1, pE_mul_right, pE_prod (p := fun i : Fin N => pr i) fun i t => ∏ p ∈ P with pv p X = i, h p t]
  rw [Finset.prod_congr rfl fun i _ => h4 i]
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => pv p X < N) fun p => ∑ t, prAt N pr (pv p X) t * h p t]
  congr 1
  · have h2 : ∀ i : Fin N, (P.filter fun p => pv p X = i) = (P.filter fun p => pv p X < N).filter fun p => pv p X = i := by
      intro i
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ i.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    simp only [h2]
    rw [Fin.prod_univ_eq_prod_range (fun i => ∏ p ∈ (P.filter fun p => pv p X < N) with pv p X = i,
      ∑ t, prAt N pr (pv p X) t * h p t) N]
    exact Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2) _
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [sum_ty]
    simp [prAt, (Finset.mem_filter.1 hp).2]

/-- The product of nonnegative functions is nonnegative. -/
theorem pW_nonneg {P : Finset (Finset I × ℕ)} {h : Finset I × ℕ → Ty → ℝ} (h0 : ∀ p ∈ P, ∀ t, 0 ≤ h p t)
    (X : I → Fin m) (ω : Fin N → Ty) : 0 ≤ pW P h X ω := Finset.prod_nonneg fun p hp => h0 p hp _

theorem pW_le {P : Finset (Finset I × ℕ)} {h : Finset I × ℕ → Ty → ℝ} (h0 : ∀ p ∈ P, ∀ t, 0 ≤ h p t) {C : ℝ}
    (hC : 1 ≤ C) (h1 : ∀ p ∈ P, ∀ t, h p t ≤ C) {r : ℕ} (hr : P.card ≤ r) (X : I → Fin m) (ω : Fin N → Ty) :
    pW P h X ω ≤ C ^ r :=
  ((Finset.prod_le_prod₀ (fun p hp => h0 p hp _) fun p hp => h1 p hp _).trans (by rw [Finset.prod_const])).trans
    (pow_le_pow_right₀ hC hr)

/-- A change of the type of one integer changes the product only if a form has this value. -/
theorem abs_pW_update_le {P : Finset (Finset I × ℕ)} {h : Finset I × ℕ → Ty → ℝ} (h0 : ∀ p ∈ P, ∀ t, 0 ≤ h p t)
    {C : ℝ} (hC : 1 ≤ C) (h1 : ∀ p ∈ P, ∀ t, h p t ≤ C) {r : ℕ} (hr : P.card ≤ r) (X : I → Fin m) (ω : Fin N → Ty)
    (i : Fin N) (t : Ty) :
    |pW P h X (Function.update ω i t) - pW P h X ω| ≤ C ^ r * ∑ p ∈ P, if pv p X = i then 1 else 0 := by
  by_cases hP : ∃ p ∈ P, pv p X = i
  · obtain ⟨p, hp, hpi⟩ := hP
    have h2 : (1 : ℝ) ≤ ∑ p ∈ P, if pv p X = i then 1 else 0 := by
      have h3 := Finset.single_le_sum (f := fun p => if pv p X = i then (1 : ℝ) else 0)
        (fun q _ => by split_ifs <;> norm_num) hp
      simpa only [hpi, if_pos] using h3
    have h4 : (0 : ℝ) ≤ C ^ r := by positivity
    refine le_trans ?_ (le_mul_of_one_le_right h4 h2)
    rw [abs_le]
    have a1 := pW_nonneg h0 X (Function.update ω i t)
    have a2 := pW_nonneg h0 X ω
    have a3 := pW_le h0 hC h1 hr X (Function.update ω i t)
    have a4 := pW_le h0 hC h1 hr X ω
    constructor <;> linarith
  · have h2 : pW P h X (Function.update ω i t) = pW P h X ω := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [tyAt_update_of_ne]
      exact fun h => hP ⟨p, hp, h⟩
    rw [h2, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num)

theorem uE_pv_le (hm : 1 ≤ m) {p : Finset I × ℕ} (hp : p.1.Nonempty) (k : ℕ) :
    uE (fun X : I → Fin m => if pv p X = k then (1 : ℝ) else 0) ≤ (m : ℝ)⁻¹ := by
  refine le_trans (uE_mono hm fun X => ?_) (uE_val_le hm hp (k - p.2))
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by rw [← h1, pv]; omega) h2
  · norm_num
  · exact le_rfl

/-- The shifted forms in `P` have different values except with probability at most `|P|² / m`. -/
theorem uE_not_injOn_le (hm : 1 ≤ m) (P : Finset (Finset I × ℕ)) :
    uE (fun X : I → Fin m => if Set.InjOn (fun p => pv p X) P then (0 : ℝ) else 1) ≤ (P.card : ℝ) ^ 2 * (m : ℝ)⁻¹ := by
  have h1 : uE (fun X : I → Fin m => if ∃ q ∈ P ×ˢ P, q.1 ≠ q.2 ∧ pv q.1 X = pv q.2 X then (1 : ℝ) else 0) ≤
      (P ×ˢ P).card * (m : ℝ)⁻¹ := by
    refine uE_exists_le hm _ (fun (q : (Finset I × ℕ) × (Finset I × ℕ)) (X : I → Fin m) =>
      q.1 ≠ q.2 ∧ pv q.1 X = pv q.2 X) fun q _ => ?_
    by_cases hT : q.1.1 = q.2.1
    · refine le_trans (uE_mono hm (g := fun _ => 0) fun X => ?_) ((uE_const hm 0).trans_le (by positivity))
      rw [ite_eq_right]
      rintro ⟨h2, h3⟩
      rw [pv, pv, hT] at h3
      exact h2 (Prod.ext hT (by omega))
    · refine le_trans (uE_mono hm fun X => ?_) (uE_shift_eq_le hm hT q.1.2 q.2.2)
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd h2.2 h3
      · norm_num
      · exact le_rfl
  rw [Finset.card_product, Nat.cast_mul, ← sq] at h1
  refine le_trans (uE_mono hm fun X => ?_) h1
  split_ifs with h2 h3 h3
  · norm_num
  · exact le_rfl
  · exact le_rfl
  · refine absurd (fun p hp q hq hpq => ?_) h2
    by_contra hne
    exact h3 ⟨(p, q), Finset.mk_mem_product hp hq, hne, hpq⟩

end AntimagicTrees
