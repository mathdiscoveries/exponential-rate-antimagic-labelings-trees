/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.ProdExp

/-!
# Sums of independent uniform labels

The labels `X c + 1` are independent and uniform on `{1, ..., m}`. The value of a form is the sum of the labels
over a nonempty set of places. A form takes a given value with probability at most `1 / m`, two different forms
take given values with probability at most `1 / m²`, and they coincide with probability at most `1 / m`. These
are the estimates (5.2) and the pair bound in Section 5 of the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {I : Type*} [Fintype I] {m : ℕ}

/-- The expectation over independent uniform labels. -/
def uE (f : (I → Fin m) → ℝ) : ℝ := pE (fun _ _ => (m : ℝ)⁻¹) f

/-- The value of the form with support `T`. -/
def val (T : Finset I) (X : I → Fin m) : ℕ := ∑ c ∈ T, ((X c : ℕ) + 1)

theorem isProb_unif (hm : 1 ≤ m) : IsProb (fun (_ : I) (_ : Fin m) => (m : ℝ)⁻¹) where
  nonneg _ _ := by positivity
  sum_eq _ := by
    have : (m : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ this]

theorem val_update_of_mem {T : Finset I} {c : I} (hc : c ∈ T) (X : I → Fin m) (t : Fin m) :
    val T (Function.update X c t) = val (T.erase c) X + (t + 1) := by
  rw [val, ← Finset.sum_erase_add _ _ hc, Function.update_self, val]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem val_update_of_notMem {T : Finset I} {c : I} (hc : c ∉ T) (X : I → Fin m) (t : Fin m) :
    val T (Function.update X c t) = val T X :=
  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hc)]

/-- An average over one label of the indicator of an event that determines this label. -/
theorem avg_indicator_le (c : I) (X : I → Fin m) (P : (I → Fin m) → Prop) [DecidablePred P] (g : ℝ) (hg : 0 ≤ g)
    (h : ∀ t t', P (Function.update X c t) → P (Function.update X c t') → t = t') :
    avg (fun (_ : I) (_ : Fin m) => (m : ℝ)⁻¹) c (fun X => if P X then g else 0) X ≤ (m : ℝ)⁻¹ * g := by
  rw [avg, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun t => P (Function.update X c t)).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => h a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  have h2 : ((Finset.univ.filter fun t => P (Function.update X c t)).card : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith

theorem uE_mono (hm : 1 ≤ m) {f g : (I → Fin m) → ℝ} (h : ∀ X, f X ≤ g X) : uE f ≤ uE g :=
  pE_mono (isProb_unif hm) h

theorem uE_nonneg (hm : 1 ≤ m) {f : (I → Fin m) → ℝ} (h : ∀ X, 0 ≤ f X) : 0 ≤ uE f :=
  pE_nonneg (isProb_unif hm) h

theorem uE_const (hm : 1 ≤ m) (c : ℝ) : uE (fun _ : I → Fin m => c) = c := pE_const (isProb_unif hm) c

theorem uE_sum {J : Type*} (s : Finset J) (f : J → (I → Fin m) → ℝ) :
    uE (fun X => ∑ j ∈ s, f j X) = ∑ j ∈ s, uE (f j) := pE_sum s f

theorem uE_mul_left (c : ℝ) (f : (I → Fin m) → ℝ) : uE (fun X => c * f X) = c * uE f := pE_mul_left c f

theorem uE_add (f g : (I → Fin m) → ℝ) : uE (fun X => f X + g X) = uE f + uE g := pE_add f g

theorem uE_sub (f g : (I → Fin m) → ℝ) : uE (fun X => f X - g X) = uE f - uE g := pE_sub f g

/-- A form takes a given value with probability at most `1 / m`. -/
theorem uE_val_le (hm : 1 ≤ m) {T : Finset I} (hT : T.Nonempty) (k : ℕ) :
    uE (fun X : I → Fin m => if val T X = k then (1 : ℝ) else 0) ≤ (m : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := hT
  refine (pE_le_of_avg (isProb_unif hm) c (g := fun _ => (m : ℝ)⁻¹ * 1) fun X =>
    avg_indicator_le c X (fun X => val T X = k) 1 zero_le_one fun t t' h h' => ?_).trans
      (le_of_eq ((pE_const (isProb_unif hm) _).trans (mul_one _)))
  simp only [val_update_of_mem hc] at h h'
  exact Fin.ext (by omega)

/-- Two different forms with given shifts coincide with probability at most `1 / m`. -/
theorem uE_shift_eq_le (hm : 1 ≤ m) {T T' : Finset I} (hT : T ≠ T') (s s' : ℕ) :
    uE (fun X : I → Fin m => if val T X + s = val T' X + s' then (1 : ℝ) else 0) ≤ (m : ℝ)⁻¹ := by
  have key : ∀ T T' : Finset I, ∀ s s' : ℕ, ∀ c ∈ T, c ∉ T' →
      uE (fun X : I → Fin m => if val T X + s = val T' X + s' then (1 : ℝ) else 0) ≤ (m : ℝ)⁻¹ := by
    intro T T' s s' c hc hc'
    refine (pE_le_of_avg (isProb_unif hm) c (g := fun _ => (m : ℝ)⁻¹ * 1) fun X =>
      avg_indicator_le c X (fun X => val T X + s = val T' X + s') 1 zero_le_one fun t t' h h' => ?_).trans
        (le_of_eq ((pE_const (isProb_unif hm) _).trans (mul_one _)))
    simp only [val_update_of_mem hc, val_update_of_notMem hc'] at h h'
    exact Fin.ext (by omega)
  by_cases h : T ⊆ T'
  · obtain ⟨c, hc, hc'⟩ := Finset.not_subset.1 fun h' => hT (h.antisymm h')
    refine le_trans (le_of_eq ?_) (key T' T s' s c hc hc')
    congr 1
    funext X
    simp only [eq_comm]
  · obtain ⟨c, hc, hc'⟩ := Finset.not_subset.1 h
    exact key T T' s s' c hc hc'

/-- Two different forms take given values with probability at most `1 / m²`. -/
theorem uE_pair_le (hm : 1 ≤ m) {T T' : Finset I} (hne : T ≠ T') (hT : T.Nonempty) (hT' : T'.Nonempty) (k k' : ℕ) :
    uE (fun X : I → Fin m => if val T X = k ∧ val T' X = k' then (1 : ℝ) else 0) ≤ (m : ℝ)⁻¹ * (m : ℝ)⁻¹ := by
  have key : ∀ T T' : Finset I, T'.Nonempty → ∀ k k', ∀ c ∈ T, c ∉ T' →
      uE (fun X : I → Fin m => if val T X = k ∧ val T' X = k' then (1 : ℝ) else 0) ≤ (m : ℝ)⁻¹ * (m : ℝ)⁻¹ := by
    intro T T' hT' k k' c hc hc'
    have h1 : uE (fun X : I → Fin m => if val T X = k ∧ val T' X = k' then (1 : ℝ) else 0) ≤
        uE (fun X : I → Fin m => (m : ℝ)⁻¹ * if val T' X = k' then (1 : ℝ) else 0) := by
      refine pE_le_of_avg (isProb_unif hm) c fun X => ?_
      by_cases hX : val T' X = k'
      · rw [ite_eq_left hX]
        refine avg_indicator_le c X (fun X => val T X = k ∧ val T' X = k') 1 zero_le_one fun t t' h h' => ?_
        simp only [val_update_of_mem hc] at h h'
        exact Fin.ext (by omega)
      · rw [ite_eq_right hX, avg]
        refine (Finset.sum_nonpos fun t _ => ?_).trans (by simp)
        rw [val_update_of_notMem hc', ite_eq_right fun h => hX h.2, mul_zero]
    refine h1.trans ?_
    rw [uE_mul_left]
    exact mul_le_mul_of_nonneg_left (uE_val_le hm hT' k') (by positivity)
  by_cases h : T ⊆ T'
  · obtain ⟨c, hc, hc'⟩ := Finset.not_subset.1 fun h' => hne (h.antisymm h')
    refine le_trans (le_of_eq ?_) (key T' T hT k' k c hc hc')
    congr 1
    funext X
    simp only [and_comm]
  · obtain ⟨c, hc, hc'⟩ := Finset.not_subset.1 h
    exact key T T' hT' k k' c hc hc'

/-- The union bound for finitely many events. -/
theorem uE_exists_le (hm : 1 ≤ m) {J : Type*} (s : Finset J) (P : J → (I → Fin m) → Prop) [∀ j, DecidablePred (P j)] {c : ℝ}
    (h : ∀ j ∈ s, uE (fun X => if P j X then (1 : ℝ) else 0) ≤ c) :
    uE (fun X => if ∃ j ∈ s, P j X then (1 : ℝ) else 0) ≤ s.card * c := by
  calc _ ≤ uE (fun X => ∑ j ∈ s, if P j X then (1 : ℝ) else 0) := uE_mono hm fun X => by
        have h0 : ∀ j ∈ s, (0 : ℝ) ≤ if P j X then (1 : ℝ) else 0 := fun j _ => by split_ifs <;> norm_num
        split_ifs with h1
        · obtain ⟨j, hj, hP⟩ := h1
          have h2 := Finset.single_le_sum h0 hj
          rwa [ite_eq_left hP] at h2
        · exact Finset.sum_nonneg h0
    _ = ∑ j ∈ s, uE (fun X => if P j X then (1 : ℝ) else 0) := uE_sum _ _
    _ ≤ _ := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ h

end AntimagicTrees
