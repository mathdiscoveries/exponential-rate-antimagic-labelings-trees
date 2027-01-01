/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# An entropy bound for arrays, with a random order of the rows

This is the entropy step in Section 11 of the written proof, formula (11.2) and the estimates after it. An array
chooses a symbol for every row. The rows are revealed in the order of random times; the symbols of a row that
conflict with an earlier row are not available any more. The random times are uniform on `Q` values, and ties
are broken by a fixed order of the rows.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- Revealing the rows one after the other with probabilities `w / Z` gives a total mass of at most one. -/
theorem sum_prod_le_one_fin {S : Type*} [Fintype S] (n : ℕ) (Av : Fin n → (Fin n → S) → Finset S)
    (w : Fin n → S → ℝ) (hw : ∀ i s, 0 < w i s)
    (hloc : ∀ i x y, (∀ j, j < i → x j = y j) → Av i x = Av i y) :
    ∑ x : Fin n → S, ∏ i, (if x i ∈ Av i x then w i (x i) / ∑ s ∈ Av i x, w i s else 0) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s0⟩⟩
    · have : IsEmpty (Fin (n + 1) → S) := ⟨fun x => hS.elim (x 0)⟩
      simp
    · have h1 := ih (fun i x => Av i.castSucc (Fin.snoc x s0)) (fun i => w i.castSucc) (fun i s => hw _ s)
        (fun i x y hxy => hloc _ _ _ fun j hj => by
          have hj' : (j : ℕ) < n := lt_trans (Fin.lt_def.1 hj) i.isLt
          obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.castSucc := ⟨⟨j, hj'⟩, rfl⟩
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hxy j' (by simpa using hj))
      refine le_trans ?_ h1
      rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      have h2 : ∀ s : S, ∏ i, (if (Fin.snocEquiv (fun _ : Fin (n + 1) => S) (s, x)) i ∈
            Av i (Fin.snocEquiv (fun _ : Fin (n + 1) => S) (s, x)) then
            w i ((Fin.snocEquiv (fun _ : Fin (n + 1) => S) (s, x)) i) /
              ∑ s' ∈ Av i (Fin.snocEquiv (fun _ : Fin (n + 1) => S) (s, x)), w i s' else 0) =
          (∏ i : Fin n, (if x i ∈ Av i.castSucc (Fin.snoc x s0) then
            w i.castSucc (x i) / ∑ s' ∈ Av i.castSucc (Fin.snoc x s0), w i.castSucc s' else 0)) *
          (if s ∈ Av (Fin.last n) (Fin.snoc x s0) then
            w (Fin.last n) s / ∑ s' ∈ Av (Fin.last n) (Fin.snoc x s0), w (Fin.last n) s' else 0) := by
        intro s
        have e : Fin.snocEquiv (fun _ : Fin (n + 1) => S) (s, x) = Fin.snoc x s := rfl
        have h3 : ∀ i : Fin (n + 1), Av i (Fin.snoc x s) = Av i (Fin.snoc x s0) := fun i =>
          hloc i _ _ fun j hj => by
            have hj' : (j : ℕ) < n := lt_of_lt_of_le (Fin.lt_def.1 hj) (Nat.lt_succ_iff.1 i.isLt)
            obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.castSucc := ⟨⟨j, hj'⟩, rfl⟩
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [e, Fin.prod_univ_castSucc]
        simp only [h3, Fin.snoc_castSucc, Fin.snoc_last]
      simp only [h2]
      rw [← Finset.mul_sum]
      have h4 : 0 ≤ ∏ i : Fin n, (if x i ∈ Av i.castSucc (Fin.snoc x s0) then
            w i.castSucc (x i) / ∑ s' ∈ Av i.castSucc (Fin.snoc x s0), w i.castSucc s' else 0) := by
        refine Finset.prod_nonneg fun i _ => ?_
        split_ifs
        · exact div_nonneg (hw _ _).le (Finset.sum_nonneg fun s _ => (hw _ s).le)
        · exact le_rfl
      refine mul_le_of_le_one_right h4 ?_
      rw [← Finset.sum_filter, ← Finset.sum_div, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact div_self_le_one _

/-- The same for rows indexed by a finite linear order. -/
theorem sum_prod_le_one {ρ S : Type*} [Fintype ρ] [LinearOrder ρ] [Fintype S] (Av : ρ → (ρ → S) → Finset S)
    (w : ρ → S → ℝ) (hw : ∀ i s, 0 < w i s)
    (hloc : ∀ i x y, (∀ j, j < i → x j = y j) → Av i x = Av i y) :
    ∑ x : ρ → S, ∏ i, (if x i ∈ Av i x then w i (x i) / ∑ s ∈ Av i x, w i s else 0) ≤ 1 := by
  let e : Fin (Fintype.card ρ) ≃o ρ := Fintype.orderIsoFinOfCardEq ρ rfl
  have h := sum_prod_le_one_fin (Fintype.card ρ) (fun i x => Av (e i) (x ∘ e.symm)) (fun i => w (e i))
    (fun i s => hw _ s) fun i x y hxy => hloc _ _ _ fun j hj => hxy _ (by
      rw [← e.lt_iff_lt]
      simpa using hj)
  refine le_trans (le_of_eq ?_) h
  rw [← (Equiv.arrowCongr e.toEquiv (Equiv.refl S)).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e.toEquiv.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (Equiv.arrowCongr e.toEquiv (Equiv.refl S)) x = x ∘ e.symm := rfl
  have h2 : (x ∘ e.symm) (e.toEquiv i) = x i := by simp
  rw [h1, h2]
  rfl

/-- From a bound for `∑ e^(-y)` to a bound for the number of terms. -/
theorem card_mul_log_le {ι : Type*} (s : Finset ι) (y : ι → ℝ) (h : ∑ x ∈ s, Real.exp (-y x) ≤ 1) :
    s.card * Real.log s.card ≤ ∑ x ∈ s, y x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    have h1 : ∑ x ∈ s, (1 - y x + Real.log s.card) ≤ ∑ x ∈ s, s.card * Real.exp (-y x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h2 := Real.add_one_le_exp (-y x + Real.log s.card)
      rw [Real.exp_add, Real.exp_log hN] at h2
      linarith
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h3 := mul_le_mul_of_nonneg_left h hN.le
    linarith

/-- The same for rows that are revealed in the order of an injective rank. -/
theorem sum_prod_le_one_rank {ρ S L : Type*} [Fintype ρ] [Fintype S] [LinearOrder L] (f : ρ → L)
    (hf : Function.Injective f) (Av : ρ → (ρ → S) → Finset S)
    (w : ρ → S → ℝ) (hw : ∀ i s, 0 < w i s)
    (hloc : ∀ i x y, (∀ j, f j < f i → x j = y j) → Av i x = Av i y) :
    ∑ x : ρ → S, ∏ i, (if x i ∈ Av i x then w i (x i) / ∑ s ∈ Av i x, w i s else 0) ≤ 1 := by
  let o : LinearOrder ρ := LinearOrder.lift' f hf
  convert sum_prod_le_one Av w hw fun i x y hxy => hloc i x y fun j hj => hxy j hj

section RandomOrder

variable {ρ S : Type*} [Fintype ρ] [LinearOrder ρ] [Fintype S] {Q : ℕ}

/-- The row `j` is revealed before the row `i`. -/
def Earlier (τ : ρ → Fin Q) (j i : ρ) : Prop := τ j < τ i ∨ (τ j = τ i ∧ j < i)

/-- The symbols of the row `i` that do not conflict with an earlier row of the array `x`. -/
def avail (Sym : ρ → Finset S) (Conf : ρ → ρ → S → S → Prop) (τ : ρ → Fin Q) (i : ρ) (x : ρ → S) : Finset S :=
  (Sym i).filter fun s => ∀ j, Earlier τ j i → ¬ Conf i j s (x j)

theorem sum_prod_avail_le_one (Sym : ρ → Finset S) (Conf : ρ → ρ → S → S → Prop) (w : ρ → S → ℝ)
    (hw : ∀ i s, 0 < w i s) (τ : ρ → Fin Q) :
    ∑ x : ρ → S, ∏ i, (if x i ∈ avail Sym Conf τ i x then
      w i (x i) / ∑ s ∈ avail Sym Conf τ i x, w i s else 0) ≤ 1 := by
  let f : ρ → Fin Q ×ₗ ρ := fun i => toLex (τ i, i)
  have hf : Function.Injective f := fun a b hab => (Prod.ext_iff.1 (toLex.injective hab)).2
  have hlt : ∀ j i : ρ, f j < f i ↔ Earlier τ j i := by
    intro j i
    rw [Prod.Lex.toLex_lt_toLex]
    rfl
  have h := sum_prod_le_one_rank f hf (fun i x => avail Sym Conf τ i x) w hw fun i x y hxy => by
    refine Finset.filter_congr fun s _ => forall_congr' fun j => ?_
    refine imp_congr_right fun hj => ?_
    rw [hxy j ((hlt j i).2 hj)]
  convert h

/-- For a fixed order of the rows: the chain rule and the bound by the available weight. -/
theorem card_mul_log_add_le (X : Finset (ρ → S)) (Sym : ρ → Finset S) (Conf : ρ → ρ → S → S → Prop)
    (w : ρ → S → ℝ) (hw : ∀ i s, 0 < w i s) (hX : ∀ x ∈ X, ∀ i, x i ∈ Sym i)
    (hC : ∀ x ∈ X, ∀ i j, j ≠ i → ¬ Conf i j (x i) (x j)) (τ : ρ → Fin Q) :
    X.card * Real.log X.card + ∑ x ∈ X, ∑ i, Real.log (w i (x i)) ≤
      ∑ x ∈ X, ∑ i, Real.log (∑ s ∈ avail Sym Conf τ i x, w i s) := by
  have hmem : ∀ x ∈ X, ∀ i, x i ∈ avail Sym Conf τ i x := fun x hx i =>
    Finset.mem_filter.2 ⟨hX x hx i, fun j hj => hC x hx i j fun h => by
      subst h
      rcases hj with h | ⟨-, h⟩ <;> exact lt_irrefl _ h⟩
  have hZ : ∀ x ∈ X, ∀ i, 0 < ∑ s ∈ avail Sym Conf τ i x, w i s := fun x hx i =>
    Finset.sum_pos (fun s _ => hw i s) ⟨_, hmem x hx i⟩
  have h1 := card_mul_log_le X (fun x => ∑ i, (Real.log (∑ s ∈ avail Sym Conf τ i x, w i s) -
    Real.log (w i (x i)))) (by
      refine le_trans ?_ (sum_prod_avail_le_one Sym Conf w hw τ)
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := X) fun x =>
        Finset.prod_nonneg fun i _ => ?_)
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ite_eq_left (hmem x hx i), neg_sub, Real.exp_sub, Real.exp_log (hw _ _), Real.exp_log (hZ x hx i)]
      · split_ifs
        · exact div_nonneg (hw _ _).le (Finset.sum_nonneg fun s _ => (hw _ s).le)
        · exact le_rfl)
  simp only [Finset.sum_sub_distrib] at h1
  linarith

/-- The number of times at which the row `i` has the time `q` and the rows in `B` are not earlier. -/
theorem card_times (i : ρ) (B : Finset ρ) (hB : i ∉ B) (q : Fin Q) :
    ((Finset.univ : Finset (ρ → Fin Q)).filter fun τ => τ i = q ∧ ∀ j ∈ B, q ≤ τ j).card * Q ^ B.card =
      (Q - q) ^ B.card * ((Finset.univ : Finset (ρ → Fin Q)).filter fun τ => τ i = q).card := by
  have h1 : ((Finset.univ : Finset (ρ → Fin Q)).filter fun τ => τ i = q ∧ ∀ j ∈ B, q ≤ τ j) =
      Fintype.piFinset fun j => if j = i then {q} else if j ∈ B then Finset.Ici q else Finset.univ := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ j
      split_ifs with h3 h4
      · rw [h3, h1]; exact Finset.mem_singleton_self _
      · exact Finset.mem_Ici.2 (h2 j h4)
      · exact Finset.mem_univ _
    · intro h
      refine ⟨by simpa using h i, fun j hj => ?_⟩
      have h3 := h j
      rw [ite_eq_right (fun h4 : j = i => hB (h4 ▸ hj)), ite_eq_left hj] at h3
      exact Finset.mem_Ici.1 h3
  have h2 : ((Finset.univ : Finset (ρ → Fin Q)).filter fun τ => τ i = q) =
      Fintype.piFinset fun j => if j = i then {q} else Finset.univ := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro h1 j
      split_ifs with h3
      · rw [h3, h1]; exact Finset.mem_singleton_self _
      · exact Finset.mem_univ _
    · intro h
      simpa using h i
  have h3 : ∀ (c : ℕ), c ^ B.card = ∏ j : ρ, if j ∈ B then c else 1 := fun c => by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h1, h2, Fintype.card_piFinset, Fintype.card_piFinset, h3 Q, h3 (Q - q), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h4 : j = i
  · subst h4
    simp [hB]
  · by_cases h5 : j ∈ B
    · simp [h4, h5]
    · simp [h4, h5]

omit [Fintype S] in
/-- The average of `log Z_i` over the times: a symbol that conflicts with `k` other rows stays available with
probability at most `(p / Q)^k`. -/
theorem sum_log_avail_le (Sym : ρ → Finset S) (Conf : ρ → ρ → S → S → Prop) (w : S → ℝ)
    (hw : ∀ s, 0 < w s) (x : ρ → S) (i : ρ) (hxi : x i ∈ Sym i) (hC : ∀ j, j ≠ i → ¬ Conf i j (x i) (x j)) (k : ℕ)
    (hk : ∀ s ∈ Sym i, s ≠ x i → ∃ B : Finset ρ, i ∉ B ∧ B.card = k ∧ ∀ j ∈ B, Conf i j s (x j)) :
    Q * ∑ τ : ρ → Fin Q, Real.log (∑ s ∈ avail Sym Conf τ i x, w s) ≤
      (Fintype.card (ρ → Fin Q)) *
        ∑ q : Fin Q, Real.log (w (x i) + (((Q - q : ℕ) : ℝ) / Q) ^ k * ∑ s ∈ Sym i, w s) := by
  -- the times with `τ i = q`
  set G : Fin Q → Finset (ρ → Fin Q) := fun q => Finset.univ.filter fun τ => τ i = q with hG
  have hGcard : ∀ q, Q * (G q).card = Fintype.card (ρ → Fin Q) := by
    intro q
    have h2 : G q = Fintype.piFinset fun j => if j = i then {q} else Finset.univ := by
      ext τ
      simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro h1 j
        split_ifs with h3
        · rw [h3, h1]; exact Finset.mem_singleton_self _
        · exact Finset.mem_univ _
      · intro h
        simpa using h i
    rw [h2, Fintype.card_piFinset, Fintype.card_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun _ => Fintype.card (Fin Q)) (Finset.mem_univ i)]
    simp only [ite_true, Finset.card_singleton, one_mul, Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    simp
  have hx : ∀ τ : ρ → Fin Q, x i ∈ avail Sym Conf τ i x := fun τ =>
    Finset.mem_filter.2 ⟨hxi, fun j hj => hC j fun h => by
      subst h
      rcases hj with h | ⟨-, h⟩ <;> exact lt_irrefl _ h⟩
  have hsplit : ∑ τ : ρ → Fin Q, Real.log (∑ s ∈ avail Sym Conf τ i x, w s) =
      ∑ q, ∑ τ ∈ G q, Real.log (∑ s ∈ avail Sym Conf τ i x, w s) :=
    (Finset.sum_fiberwise Finset.univ (fun τ : ρ → Fin Q => τ i) _).symm
  rw [hsplit, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  set W := ∑ s ∈ Sym i, w s with hW
  set p : ℝ := (((Q - q : ℕ) : ℝ) / Q) ^ k with hp
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (Nat.zero_le _).trans_lt q.isLt
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun s _ => (hw s).le
  have hp0 : 0 ≤ p := by positivity
  set c := w (x i) + p * W with hc
  have hc0 : 0 < c := add_pos_of_pos_of_nonneg (hw _) (mul_nonneg hp0 hW0)
  -- the mean of the available weight
  have hmean : ∑ τ ∈ G q, ∑ s ∈ avail Sym Conf τ i x, w s ≤ (G q).card * c := by
    have h1 : ∀ τ : ρ → Fin Q, ∑ s ∈ avail Sym Conf τ i x, w s = ∑ s ∈ Sym i, if s ∈ avail Sym Conf τ i x then w s else 0 := by
      intro τ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [avail, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ s ∈ Sym i, ∑ τ ∈ G q, (if s ∈ avail Sym Conf τ i x then w s else 0) ≤
        (G q).card * ((if s = x i then w s else 0) + p * w s) := by
      intro s hs
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hsx : s = x i
      · rw [ite_eq_left hsx]
        have h3 : (((G q).filter fun τ => s ∈ avail Sym Conf τ i x).card : ℝ) ≤ (G q).card := by
          exact_mod_cast Finset.card_filter_le _ _
        refine (mul_le_mul_of_nonneg_right h3 (hw s).le).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have := mul_nonneg hp0 (hw s).le
        linarith
      · rw [ite_eq_right hsx, zero_add, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hw s).le
        obtain ⟨B, hB1, hB2, hB3⟩ := hk s hs hsx
        have h3 : ((G q).filter fun τ => s ∈ avail Sym Conf τ i x) ⊆
            Finset.univ.filter fun τ => τ i = q ∧ ∀ j ∈ B, q ≤ τ j := by
          intro τ hτ
          obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hτ
          have h6 := (Finset.mem_filter.1 h4).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h6, fun j hj => ?_⟩
          by_contra h7
          exact (Finset.mem_filter.1 h5).2 j (Or.inl (by rw [h6]; exact not_le.1 h7)) (hB3 j hj)
        have h4 := card_times i B hB1 q
        rw [hB2] at h4
        have h5 : (((G q).filter fun τ => s ∈ avail Sym Conf τ i x).card : ℝ) ≤
            (Finset.univ.filter fun τ : ρ → Fin Q => τ i = q ∧ ∀ j ∈ B, q ≤ τ j).card := by
          exact_mod_cast Finset.card_le_card h3
        refine h5.trans (le_of_eq ?_)
        have h6 : ((Finset.univ.filter fun τ : ρ → Fin Q => τ i = q ∧ ∀ j ∈ B, q ≤ τ j).card : ℝ) * (Q : ℝ) ^ k =
            ((Q - q : ℕ) : ℝ) ^ k * (G q).card := by exact_mod_cast h4
        rw [hp, div_pow]
        field_simp
        linarith
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' _ (x i), ite_eq_left hxi]
  -- the tangent line of the logarithm at `c`
  have htan : ∀ τ ∈ G q, Real.log (∑ s ∈ avail Sym Conf τ i x, w s) ≤
      Real.log c + (∑ s ∈ avail Sym Conf τ i x, w s) / c - 1 := by
    intro τ _
    have hZ : 0 < ∑ s ∈ avail Sym Conf τ i x, w s := Finset.sum_pos (fun s _ => hw s) ⟨_, hx τ⟩
    have h1 := Real.log_le_sub_one_of_pos (div_pos hZ hc0)
    rw [Real.log_div hZ.ne' hc0.ne'] at h1
    linarith
  have h1 := Finset.sum_le_sum htan
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : (∑ τ ∈ G q, ∑ s ∈ avail Sym Conf τ i x, w s) / c ≤ (G q).card := by
    rw [div_le_iff₀ hc0]
    exact hmean
  have h3 : ((Fintype.card (ρ → Fin Q) : ℕ) : ℝ) = Q * (G q).card := by exact_mod_cast (hGcard q).symm
  rw [h3, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hQ.le

/-- **The entropy bound.** `k i` counts other rows that conflict with a symbol of the row `i`. -/
theorem entropy_bound (hQ : 0 < Q) (X : Finset (ρ → S)) (Sym : ρ → Finset S) (Conf : ρ → ρ → S → S → Prop)
    (w : ρ → S → ℝ) (hw : ∀ i s, 0 < w i s) (hX : ∀ x ∈ X, ∀ i, x i ∈ Sym i)
    (hC : ∀ x ∈ X, ∀ i j, j ≠ i → ¬ Conf i j (x i) (x j)) (k : ρ → ℕ)
    (hk : ∀ x ∈ X, ∀ i, ∀ s ∈ Sym i, s ≠ x i →
      ∃ B : Finset ρ, i ∉ B ∧ B.card = k i ∧ ∀ j ∈ B, Conf i j s (x j)) :
    X.card * Real.log X.card + ∑ x ∈ X, ∑ i, Real.log (w i (x i)) ≤
      ∑ x ∈ X, ∑ i, (∑ q : Fin Q,
        Real.log (w i (x i) + (((Q - q : ℕ) : ℝ) / Q) ^ k i * ∑ s ∈ Sym i, w i s)) / Q := by
  set N : ℝ := ((Fintype.card (ρ → Fin Q) : ℕ) : ℝ) with hN
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 := Finset.sum_le_sum fun (τ : ρ → Fin Q) (_ : τ ∈ Finset.univ) =>
    card_mul_log_add_le X Sym Conf w hw hX hC τ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm (s := Finset.univ) (t := X)] at h1
  refine le_of_mul_le_mul_left (h1.trans ?_) hN0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := sum_log_avail_le (Q := Q) Sym Conf (w i) (hw i) x i (hX x hx i) (hC x hx i) (k i) (hk x hx i)
  rw [← mul_div_assoc, le_div_iff₀ hQ0]
  linarith

end RandomOrder

end AntimagicTrees
