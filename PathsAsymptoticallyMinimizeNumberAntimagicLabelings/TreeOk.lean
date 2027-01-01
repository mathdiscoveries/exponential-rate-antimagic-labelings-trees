/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeModel

/-!
# The typed model of a tree satisfies the hypotheses

The label at an edge is uniform, so the labels of each type have a total weight at most one at every integer. The
sums have a total weight at most one if their load is at most the probability of the type `U`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

/-- Membership in a filtered set, for an arbitrary decision procedure. -/
theorem of_mem_filter {α : Type*} {s : Finset α} {p : α → Prop} {_ : DecidablePred p} {a : α}
    (h : a ∈ s.filter p) : p a := (Finset.mem_filter.1 h).2

namespace Rooting

namespace Cut

variable {R : Rooting T} {G : R.Cut} {K r₀ : ℕ} {g : Fin m → Fin m → ℝ} {α ξ : ℝ} {N B : ℕ}

/-- The probability of the type `A` at the integer `k`. -/
def pA (m : ℕ) (α : ℝ) (k : ℕ) : ℝ := if 1 ≤ k ∧ k ≤ m then α else 0

theorem pA_mem (hα0 : 0 ≤ α) (k : ℕ) : 0 ≤ pA m α k ∧ pA m α k ≤ α := by
  rw [pA]; split_ifs <;> simp [hα0]

theorem mem_forms {q : G.Row} {p : Finset R.Coord × ℕ} :
    p ∈ (G.model g α ξ N B).forms q ↔ p.1 ∈ G.sets q.1 ∧ p.2 = 0 := by
  change p ∈ (G.sets q.1).image (fun s => (s, 0)) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2.symm⟩

/-- The probability that `k` has a type accepted by a form. -/
theorem pi_eq (p : Finset R.Coord × ℕ) {k : ℕ} (hk : k < N) :
    (G.model g α ξ N B).pi N p k = if p.1.card = 1 then (if p.1 ⊆ G.EA then pA m α k else 1 - pA m α k) else
      (1 - pA m α k) * (1 - ξ) := by
  rw [TModel.pi, sum_ty]
  simp only [TModel.ac, model, prAt, hk, ite_true, prob, pA]
  by_cases h1 : p.1.card = 1
  · by_cases h2 : p.1 ⊆ G.EA
    · simp [h1, h2]
    · simp [h1, h2]; ring
  · simp [h1]

/-- The load of the sums at the integer `k`. -/
def loadAt (G : R.Cut) (g : Fin m → Fin m → ℝ) (α ξ : ℝ) (N B : ℕ) (k : ℕ) : ℝ :=
  ∑ q, ∑ p ∈ (G.model g α ξ N B).forms q, if p.1.card = 1 then 0 else
    uE fun X => (G.model g α ξ N B).Φ q X * if pv p X = k then 1 else 0

theorem target_sum (k : ℕ) (hk : k < N) (t : Ty) :
    (G.model g α ξ N B).target N false k t =
      if t = Ty.U then ((1 - pA m α k) * (1 - ξ))⁻¹ * loadAt G g α ξ N B k else 0 := by
  rw [TModel.target]
  split_ifs with ht
  · rw [loadAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1.card = 1
    · rw [ite_eq_left h1, mul_zero, ite_eq_right]
      rintro ⟨h2, -⟩
      simp [model, h1] at h2
    · rw [ite_eq_right h1, ite_eq_left, pi_eq p hk, ite_eq_right h1]
      exact ⟨by simp [model, h1], by simp only [model, h1, ite_false]; exact ht⟩
  · refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ite_eq_right ?_
    rintro ⟨h2, h3⟩
    by_cases h1 : p.1.card = 1
    · simp [model, h1] at h2
    · simp only [model, h1, ite_false] at h3
      exact ht h3

/-- The hypotheses on the numbers. -/
structure Num (G : R.Cut) (K r₀ : ℕ) (g : Fin m → Fin m → ℝ) (α ξ : ℝ) (N B : ℕ) (E C : ℝ) (r : ℕ) : Prop where
  one_le_m : 1 ≤ m
  one_le_K : 1 ≤ K
  one_le_E : 1 ≤ E
  g_ge : ∀ i j, E⁻¹ ≤ g i j
  g_le : ∀ i j, g i j ≤ E
  row : ∀ i, ∑ j, g i j = m
  col : ∀ j, ∑ i, g i j = m
  α_eq : α * m = G.EA.card
  α_lt : α < 1
  ξ_pos : 0 < ξ
  ξ_lt : ξ < 1
  N_gt : K * m < N
  N_le : (N : ℝ) ≤ C * m
  E_pow : E ^ r₀ ≤ C
  r₀_le : (r₀ : ℝ) ≤ C
  α_ge : G.EA.Nonempty → C⁻¹ ≤ α
  β_ge : C⁻¹ ≤ (1 - α) * (1 - ξ)
  r_ge : 4 * r₀ + 2 * B + 2 ≤ r

variable {E C : ℝ} {r : ℕ}

theorem Num.α_nonneg (hn : Num G K r₀ g α ξ N B E C r) : 0 ≤ α := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hn.one_le_m
  have h2 : 0 ≤ α * m := by rw [hn.α_eq]; exact Nat.cast_nonneg _
  exact nonneg_of_mul_nonneg_left h2 h1

theorem Num.one_le_C (hn : Num G K r₀ g α ξ N B E C r) : 1 ≤ C := (one_le_pow₀ hn.one_le_E).trans hn.E_pow

/-- The factors of a piece. -/
def twosAt (G : R.Cut) (q : R.Coord) : Finset R.Coord := G.S.filter fun v => (R.star v.1).card = 2 ∧ G.pc v = q

theorem mem_twosAt {q v : R.Coord} : v ∈ G.twosAt q ↔ v ∈ G.S ∧ (R.star v.1).card = 2 ∧ G.pc v = q := Finset.mem_filter

theorem model_Φ (q : G.Row) (X : R.Coord → Fin m) :
    (G.model g α ξ N B).Φ q X = ∏ v ∈ G.twosAt q.1, R.fac G.ch g v X := rfl

/-- The label at an edge is uniform. -/
theorem uE_label (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (q : G.Row) (c : R.Coord) (k : ℕ) :
    uE (fun X => (G.model g α ξ N B).Φ q X * if pv (({c}, 0) : Finset R.Coord × ℕ) X = k then 1 else 0) =
      uE fun X : R.Coord → Fin m => if val {c} X = k then (1 : ℝ) else 0 := by
  simp only [model_Φ]
  refine peel_label hn.one_le_m hn.row hn.col (G.twosAt q.1) (fun v hv => ?_) c
    (fun X => if val {c} X = k then (1 : ℝ) else 0) fun c' hc' X t => ?_
  · obtain ⟨h1, h2, -⟩ := mem_twosAt.1 hv
    exact h.ch_par v h1 h2
  · simp only [val, Finset.sum_singleton, Function.update_of_ne (Ne.symm hc')]

theorem uE_label_le (hm : 1 ≤ m) (c : R.Coord) (k : ℕ) : uE (fun X : R.Coord → Fin m => if val {c} X = k then (1 : ℝ) else 0) ≤
    if 1 ≤ k ∧ k ≤ m then (m : ℝ)⁻¹ else 0 := by
  split_ifs with h1
  · exact uE_val_le hm (Finset.singleton_nonempty c) k
  · have h2 : (fun X : R.Coord → Fin m => if val {c} X = k then (1 : ℝ) else 0) = fun _ => 0 := by
      funext X
      refine ite_eq_right fun h3 => h1 ?_
      rw [val, Finset.sum_singleton] at h3
      have := (X c).2
      omega
    rw [h2, uE_const hm]

/-- The labels of each type have at most the total weight one. -/
theorem target_label_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (k : ℕ) (t : Ty) :
    (G.model g α ξ N B).target N true k t ≤ 1 := by
  have hm := hn.one_le_m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hk : 1 ≤ k ∧ k ≤ m
  swap
  · -- a label is at least one and at most `m`
    rw [TModel.target]
    refine (Finset.sum_nonpos fun q _ => Finset.sum_nonpos fun p hp => ?_).trans zero_le_one
    split_ifs with h1
    · have h2 : p.1.card = 1 := by simpa [model] using h1.1
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h2
      have h3 : p = ({c}, 0) := Prod.ext hc (mem_forms.1 hp).2
      rw [h3, uE_label h hn]
      have h4 := uE_label_le hm c k
      rw [ite_eq_right hk] at h4
      have h5 := uE_nonneg hm (f := fun X : R.Coord → Fin m => if val {c} X = k then (1 : ℝ) else 0) fun X => by
        split_ifs <;> norm_num
      rw [le_antisymm h4 h5, mul_zero]
    · exact le_rfl
  have hkN : k < N := by
    have := hn.N_gt
    have h1 : 1 * m ≤ K * m := Nat.mul_le_mul_right _ hn.one_le_K
    omega
  have hα := hn.α_nonneg
  have hpA : pA m α k = α := ite_eq_left hk
  obtain ⟨J, hJ⟩ : ∃ J : Finset R.Coord, J = if t = Ty.A then G.EA else G.EAᶜ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = if t = Ty.A then α else 1 - α := ⟨_, rfl⟩
  have hJc : (J.card : ℝ) = w * m := by
    rw [hJ, hw]
    split_ifs
    · exact hn.α_eq.symm
    · have h1 := Finset.card_add_card_compl G.EA
      rw [R.card_coord] at h1
      have h2 : (G.EA.card : ℝ) + (G.EAᶜ.card : ℝ) = m := by exact_mod_cast h1
      rw [sub_mul, hn.α_eq]
      linarith
  have hterm : ∀ q, ∑ p ∈ (G.model g α ξ N B).forms q, (if (G.model g α ξ N B).lab p = true ∧
      (G.model g α ξ N B).acc p t then ((G.model g α ξ N B).pi N p k)⁻¹ *
        uE (fun X => (G.model g α ξ N B).Φ q X * if pv p X = k then 1 else 0) else 0) ≤
      ∑ c ∈ J.filter fun c => G.rowOf c = q, w⁻¹ * (m : ℝ)⁻¹ := by
    intro q
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_card_nsmul _ _ (w⁻¹ * (m : ℝ)⁻¹) fun p hp => ?_).trans ?_
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
      have h2 : p.1.card = 1 := by simpa [model] using h2
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h2
      have h4 : p = ({c}, 0) := Prod.ext hc (mem_forms.1 h1).2
      have h5 : (G.model g α ξ N B).pi N p k = w := by
        rw [pi_eq p hkN, ite_eq_left h2, hpA, hw]
        simp only [model, h2, ite_true] at h3
        by_cases h6 : p.1 ⊆ G.EA
        · rw [ite_eq_left h6] at h3 ⊢; rw [ite_eq_left h3]
        · rw [ite_eq_right h6] at h3 ⊢; rw [ite_eq_right h3]
      have h6 := uE_label_le hm c k
      rw [ite_eq_left hk] at h6
      rw [h5, h4, uE_label h hn]
      refine mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 ?_)
      rw [hw]; split_ifs
      · exact hα
      · linarith [hn.α_lt]
    · rw [Finset.sum_const]
      refine smul_le_smul_of_nonneg_right ?_ (mul_nonneg (inv_nonneg.2 ?_) (by positivity))
      · refine (Finset.card_le_card (t := (J.filter fun c => G.rowOf c = q).image fun c => (({c} : Finset R.Coord), 0))
          fun p hp => ?_).trans Finset.card_image_le
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
        have h2 : p.1.card = 1 := by simpa [model] using h2
        obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h2
        have h4 := mem_forms.1 h1
        refine Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨?_, ?_⟩, (Prod.ext hc h4.2).symm⟩
        · simp only [model, h2, ite_true] at h3
          simp only [hc, Finset.singleton_subset_iff] at h3
          rw [hJ]
          by_cases h6 : c ∈ G.EA
          · rw [ite_eq_left h6] at h3; rw [ite_eq_left h3]; exact h6
          · rw [ite_eq_right h6] at h3; rw [ite_eq_right h3]; exact Finset.mem_compl.2 h6
        · exact Subtype.ext (h.sets_sub h4.1 (by rw [hc]; exact Finset.mem_singleton_self c))
      · rw [hw]; split_ifs
        · exact hα
        · linarith [hn.α_lt]
  rw [TModel.target]
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [Finset.sum_fiberwise_of_maps_to (fun c _ => Finset.mem_univ (G.rowOf c)), Finset.sum_const, nsmul_eq_mul, hJc]
  by_cases hw0 : w = 0
  · rw [hw0]; simp
  · refine le_of_eq ?_
    field_simp

theorem prob_nonneg (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (k : ℕ) (t : Ty) :
    0 ≤ prob (m := m) α ξ k t := by
  have h1 := pA_mem (m := m) hα0 k
  rw [pA] at h1
  cases t
  · exact h1.1
  · exact mul_nonneg (by linarith) hξ0
  · exact mul_nonneg (by linarith) (by linarith)

theorem prob_sum (k : ℕ) : ∑ t, prob (m := m) α ξ k t = 1 := by
  rw [sum_ty]; simp only [prob]; ring

/-- The probability of the type `H` is not small. -/
theorem prAt_H_ge (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (k : ℕ) :
    (1 - α) * ξ ≤ prAt N (prob (m := m) α ξ) k Ty.H := by
  have h1 := pA_mem (m := m) hα0 k
  rw [pA] at h1
  rw [prAt]
  split_ifs with h2 h3
  · exact mul_le_mul_of_nonneg_right (by linarith) hξ0
  · nlinarith
  · exact absurd rfl h3

theorem pv_form_lt (h : G.Ok K r₀) (hK : 1 ≤ K) (hN : K * m < N) {q : G.Row} {p : Finset R.Coord × ℕ}
    (hp : p ∈ (G.model g α ξ N B).forms q) (X : R.Coord → Fin m) : pv p X ≤ K * m := by
  obtain ⟨h1, h2⟩ := mem_forms.1 hp
  rw [pv, h2, add_zero, val]
  calc _ ≤ p.1.card * m := by
        rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun c _ => (X c).2
    _ ≤ K * m := Nat.mul_le_mul_right _ (h.card_set_le hK h1)

/-- The probability of the accepted types is not small. -/
theorem pi_form_ge (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) {q : G.Row} {p : Finset R.Coord × ℕ}
    (hp : p ∈ (G.model g α ξ N B).forms q) (X : R.Coord → Fin m) :
    C⁻¹ ≤ (G.model g α ξ N B).pi N p (pv p X) := by
  have hα := hn.α_nonneg
  have h1 := pA_mem (m := m) hα (pv p X)
  have h3 : (1 - α) * (1 - ξ) ≤ 1 - pA m α (pv p X) := by
    have := hn.ξ_pos
    have := hn.α_lt
    nlinarith
  rw [pi_eq p ((pv_form_lt h hn.one_le_K hn.N_gt hp X).trans_lt hn.N_gt)]
  split_ifs with h4 h5
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h4
    have h6 := hn.α_ge ⟨c, h5 (by rw [hc]; exact Finset.mem_singleton_self c)⟩
    rw [pA, ite_eq_left]
    · exact h6
    · rw [pv, (mem_forms.1 hp).2, hc, val, Finset.sum_singleton]
      have := (X c).2
      omega
  · exact hn.β_ge.trans h3
  · exact hn.β_ge.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hn.ξ_lt]))

/-- The factor of one form in the test of the donor `d`. -/
theorem acc_factor_ge (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) {q : G.Row} {p : Finset R.Coord × ℕ}
    (hp : p ∈ (G.model g α ξ N B).forms q) (X : R.Coord → Fin m) (d : {d // d ∈ G.Dn}) :
    (if p.1 = {d.1} then ξ else 1) ≤
      (∑ t, prAt N (G.model g α ξ N B).pr (pv p X) t * if (G.model g α ξ N B).acc' d p t then 1 else 0) *
        ((G.model g α ξ N B).pi N p (pv p X))⁻¹ := by
  have hC := hn.one_le_C
  have h0 : 0 < (G.model g α ξ N B).pi N p (pv p X) :=
    (inv_pos.2 (by linarith)).trans_le (pi_form_ge h hn hp X)
  have hk := (pv_form_lt h hn.one_le_K hn.N_gt hp X).trans_lt hn.N_gt
  rw [← div_eq_mul_inv, le_div_iff₀ h0]
  by_cases h1 : p.1 = {d.1}
  · have h2 : p.1.card = 1 := by rw [h1, Finset.card_singleton]
    rw [ite_eq_left h1, pi_eq p hk, ite_eq_left h2, sum_ty]
    have hα := hn.α_nonneg
    have h3 := pA_mem (m := m) hα (pv p X)
    by_cases h4 : p.1 ⊆ G.EA
    · simp only [model, h2, h1 ▸ h4, h1, h4, prAt, hk, ite_true, prob]
      simp
      change ξ * pA m α _ ≤ pA m α _
      nlinarith [hn.ξ_lt]
    · simp only [model, h2, h1, h1 ▸ h4, h4, prAt, hk, ite_true, prob]
      simp
      change ξ * (1 - pA m α _) ≤ (1 - pA m α _) * ξ
      rw [mul_comm]
  · rw [ite_eq_right h1, one_mul]
    refine le_of_eq (Finset.sum_congr rfl fun t _ => ?_)
    congr 1
    rw [TModel.ac]
    refine if_congr ?_ rfl rfl
    simp only [model]
    exact ⟨fun h2 => ⟨h2, fun h3 => absurd h3 h1⟩, fun h2 => h2.1⟩

/-- The model satisfies the hypotheses of the count. -/
theorem model_ok (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r)
    (hload : ∀ k < N, loadAt G g α ξ N B k ≤ (1 - pA m α k) * (1 - ξ)) :
    (G.model g α ξ N B).Ok N C (ξ * ((1 - α) * ξ) ^ (2 * B + 2)) r := by
  have hα := hn.α_nonneg
  have hC := hn.one_le_C
  have hξ1 := hn.ξ_lt
  have hξ0 := hn.ξ_pos
  have hα1 := hn.α_lt
  have hE := hn.one_le_E
  have hE0 : 0 < E := by linarith
  have hr₀ : 1 ≤ r₀ := by
    obtain ⟨c⟩ : Nonempty R.Coord := by
      rw [← Fintype.card_pos_iff, R.card_coord]; exact hn.one_le_m
    refine le_trans (Finset.card_pos.2 ⟨c, ?_⟩) (h.fibre (G.pc c))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hr := hn.r_ge
  have htw : ∀ q, (G.twosAt q).card ≤ r₀ := fun q => (Finset.card_le_card fun v hv =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_twosAt.1 hv).2.2⟩).trans (h.fibre q)
  have hfac : ∀ v X, E⁻¹ ≤ R.fac G.ch g v X ∧ R.fac G.ch g v X ≤ E := fun v X => ⟨hn.g_ge _ _, hn.g_le _ _⟩
  have hEi : 0 < E⁻¹ := inv_pos.2 hE0
  refine ⟨hC, by omega, hn.one_le_m, by have : 0 < 1 - α := by linarith
                                        positivity, R.card_coord, fun q => ?_, ?_, fun q p hp X => ?_, hn.N_le,
    fun q p hp => ?_, fun q p hp => (mem_forms.1 hp).2, fun q p hp c hc => ?_, fun c => ?_, fun q p hp => ?_, fun q => ?_,
    fun k t => ?_, fun k => ?_, fun q X => ?_, fun q X => ?_, fun q => ?_, fun q p hp X => pi_form_ge h hn hp X,
    fun κ k t => ?_, ?_, fun q => ?_, fun j d p hp => ?_, fun j d p hp c hc => ?_, fun j d => ?_, fun j d => ?_,
    fun d p t ht => ht.1, fun j d X => ?_⟩
  · obtain ⟨q, hq⟩ := q
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨c, rfl⟩
  · have h1 : Fintype.card R.Coord ≤ Fintype.card G.Row * r₀ := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := G.rowOf) (t := Finset.univ) fun c _ =>
        Finset.mem_coe.2 (Finset.mem_univ _), ← smul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun q _ => (Finset.card_le_card fun c hc => ?_).trans (h.fibre q.1)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.1 hc).2⟩
    rw [R.card_coord] at h1
    have h2 : (m : ℝ) ≤ Fintype.card G.Row * r₀ := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left hn.r₀_le (Nat.cast_nonneg (Fintype.card G.Row) : (0 : ℝ) ≤ _)
    linarith
  · exact (pv_form_lt h hn.one_le_K hn.N_gt hp X).trans_lt hn.N_gt
  · exact h.sets_nonempty (mem_forms.1 hp).1
  · exact Subtype.ext (h.sets_sub (mem_forms.1 hp).1 hc)
  · exact mem_forms.2 ⟨mem_sets.2 (Or.inl ⟨c, rfl, rfl⟩), rfl⟩
  · simp only [model, decide_eq_true_eq, Finset.card_eq_one]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, Prod.ext hc (mem_forms.1 hp).2⟩, fun ⟨c, hc⟩ => ⟨c, congrArg Prod.fst hc⟩⟩
  · exact Finset.card_image_le.trans ((h.card_sets_le q.1).trans (by omega))
  · exact prob_nonneg hα hα1.le hξ0.le hξ1.le k t
  · exact prob_sum k
  · rw [model_Φ]
    calc C⁻¹ ≤ (E ^ r₀)⁻¹ := inv_anti₀ (by positivity) hn.E_pow
      _ = E⁻¹ ^ r₀ := (inv_pow _ _).symm
      _ ≤ E⁻¹ ^ (G.twosAt q.1).card := pow_le_pow_of_le_one hEi.le (inv_le_one_of_one_le₀ hE) (htw q.1)
      _ = ∏ _v ∈ G.twosAt q.1, E⁻¹ := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hEi.le) fun v _ => (hfac v X).1
  · rw [model_Φ]
    calc _ ≤ ∏ _v ∈ G.twosAt q.1, E := Finset.prod_le_prod₀ (fun v _ => hEi.le.trans (hfac v X).1) fun v _ => (hfac v X).2
      _ = E ^ (G.twosAt q.1).card := Finset.prod_const _
      _ ≤ E ^ r₀ := pow_le_pow_right₀ hE (htw q.1)
      _ ≤ C := hn.E_pow
  · have h1 := peel_down (R := R) (ch := G.ch) hn.one_le_m hn.row (G.twosAt q.1)
      (fun v hv => h.ch_par v (mem_twosAt.1 hv).1 (mem_twosAt.1 hv).2.1) (fun _ => 1) fun v _ X t => rfl
    simp only [mul_one] at h1
    rw [uE_const hn.one_le_m] at h1
    exact h1
  · cases κ
    · by_cases hk : k < N
      · rw [target_sum k hk]
        split_ifs
        · have h1 := hload k hk
          have h2 := pA_mem (m := m) hα k
          have h3 : 0 < (1 - pA m α k) * (1 - ξ) := mul_pos (by linarith) (by linarith)
          rw [inv_mul_le_iff₀ h3, mul_one]
          exact h1
        · exact zero_le_one
      · -- beyond `N` there are no sums
        rw [TModel.target]
        refine (Finset.sum_nonpos fun q _ => Finset.sum_nonpos fun p hp => ?_).trans zero_le_one
        split_ifs
        · have h1 : (fun X => (G.model g α ξ N B).Φ q X * if pv p X = k then (1 : ℝ) else 0) = fun _ => 0 := by
            funext X
            rw [ite_eq_right, mul_zero]
            have h2 := pv_form_lt h hn.one_le_K hn.N_gt hp X
            have h3 := hn.N_gt
            omega
          rw [h1, uE_const hn.one_le_m, mul_zero]
        · exact le_rfl
    · exact target_label_le h hn k t
  · have h1 : Fintype.card {d // d ∈ G.Dn} ≤ m := by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ _).trans_eq R.card_coord
    exact_mod_cast h1
  · refine (Finset.card_le_card_of_injOn (fun d => d.1) (fun d hd => ?_) fun _ _ _ _ h => Subtype.ext h).trans
      ((h.fibre q.1).trans (by omega))
    have h1 : (G.model g α ξ N B).dq d = q :=
      of_mem_filter (p := fun e => (G.model g α ξ N B).dq e = q) (Finset.mem_coe.1 hd)
    have h2 : G.pc d.1 = q.1 := by rw [← h1]; rfl
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
  · rcases Finset.mem_union.1 hp with h1 | h1
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
      exact rests_nonempty hs
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h1).1
      exact Finset.singleton_nonempty _
  · refine Subtype.ext ?_
    rcases Finset.mem_union.1 hp with h1 | h1
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨w, h2, h3, rfl⟩ := mem_rests.1 hs
      exact h.pc_end d.2 h2 h3 (Finset.mem_of_mem_erase hc)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h1).1
      rw [Finset.mem_singleton.1 hc]; rfl
  · rw [Finset.disjoint_left]
    intro p hp hp'
    have h2 := (mem_forms.1 hp).2
    rcases Finset.mem_union.1 hp' with h1 | h1
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
      simp at h2
    · exact (Finset.mem_filter.1 h1).2 h2
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := (Finset.card_image_le (s := rests d.1) (f := fun s => (s, (j.1 : ℕ) + 1))).trans (card_rests d.1)
    have h2 := (Finset.card_filter_le ((Finset.univ : Finset (Fin (2 * B))).image fun i =>
      (({d.1} : Finset R.Coord), ((j.2 i : Fin (N + 1)) : ℕ))) fun p => p.2 ≠ 0).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  · obtain ⟨η, hη⟩ : ∃ η, η = (1 - α) * ξ := ⟨_, rfl⟩
    have hη0 : 0 < η := by rw [hη]; exact mul_pos (by linarith) hξ0
    have hη1 : η ≤ 1 := by rw [hη]; nlinarith
    rw [← hη]
    refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun p hp => ?_)
    · calc ξ ≤ ∏ p ∈ (G.model g α ξ N B).forms ((G.model g α ξ N B).dq d), (if p = (({d.1} : Finset R.Coord), 0) then ξ else 1) := by
            rw [Finset.prod_ite_eq']
            split_ifs
            · exact le_rfl
            · exact hξ1.le
        _ ≤ _ := by
            refine Finset.prod_le_prod₀ (fun p _ => by split_ifs <;> linarith) fun p hp => ?_
            refine le_trans (le_of_eq (if_congr ?_ rfl rfl)) (acc_factor_ge h hn hp X d)
            exact ⟨fun h1 => congrArg Prod.fst h1, fun h1 => Prod.ext h1 (mem_forms.1 hp).2⟩
    · have h1 : ((G.model g α ξ N B).ext j d).card ≤ 2 * B + 2 := by
        refine (Finset.card_union_le _ _).trans ?_
        have h1 := (Finset.card_image_le (s := rests d.1) (f := fun s => (s, (j.1 : ℕ) + 1))).trans (card_rests d.1)
        have h2 := (Finset.card_filter_le ((Finset.univ : Finset (Fin (2 * B))).image fun i =>
          (({d.1} : Finset R.Coord), ((j.2 i : Fin (N + 1)) : ℕ))) fun p => p.2 ≠ 0).trans Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      calc η ^ (2 * B + 2) ≤ η ^ ((G.model g α ξ N B).ext j d).card := pow_le_pow_of_le_one hη0.le hη1 h1
        _ = ∏ _p ∈ (G.model g α ξ N B).ext j d, η := (Finset.prod_const _).symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hη0.le) fun p _ => hη ▸ prAt_H_ge hα hα1.le hξ0.le hξ1.le _
    · exact (by split_ifs <;> linarith : (0 : ℝ) ≤ if p.1 = {d.1} then ξ else 1).trans (acc_factor_ge h hn hp X d)

end Cut

end Rooting

end AntimagicTrees
