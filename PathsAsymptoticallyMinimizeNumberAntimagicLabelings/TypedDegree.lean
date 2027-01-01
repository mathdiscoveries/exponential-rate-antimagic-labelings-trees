/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedMean

/-!
# The degrees of the integers

The total weight of the options that contain a given integer as a label or as a sum, with the type of this
integer held fixed: bounded differences and the mean. This is the part of Lemma 5.1 of the written proof on the
degrees of the resources.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] {m N : ℕ} {G : TModel I Q Dn J m}

/-- The degree of the integer `k` when its type is `t`. -/
def dgt (G : TModel I Q Dn J m) (N : ℕ) (κ : Bool) (k : Fin N) (t : Ty) (ω : Fin N → Ty) : ℝ :=
  G.dg N κ k (Function.update ω k t)

/-- The weight that is lost at the integer `k` because values coincide. -/
def lost (G : TModel I Q Dn J m) (k : ℕ) : ℝ :=
  ∑ q, ∑ p ∈ G.forms q, uE fun X => G.Φ q X * (1 - if G.Inj q X then (1 : ℝ) else 0) * if pv p X = k then 1 else 0

namespace Ok

variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

theorem dg_eq_dgt (κ : Bool) (k : Fin N) (ω : Fin N → Ty) : G.dg N κ k ω = G.dgt N κ k (ω k) ω := by
  rw [dgt, Function.update_eq_self]

/-- Summation over all forms of a quantity that is at most `c / m`. -/
theorem sum_forms_le {F : Q → Finset I × ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ q, ∀ p ∈ G.forms q, F q p ≤ c * (m : ℝ)⁻¹) : ∑ q, ∑ p ∈ G.forms q, F q p ≤ r * c := by
  calc _ ≤ ∑ q, ((G.forms q).card : ℝ) * (c * (m : ℝ)⁻¹) := Finset.sum_le_sum fun q _ => by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ (hF q)
    _ = (∑ q, ((G.forms q).card : ℝ)) * (c * (m : ℝ)⁻¹) := by rw [Finset.sum_mul]
    _ ≤ r * m * (c * (m : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hG.sum_card_forms (by positivity)
    _ = r * c := by have := hG.m_pos; field_simp

theorem dgt_bddDiff (κ : Bool) (k : Fin N) (t : Ty) :
    BddDiff (G.dgt N κ k t) (r * (C * C ^ r * r) / m) := by
  intro ω i s
  have hC := hG.C_pos
  have hm := hG.m_pos
  by_cases hik : i = k
  · subst hik
    rw [dgt, dgt, Function.update_idem, sub_self, abs_zero]
    positivity
  rw [dgt, dgt, Function.update_comm hik, dg, dg, ← Finset.sum_sub_distrib]
  set ω' := Function.update ω k t
  have h1 : ∀ q, ∀ p ∈ G.forms q,
      |(if G.lab p = κ then uE (fun X => G.Φ q X * G.Wt N q X (Function.update ω' i s) * if pv p X = k then 1 else 0)
        else 0) - (if G.lab p = κ then uE (fun X => G.Φ q X * G.Wt N q X ω' * if pv p X = k then 1 else 0) else 0)| ≤
      C * C ^ r * (r * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹)) := by
    intro q p hp
    split_ifs with hκ
    · rw [← uE_sub]
      refine (abs_uE_le hG.one_le_m (g := fun X => C * C ^ r *
        ∑ p' ∈ (G.forms q).erase p, if pv p X = k ∧ pv p' X = i then (1 : ℝ) else 0) fun X => ?_).trans ?_
      · have h0 : (0 : ℝ) ≤ ∑ p' ∈ (G.forms q).erase p, if pv p X = k ∧ pv p' X = i then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        by_cases hpk : pv p X = k
        · rw [ite_eq_left hpk, mul_one, mul_one, ← mul_sub, abs_mul, abs_of_pos (hG.Φ_pos q X), mul_assoc C]
          refine mul_le_mul (hG.Φ_le q X) ((hG.abs_Wt_update_le q X ω' i s).trans ?_) (abs_nonneg _) hC.le
          refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
          rw [← Finset.add_sum_erase _ _ hp, ite_eq_right, zero_add]
          · exact Finset.sum_congr rfl fun p' _ => by simp [hpk]
          · rw [hpk]
            exact fun h => hik (Fin.ext h.symm)
        · rw [ite_eq_right hpk, mul_zero, mul_zero, sub_zero, abs_zero]
          positivity
      · rw [uE_mul_left, uE_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _p' ∈ (G.forms q).erase p, (m : ℝ)⁻¹ * (m : ℝ)⁻¹ := Finset.sum_le_sum fun p' hp' =>
              hG.uE_forms_pair_le hp (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp').symm k i
          _ = ((G.forms q).erase p).card * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ r * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (Finset.card_erase_le).trans (hG.card_forms q)
    · rw [sub_self, abs_zero]
      positivity
  calc _ ≤ ∑ q, ∑ p ∈ G.forms q, C * C ^ r * (r * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => h1 q p hp)
    _ ≤ r * (C * C ^ r * (r * (m : ℝ)⁻¹)) := hG.sum_forms_le (by positivity) fun q p _ => le_of_eq (by ring)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The mean of the weight of an option with the value `k` of the form `p`, when the type of `k` is `t`. -/
theorem pE_Wt_update {q : Q} {p : Finset I × ℕ} (hp : p ∈ G.forms q) (k : Fin N) (t : Ty) (X : I → Fin m)
    (hX : G.Inj q X) (hk : pv p X = k) :
    pE (fun i : Fin N => G.pr i) (fun ω => G.Wt N q X (Function.update ω k t)) = G.ac p t * (G.pi N p k)⁻¹ := by
  have h1 : (fun ω : Fin N → Ty => G.Wt N q X (Function.update ω k t)) = fun ω =>
      (G.ac p t * (G.pi N p k)⁻¹) * pW ((G.forms q).erase p) (G.hW N X) X ω := by
    funext ω
    rw [Wt, ite_eq_left hX, pW, ← Finset.mul_prod_erase _ _ hp, hW, hk, tyAt_update_self, pW]
    congr 1
    refine Finset.prod_congr rfl fun p' hp' => ?_
    rw [tyAt_update_of_ne]
    intro h
    exact Finset.ne_of_mem_erase hp' (hX (Finset.mem_of_mem_erase hp') hp (h.trans hk.symm))
  rw [h1, pE_mul_left, pE_pW hG.pr_sum _ _ _ (hX.mono (by simp [Finset.erase_subset]))]
  rw [Finset.prod_eq_one, mul_one]
  intro p' hp'
  have h2 := (hG.pi_inv_mem (Finset.mem_of_mem_erase hp') X).1
  simp only [hW, ← mul_assoc]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (inv_pos.1 h2).ne'

theorem pi_inv_le_of_lt {q : Q} {p : Finset I × ℕ} (hp : p ∈ G.forms q) {k : ℕ} {X : I → Fin m} (hk : pv p X = k) :
    0 < (G.pi N p k)⁻¹ ∧ (G.pi N p k)⁻¹ ≤ C := hk ▸ hG.pi_inv_mem hp X

theorem abs_pE_dgt_sub_le (κ : Bool) (k : Fin N) (t : Ty) :
    |pE (fun i : Fin N => G.pr i) (G.dgt N κ k t) - G.target N κ k t| ≤ C * G.lost k := by
  have hC := hG.C_pos
  have h1 : pE (fun i : Fin N => G.pr i) (G.dgt N κ k t) = ∑ q, ∑ p ∈ G.forms q, if G.lab p = κ then
      uE (fun X => G.Φ q X * (if G.Inj q X then G.ac p t * (G.pi N p k)⁻¹ else 0) * if pv p X = k then 1 else 0)
        else 0 := by
    unfold dgt dg
    rw [pE_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pE_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs
    · rw [pE_uE_comm]
      congr 1
      funext X
      rw [pE_mul_right]
      by_cases hk : pv p X = k
      · rw [ite_eq_left hk, mul_one, mul_one, pE_mul_left]
        congr 1
        split_ifs with hX
        · exact hG.pE_Wt_update hp k t X hX hk
        · have h2 : (fun ω : Fin N → Ty => G.Wt N q X (Function.update ω k t)) = fun _ => 0 :=
            funext fun ω => ite_eq_right hX
          rw [h2]
          simp [pE]
      · rw [ite_eq_right hk, mul_zero, mul_zero]
    · simp [pE]
  rw [h1, target, lost, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [← uE_mul_left C]
  by_cases hκ : G.lab p = κ
  · have h3 : (if G.lab p = κ ∧ G.acc p t then
        (G.pi N p k)⁻¹ * uE (fun X => G.Φ q X * if pv p X = k then 1 else 0) else 0) =
        uE (fun X => G.Φ q X * (G.ac p t * (G.pi N p k)⁻¹) * if pv p X = k then 1 else 0) := by
      rw [ac]
      by_cases ha : G.acc p t
      · rw [ite_eq_left ⟨hκ, ha⟩, ite_eq_left ha, ← uE_mul_left]
        congr 1
        funext X
        ring
      · rw [ite_eq_right fun h => ha h.2, ite_eq_right ha]
        simp [uE, pE]
    rw [ite_eq_left hκ, h3, ← uE_sub]
    refine abs_uE_le hG.one_le_m fun X => ?_
    by_cases hk : pv p X = k
    · have h4 := hG.pi_inv_le_of_lt hp hk
      have h5 := ac_mem (G := G) p t
      have h6 := hG.Φ_pos q X
      rw [ite_eq_left hk]
      split_ifs
      · simp
      · rw [mul_zero, zero_mul, zero_sub, abs_neg, mul_one, sub_zero, mul_one, mul_one,
          abs_of_nonneg (mul_nonneg h6.le (mul_nonneg h5.1 h4.1.le))]
        have h7 : G.ac p t * (G.pi N p k)⁻¹ ≤ 1 * C := mul_le_mul h5.2 h4.2 h4.1.le zero_le_one
        nlinarith
    · rw [ite_eq_right hk]
      simp
  · rw [ite_eq_right hκ, ite_eq_right fun h => hκ h.1, sub_self, abs_zero]
    refine uE_nonneg hG.one_le_m fun X => ?_
    have h6 := hG.Φ_pos q X
    split_ifs <;> simp [h6.le, hC.le, mul_nonneg]

theorem lost_nonneg (k : ℕ) : 0 ≤ G.lost k := by
  refine Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ => uE_nonneg hG.one_le_m fun X => ?_
  have h6 := hG.Φ_pos q X
  split_ifs <;> simp [h6.le]

theorem lost_le (k : ℕ) : G.lost k ≤ r * C := by
  refine hG.sum_forms_le hG.C_pos.le fun q p hp => ?_
  rw [← mul_one C, mul_assoc, one_mul]
  refine le_trans (uE_mono hG.one_le_m (g := fun X => C * if pv p X = k then 1 else 0) fun X => ?_) ?_
  · have h6 := hG.Φ_pos q X
    have h7 := hG.Φ_le q X
    have h8 := hG.C_pos
    split_ifs <;> simp [h7, h8.le]
  · rw [uE_mul_left]
    exact mul_le_mul_of_nonneg_left (uE_pv_le hG.one_le_m (hG.forms_ne q p hp) k) hG.C_pos.le

theorem sum_lost_le : ∑ k : Fin N, G.lost k ≤ r * (C * r ^ 2) := by
  unfold lost
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
  refine hG.sum_forms_le (by have := hG.C_pos; positivity) fun q p hp => ?_
  rw [← uE_sum]
  refine le_trans (uE_mono hG.one_le_m (g := fun X => C * (1 - if G.Inj q X then (1 : ℝ) else 0)) fun X => ?_) ?_
  · rw [← Finset.mul_sum]
    have h1 : ∑ k : Fin N, (if pv p X = k then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨pv p X, hG.lt_N q p hp X⟩ : Fin N)]
      · simp
      · exact fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm)
      · simp
    rw [h1, mul_one]
    refine mul_le_mul_of_nonneg_right (hG.Φ_le q X) ?_
    split_ifs <;> norm_num
  · rw [uE_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hG.uE_not_inj_le q) hG.C_pos.le

/-- If all degrees are close to their means, then the sum of the squared deviations from the targets is small. -/
theorem sum_sq_dev_le {s : ℝ} (hs : 0 ≤ s) {ω : Fin N → Ty}
    (h : ∀ κ k t, |G.dgt N κ k t ω - pE (fun i : Fin N => G.pr i) (G.dgt N κ k t)| ≤ s) :
    ∑ κ : Bool, ∑ k : Fin N, (G.dg N κ k ω - G.target N κ k (ω k)) ^ 2 ≤
      4 * N * s ^ 2 + 4 * (C ^ 2 * (r * C * (r * (C * r ^ 2)))) := by
  have hC := hG.C_pos
  have h1 : ∀ κ : Bool, ∀ k : Fin N, (G.dg N κ k ω - G.target N κ k (ω k)) ^ 2 ≤
      2 * s ^ 2 + 2 * (C ^ 2 * (r * C * G.lost k)) := by
    intro κ k
    rw [hG.dg_eq_dgt]
    have h2 := h κ k (ω k)
    have h3 := hG.abs_pE_dgt_sub_le κ k (ω k)
    set a := G.dgt N κ k (ω k) ω
    set b := pE (fun i : Fin N => G.pr i) (G.dgt N κ k (ω k))
    set c := G.target N κ k (ω k)
    have h4 : (a - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - c) ^ 2 := by nlinarith [sq_nonneg ((a - b) - (b - c))]
    have h5 : (a - b) ^ 2 ≤ s ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have h6 : (b - c) ^ 2 ≤ (C * G.lost k) ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
    have h7 : (C * G.lost k) ^ 2 ≤ C ^ 2 * (r * C * G.lost k) := by
      rw [mul_pow, sq (G.lost k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hG.lost_le k) (hG.lost_nonneg k)) (by positivity)
    linarith
  calc _ ≤ ∑ _κ : Bool, ∑ k : Fin N, (2 * s ^ 2 + 2 * (C ^ 2 * (r * C * G.lost k))) :=
        Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun k _ => h1 κ k
    _ = 4 * N * s ^ 2 + 4 * (C ^ 2 * (r * C * ∑ k : Fin N, G.lost k)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        have h2 := mul_le_mul_of_nonneg_left hG.sum_lost_le (show 0 ≤ C ^ 2 * (r * C) by positivity)
        linarith

/-- The degree of an integer is bounded. -/
theorem dg_le (κ : Bool) (k : ℕ) (ω : Fin N → Ty) : G.dg N κ k ω ≤ r * (C * C ^ r) := by
  have hC := hG.C_pos
  refine hG.sum_forms_le (by positivity) fun q p hp => ?_
  split_ifs
  · refine le_trans (uE_mono hG.one_le_m (g := fun X => C * C ^ r * if pv p X = k then 1 else 0) fun X => ?_) ?_
    · refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
      exact mul_le_mul (hG.Φ_le q X) (hG.Wt_mem q X ω).2 (hG.Wt_mem q X ω).1 hC.le
    · rw [uE_mul_left]
      exact mul_le_mul_of_nonneg_left (uE_pv_le hG.one_le_m (hG.forms_ne q p hp) k) (by positivity)
  · positivity

end Ok

end TModel

end AntimagicTrees
