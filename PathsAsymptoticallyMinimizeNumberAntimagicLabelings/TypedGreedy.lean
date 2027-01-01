/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedDegree
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The greedy model of the typed options

For fixed types of the integers the options of the typed model satisfy the hypotheses of the random greedy
theorem. The vertices are the rows and the pairs of a kind (label or sum) and an integer below `N`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] {m N : ℕ} {G : TModel I Q Dn J m}

/-- The vertices of the greedy model: the rows, and the integers below `N` as labels or as sums. -/
def Vx (Q : Type*) (N : ℕ) : Type _ := Q ⊕ Bool × Fin N

instance {Q : Type*} [Fintype Q] {N : ℕ} : Fintype (Vx Q N) := inferInstanceAs (Fintype (Q ⊕ Bool × Fin N))

/-- A row as a vertex. -/
def vr {N : ℕ} (q : Q) : Vx Q N := Sum.inl q

/-- An integer with its kind as a vertex. -/
def vi {N : ℕ} (u : Bool × Fin N) : Vx Q N := Sum.inr u

theorem vr_inj {q q' : Q} (h : (vr q : Vx Q N) = vr q') : q = q' := Sum.inl_injective h

theorem vi_inj {u v : Bool × Fin N} (h : (vi u : Vx Q N) = vi v) : u = v := Sum.inr_injective h

theorem card_Vx : Fintype.card (Vx Q N) = Fintype.card Q + 2 * N := by
  change Fintype.card (Q ⊕ Bool × Fin N) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- The options for the types `ω`. -/
abbrev Opt (G : TModel I Q Dn J m) (ω : Fin N → Ty) : Type _ := {e : Q × (I → Fin m) // G.Vld ω e.1 e.2}

/-- The option `e` uses the vertex `v`. -/
def On (G : TModel I Q Dn J m) {ω : Fin N → Ty} (e : G.Opt ω) (v : Vx Q N) : Prop :=
  Sum.elim (fun q => q = e.1.1) (fun κk => ∃ p ∈ G.forms e.1.1, G.lab p = κk.1 ∧ pv p e.1.2 = κk.2) v

/-- The greedy model for the types `ω`. -/
def gm (G : TModel I Q Dn J m) (ω : Fin N → Ty) : GreedyModel (Vx Q N) (G.Opt ω) where
  vs e := Finset.univ.filter fun v => G.On e v
  b e := (m : ℝ)⁻¹ ^ m * (G.Φ e.1.1 e.1.2 * G.wv N e.1.1 e.1.2)
  β _ := (m : ℝ)⁻¹ ^ m
  d v := Sum.elim (fun _ => 1) (fun κk => G.target N κk.1 κk.2 (ω κk.2)) v
  rows := Finset.univ.image vr

theorem gm_R (ω : Fin N → Ty) : (G.gm ω).R = Fintype.card Q := by
  rw [GreedyModel.R, gm, Finset.card_image_of_injective _ fun _ _ => vr_inj, Finset.card_univ]

theorem mem_vs {ω : Fin N → Ty} (e : G.Opt ω) (v : Vx Q N) : v ∈ (G.gm ω).vs e ↔ G.On e v := by
  simp [gm]

namespace Ok

variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

/-- Sums over the options are means over all labels. -/
theorem sum_opt (ω : Fin N → Ty) (h : Q → (I → Fin m) → ℝ) :
    ∑ e : G.Opt ω, (G.gm ω).b e * h e.1.1 e.1.2 = ∑ q, uE fun X => G.Φ q X * G.Wt N q X ω * h q X := by
  have h1 : ∑ e : G.Opt ω, (G.gm ω).b e * h e.1.1 e.1.2 = ∑ e : Q × (I → Fin m), if G.Vld ω e.1 e.2 then
      (m : ℝ)⁻¹ ^ m * (G.Φ e.1 e.2 * G.wv N e.1 e.2) * h e.1 e.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun e : Q × (I → Fin m) => G.Vld ω e.1 e.2) (by simp)
      fun e : Q × (I → Fin m) => (m : ℝ)⁻¹ ^ m * (G.Φ e.1 e.2 * G.wv N e.1 e.2) * h e.1 e.2).symm
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun X _ => ?_
  simp only
  rw [Wt_eq, Finset.prod_const, Finset.card_univ, hG.card_I]
  split_ifs
  · ring
  · ring

theorem Φ_Wt_mem (q : Q) (X : I → Fin m) (ω : Fin N → Ty) :
    0 ≤ G.Φ q X * G.Wt N q X ω ∧ G.Φ q X * G.Wt N q X ω ≤ C * C ^ r :=
  ⟨mul_nonneg (hG.Φ_pos q X).le (hG.Wt_mem q X ω).1,
    mul_le_mul (hG.Φ_le q X) (hG.Wt_mem q X ω).2 (hG.Wt_mem q X ω).1 hG.C_pos.le⟩

theorem uE_Wt_form_le {q : Q} {p : Finset I × ℕ} (hp : p ∈ G.forms q) (k : ℕ) (ω : Fin N → Ty) :
    uE (fun X => G.Φ q X * G.Wt N q X ω * if pv p X = k then 1 else 0) ≤ C * C ^ r * (m : ℝ)⁻¹ := by
  have hC := hG.C_pos
  refine le_trans (uE_mono hG.one_le_m (g := fun X => C * C ^ r * if pv p X = k then 1 else 0) fun X => ?_) ?_
  · exact mul_le_mul_of_nonneg_right (hG.Φ_Wt_mem q X ω).2 (by split_ifs <;> norm_num)
  · rw [uE_mul_left]
    exact mul_le_mul_of_nonneg_left (uE_pv_le hG.one_le_m (hG.forms_ne q p hp) k) (by positivity)

/-- The degree of a row. -/
theorem deg_inl (ω : Fin N → Ty) (q : Q) :
    ∑ e, (if vr q ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) = G.rs N q (fun _ => 1) ω := by
  have h1 : ∀ e : G.Opt ω, (if vr q ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) =
      (G.gm ω).b e * if q = e.1.1 then 1 else 0 := fun e => by
    have h : G.On e (vr q) ↔ q = e.1.1 := Iff.rfl
    simp only [mem_vs, h]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun e _ => h1 e, hG.sum_opt ω fun q' _ => if q = q' then 1 else 0,
    Finset.sum_eq_single q]
  · simp [rs]
  · intro q' _ hq
    simp [Ne.symm hq, uE, pE]
  · simp

/-- The degree of an integer. -/
theorem deg_inr (ω : Fin N → Ty) (κ : Bool) (k : Fin N) :
    ∑ e, (if vi (κ, k) ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) = G.dg N κ k ω := by
  have h1 : ∀ e : G.Opt ω, (if vi (κ, k) ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) =
      (G.gm ω).b e * ∑ p ∈ G.forms e.1.1, if G.lab p = κ then (if pv p e.1.2 = k then (1 : ℝ) else 0) else 0 := by
    intro e
    simp only [mem_vs]
    split_ifs with h
    · obtain ⟨p, hp, h2, h3⟩ := h
      rw [Finset.sum_eq_single p]
      · rw [ite_eq_left h2, ite_eq_left h3, mul_one]
      · intro p' hp' hne
        split_ifs with h4 h5
        · exact absurd (e.2.1 hp' hp (h5.trans h3.symm)) hne
        · rfl
        · rfl
      · exact fun h => absurd hp h
    · rw [Finset.sum_eq_zero, mul_zero]
      intro p hp
      split_ifs with h4 h5
      · exact absurd ⟨p, hp, h4, h5⟩ h
      · rfl
      · rfl
  rw [Finset.sum_congr rfl fun e _ => h1 e, hG.sum_opt ω fun q X => ∑ p ∈ G.forms q, if G.lab p = κ then
    (if pv p X = k then (1 : ℝ) else 0) else 0, dg]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.mul_sum]
  rw [uE_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rfl
  · simp [uE, pE]

theorem pi_le_one {q : Q} {p : Finset I × ℕ} (hp : p ∈ G.forms q) (X : I → Fin m) : G.pi N p (pv p X) ≤ 1 := by
  rw [pi, ← hG.pr_sum (pv p X)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [prAt, ite_eq_left (hG.lt_N q p hp X)]
  exact mul_le_of_le_one_right (hG.pr_nonneg _ _) (ac_mem p t).2

theorem one_le_wv (q : Q) (X : I → Fin m) : 1 ≤ G.wv N q X :=
  Finset.one_le_prod₀ fun _ hp => (one_le_inv₀ (inv_pos.1 (hG.pi_inv_mem hp X).1)).2 (hG.pi_le_one hp X)

theorem abs_log_le (q : Q) (X : I → Fin m) : |Real.log (G.Φ q X * G.wv N q X)| ≤ C * C ^ r := by
  have hC := hG.C_pos
  have h1 := hG.one_le_C
  have h2 : 1 ≤ C ^ r := one_le_pow₀ h1
  have h3 := hG.Φ_pos q X
  have h4 := hG.wv_pos q X
  have h5 : 0 < G.Φ q X * G.wv N q X := mul_pos h3 h4
  have h6 : G.Φ q X * G.wv N q X ≤ C * C ^ r := mul_le_mul (hG.Φ_le q X) (hG.wv_le q X) h4.le hC.le
  have h7 : C⁻¹ ≤ G.Φ q X * G.wv N q X :=
    (hG.Φ_ge q X).trans (le_mul_of_one_le_right h3.le (hG.one_le_wv q X))
  have h8 : (G.Φ q X * G.wv N q X)⁻¹ ≤ C := inv_le_of_inv_le₀ hC h7
  rw [abs_le]
  constructor
  · have h9 := Real.log_le_sub_one_of_pos (inv_pos.2 h5)
    rw [Real.log_inv] at h9
    nlinarith
  · have h9 := Real.log_le_sub_one_of_pos h5
    linarith

/-- The constant in the hypotheses of the random greedy theorem. -/
def gC (C : ℝ) (r : ℕ) : ℝ := (r : ℝ) ^ 2 * (C * C ^ r) + (1 + 2 * C) * C

theorem R_pos' : (0 : ℝ) < Fintype.card Q := by
  have h1 := hG.card_row
  have h2 := hG.m_pos
  by_contra h
  have h3 : (Fintype.card Q : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
  rw [h3, mul_zero] at h1
  linarith

theorem target_nonneg (κ : Bool) (k : Fin N) (t : Ty) : 0 ≤ G.target N κ k t := by
  refine Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · refine mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun t _ => mul_nonneg ?_ (ac_mem p t).1)) ?_
    · rw [prAt]
      split_ifs
      · exact hG.pr_nonneg _ _
      · exact zero_le_one
      · exact le_rfl
    · exact uE_nonneg hG.one_le_m fun X => mul_nonneg (hG.Φ_pos q X).le (by split_ifs <;> norm_num)
  · exact le_rfl

/-- The weight of the options that use two given integers. -/
theorem pair_inr_le (ω : Fin N → Ty) {u v : Bool × Fin N} (huv : u ≠ v) :
    ∑ e, (if vi u ∈ (G.gm ω).vs e ∧ vi v ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) ≤
      (r : ℝ) ^ 2 * (C * C ^ r) * (m : ℝ)⁻¹ := by
  have hC := hG.C_pos
  have h1 : ∀ e : G.Opt ω, (if vi u ∈ (G.gm ω).vs e ∧ vi v ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) ≤
      (G.gm ω).b e * ∑ p ∈ G.forms e.1.1, ∑ p' ∈ (G.forms e.1.1).erase p,
        if pv p e.1.2 = u.2 ∧ pv p' e.1.2 = v.2 then (1 : ℝ) else 0 := by
    intro e
    have hb : 0 ≤ (G.gm ω).b e := mul_nonneg (by positivity) (mul_nonneg (hG.Φ_pos _ _).le (hG.wv_pos _ _).le)
    have h0 : ∀ p p' : Finset I × ℕ, (0 : ℝ) ≤ if pv p e.1.2 = u.2 ∧ pv p' e.1.2 = v.2 then (1 : ℝ) else 0 :=
      fun _ _ => by split_ifs <;> norm_num
    simp only [mem_vs]
    split_ifs with h
    · obtain ⟨⟨p, hp, h2, h3⟩, p', hp', h4, h5⟩ := h
      refine le_mul_of_one_le_right hb ?_
      have h6 : p' ≠ p := fun h => huv (Prod.ext (h2.symm.trans (h ▸ h4)) (Fin.ext (h3.symm.trans (h ▸ h5))))
      refine le_trans ?_ (Finset.single_le_sum (f := fun p => ∑ p' ∈ (G.forms e.1.1).erase p,
        if pv p e.1.2 = u.2 ∧ pv p' e.1.2 = v.2 then (1 : ℝ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => h0 _ _) hp)
      refine le_trans ?_ (Finset.single_le_sum (f := fun p' =>
        if pv p e.1.2 = u.2 ∧ pv p' e.1.2 = v.2 then (1 : ℝ) else 0) (fun _ _ => h0 _ _)
          (Finset.mem_erase.2 ⟨h6, hp'⟩))
      exact le_of_eq (ite_eq_left ⟨h3, h5⟩).symm
    · exact mul_nonneg hb (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h0 _ _)
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [hG.sum_opt ω fun q X => ∑ p ∈ G.forms q, ∑ p' ∈ (G.forms q).erase p,
    if pv p X = u.2 ∧ pv p' X = v.2 then (1 : ℝ) else 0]
  have h2 : ∀ q, uE (fun X => G.Φ q X * G.Wt N q X ω * ∑ p ∈ G.forms q, ∑ p' ∈ (G.forms q).erase p,
      if pv p X = u.2 ∧ pv p' X = v.2 then (1 : ℝ) else 0) ≤
      ∑ p ∈ G.forms q, r * (C * C ^ r * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹)) := by
    intro q
    refine le_trans (uE_mono hG.one_le_m (g := fun X => ∑ p ∈ G.forms q, ∑ p' ∈ (G.forms q).erase p,
      C * C ^ r * if pv p X = u.2 ∧ pv p' X = v.2 then (1 : ℝ) else 0) fun X => ?_) ?_
    · simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (hG.Φ_Wt_mem q X ω).2
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · rw [uE_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [uE_sum]
      calc _ ≤ ∑ p' ∈ (G.forms q).erase p, C * C ^ r * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun p' hp' => ?_
            rw [uE_mul_left]
            exact mul_le_mul_of_nonneg_left (hG.uE_forms_pair_le hp (Finset.mem_of_mem_erase hp')
              (Finset.ne_of_mem_erase hp').symm _ _) (by positivity)
        _ = ((G.forms q).erase p).card * (C * C ^ r * ((m : ℝ)⁻¹ * (m : ℝ)⁻¹)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_erase_le).trans (hG.card_forms q)
  refine (Finset.sum_le_sum fun q _ => h2 q).trans ?_
  refine (hG.sum_forms_le (c := r * (C * C ^ r) * (m : ℝ)⁻¹) (by positivity)
    fun q p _ => le_of_eq (by ring)).trans (le_of_eq (by ring))

/-- The weight of the options in a given row that use a given integer. -/
theorem pair_inl_le (ω : Fin N → Ty) (q : Q) (v : Bool × Fin N) :
    ∑ e, (if vr q ∈ (G.gm ω).vs e ∧ vi v ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) ≤
      r * (C * C ^ r) * (m : ℝ)⁻¹ := by
  have hC := hG.C_pos
  have h1 : ∀ e : G.Opt ω, (if vr q ∈ (G.gm ω).vs e ∧ vi v ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) ≤
      (G.gm ω).b e * if q = e.1.1 then ∑ p ∈ G.forms e.1.1, if pv p e.1.2 = v.2 then (1 : ℝ) else 0 else 0 := by
    intro e
    have hb : 0 ≤ (G.gm ω).b e := mul_nonneg (by positivity) (mul_nonneg (hG.Φ_pos _ _).le (hG.wv_pos _ _).le)
    have h0 : ∀ p : Finset I × ℕ, (0 : ℝ) ≤ if pv p e.1.2 = v.2 then (1 : ℝ) else 0 :=
      fun _ => by split_ifs <;> norm_num
    simp only [mem_vs]
    split_ifs with h h2 h2
    · obtain ⟨-, p, hp, h4, h5⟩ := h
      refine le_mul_of_one_le_right hb ?_
      refine le_trans ?_ (Finset.single_le_sum (fun p _ => h0 p) hp)
      exact le_of_eq (ite_eq_left h5).symm
    · exact absurd h.1 h2
    · exact mul_nonneg hb (Finset.sum_nonneg fun _ _ => h0 _)
    · rw [mul_zero]
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [hG.sum_opt ω fun q' X => if q = q' then ∑ p ∈ G.forms q', if pv p X = v.2 then (1 : ℝ) else 0 else 0,
    Finset.sum_eq_single q]
  · simp only [if_pos, Finset.mul_sum]
    rw [uE_sum]
    calc _ ≤ ∑ p ∈ G.forms q, C * C ^ r * (m : ℝ)⁻¹ := Finset.sum_le_sum fun p hp => hG.uE_Wt_form_le hp _ ω
      _ = (G.forms q).card * (C * C ^ r * (m : ℝ)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ r * (C * C ^ r * (m : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hG.card_forms q
      _ = _ := by ring
  · intro q' _ hq
    simp [Ne.symm hq, uE, pE]
  · simp

/-- The options satisfy the hypotheses of the random greedy theorem. -/
theorem gm_ok (ω : Fin N → Ty) : (G.gm ω).Ok (gC C r) (r + 1) := by
  have hC := hG.C_pos
  have hC1 := hG.one_le_C
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hG.one_le_r
  have hK : 1 ≤ C * C ^ r := by nlinarith [one_le_pow₀ hC1 (n := r)]
  have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hrK : r * (C * C ^ r) ≤ (r : ℝ) ^ 2 * (C * C ^ r) := mul_le_mul_of_nonneg_right hr2 (by linarith)
  have hK2 : C * C ^ r ≤ (r : ℝ) ^ 2 * (C * C ^ r) := by nlinarith
  have hpos : 0 < (1 + 2 * C) * C := by positivity
  have hm := hG.m_pos
  have hRm : (m : ℝ)⁻¹ ≤ (Fintype.card Q : ℝ)⁻¹ := inv_anti₀ hG.R_pos' hG.card_Q
  have hbig : ∀ x : ℝ, x ≤ (r : ℝ) ^ 2 * (C * C ^ r) → 0 ≤ x → x * (m : ℝ)⁻¹ ≤ gC C r / (G.gm ω).R := by
    intro x hx hx0
    rw [gm_R, div_eq_mul_inv]
    refine mul_le_mul ?_ hRm (by positivity) ?_ <;> rw [gC] <;> nlinarith
  have hbp : ∀ e, 0 < (G.gm ω).b e := fun e => mul_pos (by positivity) (mul_pos (hG.Φ_pos _ _) (hG.wv_pos _ _))
  refine
    { one_le_C := by rw [gC]; linarith
      one_le_r := by omega
      rows_pos := ?_
      b_pos := hbp
      β_pos := fun e => by change 0 < (m : ℝ)⁻¹ ^ m; positivity
      log_le := fun e => ?_
      d_nonneg := ?_
      d_le := ?_
      d_row := ?_
      row := fun e => ?_
      card_vs := fun e => ?_
      degree := ?_
      pair := ?_
      card_V := ?_ }
  · have h1 := gm_R (G := G) ω
    rw [GreedyModel.R] at h1
    have h2 := hG.R_pos'
    rw [← h1] at h2
    exact_mod_cast h2
  · have h1 : (G.gm ω).β e / (G.gm ω).b e = (G.Φ e.1.1 e.1.2 * G.wv N e.1.1 e.1.2)⁻¹ := by
      have h2 : (m : ℝ)⁻¹ ^ m ≠ 0 := by positivity
      change (m : ℝ)⁻¹ ^ m / ((m : ℝ)⁻¹ ^ m * _) = _
      rw [div_mul_eq_div_div, div_self h2, one_div]
    rw [h1, Real.log_inv, abs_neg]
    refine (hG.abs_log_le _ _).trans ?_
    rw [gC]
    linarith
  · rintro (q | ⟨κ, k⟩)
    · exact zero_le_one
    · exact hG.target_nonneg κ k _
  · rintro (q | ⟨κ, k⟩)
    · exact le_rfl
    · exact hG.target_le κ k _
  · intro v hv
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
    rfl
  · rw [Finset.card_eq_one]
    refine ⟨vr e.1.1, ?_⟩
    ext v
    rw [Finset.mem_inter, mem_vs, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h2
      exact congrArg _ h1
    · rintro rfl
      exact ⟨rfl, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · have h1 : (G.gm ω).vs e ⊆ insert (vr e.1.1) ((G.forms e.1.1).attach.image fun p =>
        vi (G.lab p.1, ⟨pv p.1 e.1.2, hG.lt_N _ p.1 p.2 _⟩)) := by
      intro v hv
      rw [mem_vs] at hv
      rcases v with q | ⟨κ, k⟩
      · exact Finset.mem_insert.2 (Or.inl (congrArg _ hv))
      · obtain ⟨p, hp, h2, h3⟩ := hv
        refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨p, hp⟩, Finset.mem_attach _ _, ?_⟩)
        exact congrArg _ (Prod.ext h2 (Fin.ext h3))
    refine (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans ?_)
    have h2 := (Finset.card_image_le (s := (G.forms e.1.1).attach) (f := fun p =>
      (vi (G.lab p.1, ⟨pv p.1 e.1.2, hG.lt_N _ p.1 p.2 _⟩) : Vx Q N)))
    rw [Finset.card_attach] at h2
    have := hG.card_forms e.1.1
    omega
  · rintro (q | ⟨κ, k⟩)
    · refine (hG.deg_inl ω q).le.trans ?_
      refine le_trans (uE_mono hG.one_le_m (g := fun _ => C * C ^ r) fun X => ?_) ?_
      · rw [mul_one]
        exact (hG.Φ_Wt_mem q X ω).2
      · rw [uE_const hG.one_le_m, gC]
        linarith
    · refine (hG.deg_inr ω κ k).le.trans ((hG.dg_le κ k ω).trans ?_)
      rw [gC]
      linarith
  · rintro (q | u) (q' | v) huv
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun e _ => ite_eq_right ?_)) ?_
      · rintro ⟨h1, h2⟩
        exact huv (congrArg _ ((show q = e.1.1 from (mem_vs _ _).1 h1).trans
          (show q' = e.1.1 from (mem_vs _ _).1 h2).symm))
      · rw [gm_R]
        have := hG.R_pos'
        rw [gC]
        positivity
    · exact (hG.pair_inl_le ω q v).trans (hbig _ hrK (by positivity))
    · refine le_trans (le_of_eq ?_) ((hG.pair_inl_le ω q' u).trans (hbig _ hrK (by positivity)))
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨h1.2, h1.1⟩ h2
      · exact absurd ⟨h2.2, h2.1⟩ h1
      · rfl
    · exact (hG.pair_inr_le ω fun h => huv (congrArg _ h)).trans (hbig _ le_rfl (by positivity))
  · rw [gm_R, card_Vx]
    push_cast
    have h1 := hG.card_Q
    have h2 := hG.N_le
    have h3 := hG.card_row
    have h4 : (1 + 2 * C) * (m : ℝ) ≤ (1 + 2 * C) * (C * Fintype.card Q) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 0 ≤ (r : ℝ) ^ 2 * (C * C ^ r) * Fintype.card Q := by positivity
    rw [gC]
    linarith

end Ok

end TModel

end AntimagicTrees
