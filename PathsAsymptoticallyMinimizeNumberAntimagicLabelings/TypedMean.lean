/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedModel

/-!
# Means and bounded differences

The statistics of the typed options in the random types: their means, and how much they change when the type of
one integer changes. This is the first half of Lemmas 5.1 and 5.2 of the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

section generic

variable {I : Type*} [Fintype I] {m N : ℕ}

theorem pE_uE_comm {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (p : ι → κ → ℝ) (F : (I → Fin m) → (ι → κ) → ℝ) :
    pE p (fun ω => uE fun X => F X ω) = uE fun X => pE p (F X) := by
  simp only [uE, pE, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun ω _ => by ring

theorem abs_uE_le (hm : 1 ≤ m) {f g : (I → Fin m) → ℝ} (h : ∀ X, |f X| ≤ g X) : |uE f| ≤ uE g := by
  rw [abs_le]
  constructor
  · have h1 := uE_mono hm (f := fun X => (-1) * g X) (g := f) fun X => by linarith [(abs_le.1 (h X)).1]
    rw [uE_mul_left] at h1
    linarith
  · exact uE_mono hm fun X => (abs_le.1 (h X)).2

/-- The mean over the labels of a function `Ψ` with the weight for the types of the shifted forms in `P`. -/
def gs (P : Finset (Finset I × ℕ)) (h : (I → Fin m) → Finset I × ℕ → Ty → ℝ) (Ψ : (I → Fin m) → ℝ)
    (ω : Fin N → Ty) : ℝ :=
  uE fun X => Ψ X * if Set.InjOn (fun p => pv p X) P then pW P (h X) X ω else 0

theorem gs_bddDiff (hm : 1 ≤ m) {P : Finset (Finset I × ℕ)} (hP : ∀ p ∈ P, p.1.Nonempty)
    {h : (I → Fin m) → Finset I × ℕ → Ty → ℝ} {Ψ : (I → Fin m) → ℝ} {C C₁ : ℝ} {r : ℕ} (hC : 1 ≤ C)
    (h0 : ∀ X, ∀ p ∈ P, ∀ t, 0 ≤ h X p t) (h1 : ∀ X, ∀ p ∈ P, ∀ t, h X p t ≤ C) (hr : P.card ≤ r)
    (hΨ : ∀ X, |Ψ X| ≤ C₁) : BddDiff (gs (N := N) P h Ψ) (C₁ * C ^ r * r / m) := by
  intro ω i t
  have hC0 : 0 < C := by linarith
  rw [gs, gs, ← uE_sub]
  have h2 : ∀ X : I → Fin m, |Ψ X * (if Set.InjOn (fun p => pv p X) P then pW P (h X) X (Function.update ω i t) else 0) -
      Ψ X * (if Set.InjOn (fun p => pv p X) P then pW P (h X) X ω else 0)| ≤
      C₁ * C ^ r * ∑ p ∈ P, if pv p X = i then 1 else 0 := by
    intro X
    have h3 : (0 : ℝ) ≤ ∑ p ∈ P, if pv p X = i then 1 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul (hΨ X) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hΨ X))
    split_ifs
    · exact abs_pW_update_le (h0 X) hC (h1 X) hr X ω i t
    · rw [sub_self, abs_zero]
      positivity
  refine (abs_uE_le hm h2).trans ?_
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (hΨ fun _ => ⟨0, hm⟩)
  rw [uE_mul_left, uE_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ _p ∈ P, (m : ℝ)⁻¹ := Finset.sum_le_sum fun p hp => uE_pv_le hm (hP p hp) i
    _ = P.card * (m : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ r * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
    _ = r / m := by rw [div_eq_mul_inv]

theorem pE_gs {pr : ℕ → Ty → ℝ} (hpr : ∀ k, ∑ t, pr k t = 1) (P : Finset (Finset I × ℕ))
    (h : (I → Fin m) → Finset I × ℕ → Ty → ℝ) (Ψ : (I → Fin m) → ℝ) :
    pE (fun i : Fin N => pr i) (gs P h Ψ) = uE fun X => Ψ X *
      if Set.InjOn (fun p => pv p X) P then ∏ p ∈ P, ∑ t, prAt N pr (pv p X) t * h X p t else 0 := by
  unfold gs
  rw [pE_uE_comm]
  congr 1
  funext X
  rw [pE_mul_left]
  congr 1
  split_ifs with hX
  · exact pE_pW hpr P (h X) X hX
  · simp [pE]

end generic

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] {m N : ℕ} {G : TModel I Q Dn J m}

/-- The mean of a function `g` over the options of a row. -/
def rs (G : TModel I Q Dn J m) (N : ℕ) (q : Q) (g : (I → Fin m) → ℝ) (ω : Fin N → Ty) : ℝ :=
  uE fun X => G.Φ q X * g X * G.Wt N q X ω

/-- The weight of the options in the row of the donor `g` that pass the test `j`. -/
def ts (G : TModel I Q Dn J m) (N : ℕ) (j : J) (g : Dn) (ω : Fin N → Ty) : ℝ :=
  uE fun X => G.Φ (G.dq g) X * G.Wt N (G.dq g) X ω * if G.Pass ω j g X then 1 else 0

namespace Ok

variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

omit hG in
theorem rs_eq (q : Q) (g : (I → Fin m) → ℝ) :
    G.rs N q g = gs (G.forms q) (G.hW N) fun X => G.Φ q X * g X := by
  funext ω
  rw [rs, gs]
  congr 1
  funext X
  rw [Wt]
  congr

theorem abs_Φ_mul_le {q : Q} {g : (I → Fin m) → ℝ} {C₁ : ℝ} (hg : ∀ X, |g X| ≤ C₁) (X : I → Fin m) :
    |G.Φ q X * g X| ≤ C * C₁ := by
  rw [abs_mul, abs_of_pos (hG.Φ_pos q X)]
  exact mul_le_mul (hG.Φ_le q X) (hg X) (abs_nonneg _) hG.C_pos.le

theorem rs_bddDiff (q : Q) {g : (I → Fin m) → ℝ} {C₁ : ℝ} (hg : ∀ X, |g X| ≤ C₁) :
    BddDiff (G.rs N q g) (C * C₁ * C ^ r * r / m) := by
  rw [rs_eq]
  exact gs_bddDiff hG.one_le_m (hG.forms_ne q) hG.one_le_C (fun X p hp t => (hG.hW_mem X p hp t).1)
    (fun X p hp t => (hG.hW_mem X p hp t).2) (hG.card_forms q) (hG.abs_Φ_mul_le hg)

omit hG in
theorem indicator_eq (q : Q) (X : I → Fin m) :
    (if G.Inj q X then (1 : ℝ) else 0) = 1 - if Set.InjOn (fun p => pv p X) (G.forms q) then (0 : ℝ) else 1 := by
  rw [Inj]
  split_ifs <;> norm_num

/-- The values of the forms of a row are different except with probability at most `r² / m`. -/
theorem uE_not_inj_le (q : Q) : uE (fun X : I → Fin m => 1 - if G.Inj q X then (1 : ℝ) else 0) ≤
    (r : ℝ) ^ 2 * (m : ℝ)⁻¹ := by
  refine le_trans (le_of_eq ?_) ((uE_not_injOn_le hG.one_le_m (G.forms q)).trans ?_)
  · congr 1
    funext X
    rw [indicator_eq]
    ring
  · have h1 : ((G.forms q).card : ℝ) ≤ r := by exact_mod_cast hG.card_forms q
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)

theorem abs_pE_rs_sub_le (q : Q) {g : (I → Fin m) → ℝ} {C₁ : ℝ} (hg : ∀ X, |g X| ≤ C₁) :
    |pE (fun i : Fin N => G.pr i) (G.rs N q g) - uE (fun X => G.Φ q X * g X)| ≤ C * C₁ * (r : ℝ) ^ 2 / m := by
  have h1 : pE (fun i : Fin N => G.pr i) (G.rs N q g) =
      uE fun X => G.Φ q X * g X * if G.Inj q X then 1 else 0 := by
    unfold rs
    rw [pE_uE_comm]
    congr 1
    funext X
    rw [pE_mul_left]
    congr 1
    split_ifs with hX
    · exact hG.pE_Wt q X hX
    · have h2 : G.Wt N q X = fun _ => 0 := funext fun ω => ite_eq_right hX
      rw [h2]
      simp [pE]
  rw [h1, ← uE_sub]
  refine (abs_uE_le hG.one_le_m (g := fun X => C * C₁ * (1 - if G.Inj q X then (1 : ℝ) else 0)) fun X => ?_).trans ?_
  · have h2 := hG.abs_Φ_mul_le hg X (q := q)
    split_ifs
    · simp
    · rw [mul_zero, zero_sub, abs_neg, sub_zero, mul_one]
      exact h2
  · have h3 : 0 ≤ C * C₁ := (abs_nonneg _).trans (hG.abs_Φ_mul_le hg (q := q) fun _ => ⟨0, hG.one_le_m⟩)
    rw [uE_mul_left, mul_div_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hG.uE_not_inj_le q) h3

/-- The factor of a form in a test. -/
def hT (G : TModel I Q Dn J m) (N : ℕ) (g : Dn) (X : I → Fin m) (p : Finset I × ℕ) (t : Ty) : ℝ :=
  if p ∈ G.forms (G.dq g) then (if G.acc' g p t then 1 else 0) * (G.pi N p (pv p X))⁻¹
  else if t = Ty.H then 1 else 0

theorem hT_mem (g : Dn) (X : I → Fin m) (p : Finset I × ℕ) (t : Ty) :
    0 ≤ hT G N g X p t ∧ hT G N g X p t ≤ C := by
  have hC := hG.one_le_C
  rw [hT]
  split_ifs with h1 h2 h3
  · rw [one_mul]
    exact ⟨(hG.pi_inv_mem h1 X).1.le, (hG.pi_inv_mem h1 X).2⟩
  · rw [zero_mul]
    exact ⟨le_rfl, by linarith⟩
  · exact ⟨zero_le_one, hC⟩
  · exact ⟨le_rfl, by linarith⟩

theorem ts_eq (j : J) (g : Dn) :
    G.ts N j g = gs (G.forms (G.dq g) ∪ G.ext j g) (hT G N g) (G.Φ (G.dq g)) := by
  funext ω
  rw [ts, gs]
  congr 1
  funext X
  rw [mul_assoc]
  congr 1
  by_cases h1 : Set.InjOn (fun p => pv p X) (G.forms (G.dq g) ∪ G.ext j g : Finset _)
  · rw [ite_eq_left h1, pW, Finset.prod_union (hG.ext_disj j g)]
    have h2 : G.Inj (G.dq g) X := h1.mono (by simp)
    have h3 : ∀ p ∈ G.forms (G.dq g), hT G N g X p (tyAt ω (pv p X)) =
        (if G.acc' g p (tyAt ω (pv p X)) then 1 else 0) * (G.pi N p (pv p X))⁻¹ := fun p hp => ite_eq_left hp
    have h4 : ∀ p ∈ G.ext j g, hT G N g X p (tyAt ω (pv p X)) = if tyAt ω (pv p X) = Ty.H then 1 else 0 :=
      fun p hp => ite_eq_right fun h => Finset.disjoint_left.1 (hG.ext_disj j g) h hp
    rw [Finset.prod_congr rfl h3, Finset.prod_congr rfl h4, Finset.prod_mul_distrib]
    by_cases h5 : ∀ p ∈ G.forms (G.dq g), G.acc' g p (tyAt ω (pv p X))
    · by_cases h6 : ∀ p ∈ G.ext j g, tyAt ω (pv p X) = Ty.H
      · rw [ite_eq_left (show G.Pass ω j g X from ⟨h1, h5, h6⟩), mul_one, Wt_eq,
          ite_eq_left (show G.Vld ω (G.dq g) X from ⟨h2, fun p hp => hG.acc_of g p _ (h5 p hp)⟩),
          Finset.prod_congr rfl fun p hp => ite_eq_left (h5 p hp),
          Finset.prod_congr rfl fun p hp => ite_eq_left (h6 p hp), Finset.prod_const_one, Finset.prod_const_one,
          one_mul, mul_one, wv]
      · rw [ite_eq_right fun h => h6 h.2.2, mul_zero]
        push Not at h6
        obtain ⟨p, hp, h7⟩ := h6
        rw [Finset.prod_eq_zero (i := p) (s := G.ext j g) hp (ite_eq_right h7), mul_zero]
    · rw [ite_eq_right fun h => h5 h.2.1, mul_zero]
      push Not at h5
      obtain ⟨p, hp, h7⟩ := h5
      rw [Finset.prod_eq_zero (i := p) (s := G.forms (G.dq g)) hp (ite_eq_right h7), zero_mul, zero_mul]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1, mul_zero]

theorem ext_card_le (j : J) (g : Dn) : (G.forms (G.dq g) ∪ G.ext j g).card ≤ 2 * r :=
  (Finset.card_union_le _ _).trans (by have := hG.card_forms (G.dq g); have := hG.card_ext j g; omega)

theorem ts_bddDiff (j : J) (g : Dn) : BddDiff (G.ts N j g) (C * C ^ (2 * r) * (2 * r : ℕ) / m) := by
  rw [hG.ts_eq]
  refine gs_bddDiff hG.one_le_m (fun p hp => ?_) hG.one_le_C (fun X p _ t => (hG.hT_mem g X p t).1)
    (fun X p _ t => (hG.hT_mem g X p t).2) (hG.ext_card_le j g) fun X => ?_
  · rcases Finset.mem_union.1 hp with h | h
    · exact hG.forms_ne _ p h
    · exact hG.ext_ne j g p h
  · rw [abs_of_pos (hG.Φ_pos _ X)]
    exact hG.Φ_le _ X

/-- A lower bound for the mean weight of the options that pass a test at the donor `g`. -/
theorem le_pE_ts (j : J) (g : Dn) :
    θ - θ * C * ((2 * r : ℕ) : ℝ) ^ 2 / m ≤ pE (fun i : Fin N => G.pr i) (G.ts N j g) := by
  rw [hG.ts_eq, pE_gs hG.pr_sum]
  have h1 : ∀ X : I → Fin m, G.Φ (G.dq g) X * θ - θ * C *
      (if Set.InjOn (fun p => pv p X) (G.forms (G.dq g) ∪ G.ext j g : Finset _) then (0 : ℝ) else 1) ≤
      G.Φ (G.dq g) X * if Set.InjOn (fun p => pv p X) (G.forms (G.dq g) ∪ G.ext j g : Finset _) then
        ∏ p ∈ G.forms (G.dq g) ∪ G.ext j g, ∑ t, prAt N G.pr (pv p X) t * hT G N g X p t else 0 := by
    intro X
    split_ifs with h2
    · rw [mul_zero, sub_zero]
      refine mul_le_mul_of_nonneg_left ((hG.pass_mean j g X).trans (le_of_eq ?_)) (hG.Φ_pos _ X).le
      rw [Finset.prod_union (hG.ext_disj j g)]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hT, ite_eq_left hp, mul_assoc]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have h3 : ∀ t, hT G N g X p t = if t = Ty.H then 1 else 0 := fun t =>
          ite_eq_right fun h => Finset.disjoint_left.1 (hG.ext_disj j g) h hp
        simp [h3]
    · have h3 := mul_le_mul_of_nonneg_left (hG.Φ_le (G.dq g) X) hG.θ_pos.le
      linarith
  refine le_trans ?_ (uE_mono hG.one_le_m h1)
  have h2 := uE_not_injOn_le (I := I) hG.one_le_m (G.forms (G.dq g) ∪ G.ext j g)
  have h3 : (((G.forms (G.dq g) ∪ G.ext j g).card : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
    exact_mod_cast hG.ext_card_le j g
  have h4 : uE (fun X : I → Fin m => if Set.InjOn (fun p => pv p X) (G.forms (G.dq g) ∪ G.ext j g : Finset _) then
      (0 : ℝ) else 1) ≤ ((2 * r : ℕ) : ℝ) ^ 2 * (m : ℝ)⁻¹ :=
    h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) (by positivity))
  rw [uE_sub, uE_mul_left, show (fun X => G.Φ (G.dq g) X * θ) = fun X => θ * G.Φ (G.dq g) X from
    funext fun X => mul_comm _ _, uE_mul_left, hG.Φ_one, mul_one, mul_div_assoc, div_eq_mul_inv]
  have h5 : 0 ≤ θ * C := mul_nonneg hG.θ_pos.le hG.C_pos.le
  linarith [mul_le_mul_of_nonneg_left h4 h5]

end Ok

end TModel

end AntimagicTrees
