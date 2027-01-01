/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedConc
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedCount
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyMain

/-!
# Families of options for good types

This file prepares the use of the random greedy theorem for good types. In `TypedFam.lean` that theorem gives
`exists_fam`, a lower bound for the number of families of `L` disjoint options whose test sum is at least
`θ |Dn| - eC C r * η * m` for every test. Its hypotheses are `G.Ok N C θ r`, `1 ≤ C`, `0 < η ≤ 1 / 2`, `θ ≤ 1`, at most
`m ^ n₀` tests, `(1 - η) |Q| - 1 ≤ L ≤ (1 - η) |Q|`, and that `m` is large and all statistics of the types are close to
their means, both in terms of `C`, `r`, `n₀` and `η`. The quantities `ent`, `logU` and `costE` are the three terms of
the exponent (6.1) of the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

theorem pE_coord {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ι → κ → ℝ} (hp : IsProb p) (i : ι)
    (f : κ → ℝ) : pE p (fun ω => f (ω i)) = ∑ t, p i t * f t := by
  rw [← pE_avg hp i, ← pE_const hp (∑ t, p i t * f t)]
  congr 1
  funext ω
  simp [avg]

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] [Fintype J] {m N : ℕ} {G : TModel I Q Dn J m}

/-- The entropy term `∑ E (Φ log Φ)`. -/
def ent (G : TModel I Q Dn J m) : ℝ := ∑ q, uE fun X => G.Φ q X * Real.log (G.Φ q X)

/-- The term `∑ E (Φ log π)` of the types of the sums. -/
def logU (G : TModel I Q Dn J m) (N : ℕ) : ℝ :=
  ∑ q, ∑ p ∈ (G.forms q).filter (fun p => G.lab p = false), uE fun X => G.Φ q X * Real.log (G.pi N p (pv p X))

/-- The mean cost `∑ E D(target)` of the sums. -/
def costE (G : TModel I Q Dn J m) (N : ℕ) : ℝ :=
  ∑ k : Fin N, ∑ t, G.pr k t * D (G.target N false k t)

theorem sum_Vx (f : Vx Q N → ℝ) : ∑ v, f v = ∑ q, f (vr q) + ∑ κ : Bool, ∑ k : Fin N, f (vi (κ, k)) := by
  have h : ∀ g : Q ⊕ Bool × Fin N → ℝ, ∑ v, g v =
      ∑ q, g (Sum.inl q) + ∑ κ : Bool, ∑ k : Fin N, g (Sum.inr (κ, k)) := fun g => by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact h f

namespace Ok

variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

/-- Integers outside `1, ..., m` are not labels. -/
theorem target_true_eq_zero {k : ℕ} (hk : ¬ (1 ≤ k ∧ k ≤ m)) (t : Ty) : G.target N true k t = 0 := by
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p hp => ?_
  split_ifs with h
  · obtain ⟨c, rfl⟩ := (hG.lab_iff q p hp).1 h.1
    have h1 : (fun X : I → Fin m => G.Φ q X * if pv (({c}, 0) : Finset I × ℕ) X = k then (1 : ℝ) else 0) = fun _ => 0 := by
      funext X
      rw [ite_eq_right, mul_zero]
      simp only [pv, val, Finset.sum_singleton, add_zero]
      have := (X c).2
      omega
    rw [h1]
    simp [uE, pE]
  · rfl

theorem sum_D_target_true_le (ω : Fin N → Ty) : ∑ k : Fin N, D (G.target N true k (ω k)) ≤ m := by
  have h1 : ∀ k : Fin N, D (G.target N true k (ω k)) ≤ if (k : ℕ) ∈ Finset.Icc 1 m then 1 else 0 := by
    intro k
    split_ifs with h
    · exact D_le_one (hG.target_nonneg true k _) (hG.target_le true k _)
    · rw [hG.target_true_eq_zero (fun h' => h (Finset.mem_Icc.2 h')), D_zero]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ∈ Finset.Icc 1 m then (1 : ℝ) else 0) N, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ((Finset.range N).filter fun k => k ∈ Finset.Icc 1 m).card ≤ (Finset.Icc 1 m).card :=
    Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2
  rw [Nat.card_Icc] at h2
  exact_mod_cast h2

theorem pE_cost : pE (fun i : Fin N => G.pr i) (G.cost N) = (m : ℝ)⁻¹ * G.costE N := by
  unfold cost costE
  rw [pE_mul_left, pE_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => pE_coord hG.isProb k fun t => D (G.target N false k t)

/-- The sum of `D` over the targets. -/
theorem sum_D_le {s : ℝ} {ω : Fin N → Ty} (h : |G.cost N ω - pE (fun i : Fin N => G.pr i) (G.cost N)| ≤ s) :
    ∑ v, D ((G.gm ω).d v) ≤ Fintype.card Q + m + G.costE N + s * m := by
  have hm := hG.m_pos
  rw [sum_Vx, Fintype.sum_bool]
  have h1 : ∑ q : Q, D ((G.gm ω).d (vr q)) = Fintype.card Q := by
    have h2 : ∀ q : Q, D ((G.gm ω).d (vr q)) = 1 := fun q => D_one
    rw [Finset.sum_congr rfl fun q _ => h2 q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h2 : ∑ k : Fin N, D ((G.gm ω).d (vi (true, k))) ≤ m := hG.sum_D_target_true_le ω
  have h3 : ∑ k : Fin N, D ((G.gm ω).d (vi (false, k))) = m * G.cost N ω := by
    rw [cost, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
    rfl
  rw [hG.pE_cost] at h
  have h4 := mul_le_mul_of_nonneg_left (abs_le.1 h).2 hm.le
  have h5 : (m : ℝ) * (G.cost N ω - (m : ℝ)⁻¹ * G.costE N) = m * G.cost N ω - G.costE N := by field_simp
  rw [h1, h3]
  linarith

/-- An upper bound for the sum of the squared deviations of the degrees from their targets. -/
theorem sum_sq_le {s : ℝ} (hs : 0 ≤ s) (hsm : C * (r : ℝ) ^ 2 / m ≤ s) {ω : Fin N → Ty}
    (h1 : ∀ q, |G.rs N q (fun _ => 1) ω - pE (fun i : Fin N => G.pr i) (G.rs N q fun _ => 1)| ≤ s)
    (h2 : ∀ κ k t, |G.dgt N κ k t ω - pE (fun i : Fin N => G.pr i) (G.dgt N κ k t)| ≤ s) :
    ∑ v, (∑ e, (if v ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) - (G.gm ω).d v) ^ 2 ≤
      (4 + 4 * C) * s ^ 2 * m + 4 * (C ^ 2 * (r * C * (r * (C * r ^ 2)))) := by
  have hC := hG.C_pos
  rw [sum_Vx]
  have h3 : ∀ q, (∑ e, (if vr q ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) - (G.gm ω).d (vr q)) ^ 2 ≤ 4 * s ^ 2 := by
    intro q
    rw [hG.deg_inl]
    change (G.rs N q (fun _ => 1) ω - 1) ^ 2 ≤ _
    have h4 := hG.abs_pE_rs_sub_le q (g := fun _ => 1) (C₁ := 1) fun X => by rw [abs_one]
    simp only [mul_one] at h4
    rw [show uE (fun X => G.Φ q X) = 1 from hG.Φ_one q] at h4
    have h5 := abs_le.1 (h1 q)
    have h6 := abs_le.1 (h4.trans hsm)
    have h7 : (G.rs N q (fun _ => 1) ω - 1) ^ 2 ≤ (2 * s) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  have h4 : ∑ κ : Bool, ∑ k : Fin N, (∑ e, (if vi (κ, k) ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) -
      (G.gm ω).d (vi (κ, k))) ^ 2 ≤ 4 * N * s ^ 2 + 4 * (C ^ 2 * (r * C * (r * (C * r ^ 2)))) := by
    simp only [hG.deg_inr]
    exact hG.sum_sq_dev_le hs h2
  have h5 : ∑ q, (∑ e, (if vr q ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) - (G.gm ω).d (vr q)) ^ 2 ≤
      m * (4 * s ^ 2) := by
    refine (Finset.sum_le_sum fun q _ => h3 q).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hG.card_Q (by positivity)
  have h6 := mul_le_mul_of_nonneg_right hG.N_le (show 0 ≤ 4 * s ^ 2 by positivity)
  linarith

/-- The sum of the logarithms over the options. -/
theorem sum_log_eq (ω : Fin N → Ty) :
    ∑ e, (G.gm ω).b e * Real.log ((G.gm ω).β e / (G.gm ω).b e) = m * G.obj N ω := by
  have hm := hG.m_pos
  have h1 : ∀ e : G.Opt ω, (G.gm ω).b e * Real.log ((G.gm ω).β e / (G.gm ω).b e) =
      (G.gm ω).b e * G.g0 N e.1.1 e.1.2 := by
    intro e
    congr 1
    have h2 : (m : ℝ)⁻¹ ^ m ≠ 0 := by positivity
    change Real.log ((m : ℝ)⁻¹ ^ m / ((m : ℝ)⁻¹ ^ m * _)) = _
    rw [div_mul_eq_div_div, div_self h2, one_div, Real.log_inv, g0]
  rw [Finset.sum_congr rfl fun e _ => h1 e, hG.sum_opt ω (G.g0 N), obj, ← mul_assoc, mul_inv_cancel₀ hm.ne',
    one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [rs]
  congr 1
  funext X
  ring

theorem abs_obj_le (ω : Fin N → Ty) : |(m : ℝ) * G.obj N ω| ≤ m * ((C * C ^ r) * (C * C ^ r)) := by
  have hm := hG.m_pos
  have hC := hG.C_pos
  rw [obj, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ q, |G.rs N q (G.g0 N q) ω| ≤ (C * C ^ r) * (C * C ^ r) := by
    intro q
    refine (abs_uE_le hG.one_le_m (g := fun _ => (C * C ^ r) * (C * C ^ r)) fun X => ?_).trans
      (le_of_eq (uE_const hG.one_le_m _))
    have h2 := hG.Φ_Wt_mem q X ω
    rw [mul_right_comm, abs_mul, abs_of_nonneg h2.1]
    refine mul_le_mul h2.2 ?_ (abs_nonneg _) (by positivity)
    rw [g0, abs_neg]
    exact hG.abs_log_le q X
  refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hG.card_Q (by positivity)

theorem obj_ge {s : ℝ} {ω : Fin N → Ty} (h : |G.obj N ω - pE (fun i : Fin N => G.pr i) (G.obj N)| ≤ s) :
    ∑ q, uE (fun X => G.Φ q X * G.g0 N q X) - C * (C * C ^ r) * (r : ℝ) ^ 2 - s * m ≤ m * G.obj N ω := by
  have hm := hG.m_pos
  have hC := hG.C_pos
  have h1 : pE (fun i : Fin N => G.pr i) (G.obj N) =
      (m : ℝ)⁻¹ * ∑ q, pE (fun i : Fin N => G.pr i) (G.rs N q (G.g0 N q)) := by
    unfold obj
    rw [pE_mul_left, pE_sum]
  have h2 : ∑ q, uE (fun X => G.Φ q X * G.g0 N q X) - C * (C * C ^ r) * (r : ℝ) ^ 2 ≤
      ∑ q, pE (fun i : Fin N => G.pr i) (G.rs N q (G.g0 N q)) := by
    have h3 : ∀ q, uE (fun X => G.Φ q X * G.g0 N q X) - C * (C * C ^ r) * (r : ℝ) ^ 2 / m ≤
        pE (fun i : Fin N => G.pr i) (G.rs N q (G.g0 N q)) := fun q => by
      have h4 := (abs_le.1 (hG.abs_pE_rs_sub_le q (g := G.g0 N q) (C₁ := C * C ^ r) fun X => by
        rw [g0, abs_neg]; exact hG.abs_log_le q X)).1
      linarith
    have h4 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => h3 q
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_right hG.card_Q (show 0 ≤ C * (C * C ^ r) * (r : ℝ) ^ 2 / m by positivity)
    have h6 : (m : ℝ) * (C * (C * C ^ r) * (r : ℝ) ^ 2 / m) = C * (C * C ^ r) * (r : ℝ) ^ 2 := by field_simp
    linarith
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h).1 hm.le
  rw [h1] at h3
  have h4 : (m : ℝ) * (G.obj N ω - (m : ℝ)⁻¹ * ∑ q, pE (fun i : Fin N => G.pr i) (G.rs N q (G.g0 N q))) =
      m * G.obj N ω - ∑ q, pE (fun i : Fin N => G.pr i) (G.rs N q (G.g0 N q)) := by field_simp
  linarith

/-- The sum of a test function over the options. -/
theorem sum_psi_eq (ω : Fin N → Ty) (j : J) : ∑ e, (G.gm ω).b e * G.psi ω j e = m * G.tst N j ω := by
  have hm := hG.m_pos
  have h1 : ∀ e : G.Opt ω, G.psi ω j e = ∑ g, if G.dq g = e.1.1 then (if G.Pass ω j g e.1.2 then (1 : ℝ) else 0)
      else 0 := by
    intro e
    rw [psi, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h2 h3 h4 h5
    · rfl
    · exact absurd h2.2 h4
    · exact absurd h2.1 h3
    · exact absurd ⟨h5, ‹_›⟩ h2
    · rfl
    · rfl
  simp only [h1]
  rw [hG.sum_opt ω fun q X => ∑ g, if G.dq g = q then (if G.Pass ω j g X then (1 : ℝ) else 0) else 0, tst,
    ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have h2 : ∀ q, uE (fun X => G.Φ q X * G.Wt N q X ω *
      ∑ g, if G.dq g = q then (if G.Pass ω j g X then (1 : ℝ) else 0) else 0) =
      ∑ g, if G.dq g = q then G.ts N j g ω else 0 := by
    intro q
    simp only [Finset.mul_sum]
    rw [uE_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · subst h
      rfl
    · simp [uE, pE]
  rw [Finset.sum_congr rfl fun q _ => h2 q, Finset.sum_comm]
  simp

theorem ts_mem (j : J) (g : Dn) (ω : Fin N → Ty) : 0 ≤ G.ts N j g ω ∧ G.ts N j g ω ≤ C * C ^ r := by
  constructor
  · exact uE_nonneg hG.one_le_m fun X => mul_nonneg (hG.Φ_Wt_mem _ X ω).1 (by split_ifs <;> norm_num)
  · refine le_trans (uE_mono hG.one_le_m (g := fun _ => C * C ^ r) fun X => ?_)
      (le_of_eq (uE_const hG.one_le_m _))
    have h1 := hG.Φ_Wt_mem (G.dq g) X ω
    split_ifs
    · rw [mul_one]; exact h1.2
    · rw [mul_zero]; exact h1.1.trans h1.2

theorem tst_mem (j : J) (ω : Fin N → Ty) : 0 ≤ (m : ℝ) * G.tst N j ω ∧ m * G.tst N j ω ≤ m * (C * C ^ r) := by
  have hm := hG.m_pos
  have hC := hG.C_pos
  rw [tst, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  refine ⟨Finset.sum_nonneg fun g _ => (hG.ts_mem j g ω).1, ?_⟩
  refine (Finset.sum_le_sum fun g _ => (hG.ts_mem j g ω).2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hG.card_Dn (by positivity)

theorem tst_ge (hθ : θ ≤ 1) {s : ℝ} {ω : Fin N → Ty} (j : J)
    (h : |G.tst N j ω - pE (fun i : Fin N => G.pr i) (G.tst N j)| ≤ s) :
    θ * Fintype.card Dn - C * ((2 * r : ℕ) : ℝ) ^ 2 - s * m ≤ m * G.tst N j ω := by
  have hm := hG.m_pos
  have hC := hG.C_pos
  have h1 : pE (fun i : Fin N => G.pr i) (G.tst N j) =
      (m : ℝ)⁻¹ * ∑ g, pE (fun i : Fin N => G.pr i) (G.ts N j g) := by
    unfold tst
    rw [pE_mul_left, pE_sum]
  have h2 : θ * Fintype.card Dn - C * ((2 * r : ℕ) : ℝ) ^ 2 ≤ ∑ g, pE (fun i : Fin N => G.pr i) (G.ts N j g) := by
    have h4 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hG.le_pE_ts j g
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_right hG.card_Dn (show 0 ≤ θ * C * ((2 * r : ℕ) : ℝ) ^ 2 / m by
      have := hG.θ_pos; positivity)
    have h6 : (m : ℝ) * (θ * C * ((2 * r : ℕ) : ℝ) ^ 2 / m) = θ * (C * ((2 * r : ℕ) : ℝ) ^ 2) := by field_simp
    have h7 : θ * (C * ((2 * r : ℕ) : ℝ) ^ 2) ≤ C * ((2 * r : ℕ) : ℝ) ^ 2 :=
      mul_le_of_le_one_left (by positivity) hθ
    linarith
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h).1 hm.le
  rw [h1] at h3
  have h4 : (m : ℝ) * (G.tst N j ω - (m : ℝ)⁻¹ * ∑ g, pE (fun i : Fin N => G.pr i) (G.ts N j g)) =
      m * G.tst N j ω - ∑ g, pE (fun i : Fin N => G.pr i) (G.ts N j g) := by field_simp
  linarith

theorem abs_psi_le (ω : Fin N → Ty) (j : J) (e : G.Opt ω) : |G.psi ω j e| ≤ gC C r := by
  have hC := hG.C_pos
  have hC1 := hG.one_le_C
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hG.one_le_r
  have hK : 1 ≤ C * C ^ r := by nlinarith [one_le_pow₀ hC1 (n := r)]
  have h1 : ((Finset.univ.filter fun g => G.dq g = e.1.1 ∧ G.Pass ω j g e.1.2).card : ℝ) ≤ r := by
    refine Nat.cast_le.2 ((Finset.card_le_card fun g hg => ?_).trans (hG.card_dq e.1.1))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hg).2.1⟩
  rw [psi, abs_of_nonneg (Nat.cast_nonneg _)]
  refine h1.trans ?_
  have h2 : (r : ℝ) ≤ (r : ℝ) ^ 2 * (C * C ^ r) := by nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg (r : ℝ))]
  have h3 : 0 < (1 + 2 * C) * C := by positivity
  rw [gC]
  linarith

end Ok

end TModel

end AntimagicTrees
