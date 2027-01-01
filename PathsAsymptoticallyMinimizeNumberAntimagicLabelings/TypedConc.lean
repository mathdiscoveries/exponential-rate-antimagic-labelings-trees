/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedGreedy
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Density
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Good types

If `m` is large and there are at most `m ^ n₀` tests, then with probability at least `1/2` all statistics of the typed
model are close to their means at once (`exists_good`). This is the second half of Lemmas 5.1 and 5.2 of the written proof.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical
open Filter Topology

/-- Polynomials times decaying exponentials are small. -/
theorem exists_pow_exp_small (A c₀ : ℝ) (n : ℕ) (hc : 0 < c₀) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → A * (m : ℝ) ^ n * (2 * Real.exp (-(c₀ * m))) ≤ 1 / 2 := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n c₀ hc).const_mul (2 * A)
  rw [mul_zero] at h1
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h2
  refine ⟨M, fun m hm => ?_⟩
  have h3 := hM m hm
  simp only [Function.comp, Real.rpow_natCast, neg_mul] at h3
  linarith

/-- If each of finitely many statistics is far from its mean with a small probability, then a set of types with
probability at least `1/2` is good for all of them. -/
theorem half_le_pE_good {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype S] {p : ι → κ → ℝ}
    (hp : IsProb p) (st : S → (ι → κ) → ℝ) {s x : ℝ}
    (h : ∀ i, pE p (fun ω => if s ≤ |st i ω - pE p (st i)| then 1 else 0) ≤ x)
    (hx : Fintype.card S * x ≤ 1 / 2) :
    1 / 2 ≤ pE p (fun ω => if ∀ i, |st i ω - pE p (st i)| ≤ s then 1 else 0) := by
  have h1 : pE p (fun ω => 1 - ∑ i, if s ≤ |st i ω - pE p (st i)| then (1 : ℝ) else 0) ≤
      pE p (fun ω => if ∀ i, |st i ω - pE p (st i)| ≤ s then 1 else 0) := by
    refine pE_mono hp fun ω => ?_
    have h0 : ∀ i ∈ Finset.univ, (0 : ℝ) ≤ if s ≤ |st i ω - pE p (st i)| then (1 : ℝ) else 0 := fun i _ => by
      split_ifs <;> norm_num
    split_ifs with h2
    · linarith [Finset.sum_nonneg h0]
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      have h3 := Finset.single_le_sum h0 (Finset.mem_univ i)
      rw [ite_eq_left hi.le] at h3
      linarith
  refine le_trans ?_ h1
  rw [pE_sub, pE_const hp, pE_sum]
  have h2 : ∑ i, pE p (fun ω => if s ≤ |st i ω - pE p (st i)| then (1 : ℝ) else 0) ≤ Fintype.card S * x := by
    refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

theorem BddDiff.sum {ι κ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {f : S → (ι → κ) → ℝ} {c : ℝ}
    (s : Finset S) (h : ∀ i ∈ s, BddDiff (f i) c) : BddDiff (fun ω => ∑ i ∈ s, f i ω) (s.card * c) := by
  intro ω i t
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j ∈ s, |f j (Function.update ω i t) - f j ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ s, c := Finset.sum_le_sum fun j hj => h j hj ω i t
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem BddDiff.div {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {f : (ι → κ) → ℝ} {c a : ℝ}
    (ha : 0 < a) (h : BddDiff f c) : BddDiff (fun ω => a⁻¹ * f ω) (a⁻¹ * c) := by
  intro ω i t
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ha)]
  exact mul_le_mul_of_nonneg_left (h ω i t) (inv_pos.2 ha).le

theorem BddDiff.mono {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {f : (ι → κ) → ℝ} {c c' : ℝ}
    (h : BddDiff f c) (hc : c ≤ c') : BddDiff f c' := fun ω i t => (h ω i t).trans hc

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] [Fintype J] {m N : ℕ} {G : TModel I Q Dn J m}

/-- The logarithm of the base weight divided by the weight. -/
def g0 (G : TModel I Q Dn J m) (N : ℕ) (q : Q) (X : I → Fin m) : ℝ := -Real.log (G.Φ q X * G.wv N q X)

/-- `m⁻¹` times the sum over the rows `q` of `rs N q (g0 N q)`, where `g0` is the logarithm of the base weight divided by
the weight. -/
def obj (G : TModel I Q Dn J m) (N : ℕ) (ω : Fin N → Ty) : ℝ := (m : ℝ)⁻¹ * ∑ q, G.rs N q (G.g0 N q) ω

/-- The cost of the sums. -/
def cost (G : TModel I Q Dn J m) (N : ℕ) (ω : Fin N → Ty) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin N, D (G.target N false k (ω k))

/-- The weight of the options that pass a test. -/
def tst (G : TModel I Q Dn J m) (N : ℕ) (j : J) (ω : Fin N → Ty) : ℝ := (m : ℝ)⁻¹ * ∑ g, G.ts N j g ω

/-- All statistics of the typed model. -/
def stat (G : TModel I Q Dn J m) (N : ℕ) : Q ⊕ (Bool × Fin N × Ty) ⊕ Bool ⊕ J → (Fin N → Ty) → ℝ :=
  Sum.elim (fun q => G.rs N q fun _ => 1) (Sum.elim (fun u => G.dgt N u.1 u.2.1 u.2.2)
    (Sum.elim (fun b => if b then G.obj N else G.cost N) (G.tst N)))

namespace Ok

variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

omit [Fintype J] in
theorem rows_mean_bddDiff {f : Q → (Fin N → Ty) → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ q, BddDiff (f q) (c / m)) :
    BddDiff (fun ω => (m : ℝ)⁻¹ * ∑ q, f q ω) (c / m) := by
  have hm := hG.m_pos
  refine (BddDiff.div hm (BddDiff.sum Finset.univ fun q _ => h q)).mono ?_
  rw [Finset.card_univ]
  have h1 := mul_le_mul_of_nonneg_right hG.card_Q (show 0 ≤ c / m by positivity)
  calc _ ≤ (m : ℝ)⁻¹ * (m * (c / m)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c / m := by field_simp

/-- The constant for the bounded differences of all statistics. -/
def sC (C : ℝ) (r : ℕ) : ℝ :=
  C * (C * C ^ r) * C ^ r * r + r * (C * C ^ r * r) + 1 + C * C ^ (2 * r) * (2 * r : ℕ)

theorem stat_bddDiff (i : Q ⊕ (Bool × Fin N × Ty) ⊕ Bool ⊕ J) : BddDiff (G.stat N i) (sC C r / m) := by
  have hC := hG.C_pos
  have hC1 := hG.one_le_C
  have hm := hG.m_pos
  have hK : 1 ≤ C * C ^ r := by nlinarith [one_le_pow₀ hC1 (n := r)]
  have a1 : 0 ≤ C * (C * C ^ r) * C ^ r * r := by positivity
  have a2 : 0 ≤ r * (C * C ^ r * r) := by positivity
  have a3 : 0 ≤ C * C ^ (2 * r) * (2 * r : ℕ) := by positivity
  rcases i with q | ⟨κ, k, t⟩ | b | j
  · refine (hG.rs_bddDiff q (g := fun _ => 1) (C₁ := C * C ^ r) fun X => ?_).mono ?_
    · rw [abs_one]; exact hK
    · refine div_le_div_of_nonneg_right ?_ hm.le
      rw [sC]
      linarith
  · refine (hG.dgt_bddDiff κ k t).mono (div_le_div_of_nonneg_right ?_ hm.le)
    rw [sC]
    linarith
  · cases b
    · change BddDiff (G.cost N) _
      have h1 : BddDiff (fun ω : Fin N → Ty => ∑ k : Fin N, D (G.target N false k (ω k))) 1 := by
        intro ω i t
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have b1 := D_nonneg (hG.target_le false i t)
          have b2 := D_nonneg (hG.target_le false i (ω i))
          have b3 := D_le_one (hG.target_nonneg false i t) (hG.target_le false i t)
          have b4 := D_le_one (hG.target_nonneg false i (ω i)) (hG.target_le false i (ω i))
          rw [Function.update_self, abs_le]
          constructor <;> linarith
        · intro k _ hk
          rw [Function.update_of_ne hk, sub_self]
        · simp
      refine (BddDiff.div hm h1).mono ?_
      rw [mul_one, ← one_div]
      refine div_le_div_of_nonneg_right ?_ hm.le
      rw [sC]
      linarith
    · change BddDiff (G.obj N) _
      refine (hG.rows_mean_bddDiff (by positivity) fun q => hG.rs_bddDiff q (g := G.g0 N q) (C₁ := C * C ^ r)
        fun X => ?_).mono (div_le_div_of_nonneg_right ?_ hm.le)
      · rw [g0, abs_neg]
        exact hG.abs_log_le q X
      · rw [sC]
        linarith
  · change BddDiff (G.tst N j) _
    refine (BddDiff.div hm (BddDiff.sum Finset.univ fun g _ => hG.ts_bddDiff j g)).mono ?_
    rw [Finset.card_univ]
    have h1 := mul_le_mul_of_nonneg_right hG.card_Dn
      (show 0 ≤ C * C ^ (2 * r) * (2 * r : ℕ) / m by positivity)
    calc _ ≤ (m : ℝ)⁻¹ * (m * (C * C ^ (2 * r) * (2 * r : ℕ) / m)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * C ^ (2 * r) * (2 * r : ℕ) / m := by field_simp
      _ ≤ sC C r / m := by
          refine div_le_div_of_nonneg_right ?_ hm.le
          rw [sC]
          linarith

end Ok

/-- Good types exist with probability at least `1/2`. -/
theorem exists_good (C : ℝ) (r n₀ : ℕ) (s : ℝ) (hC : 1 ≤ C) (hs : 0 < s) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ {I Q Dn J : Type} [Fintype I] [Fintype Q] [Fintype Dn] [Fintype J] {N : ℕ}
      {G : TModel I Q Dn J m} {θ : ℝ}, G.Ok N C θ r → (Fintype.card J : ℝ) ≤ (m : ℝ) ^ n₀ →
      1 / 2 ≤ pE (fun i : Fin N => G.pr i) fun ω =>
        if ∀ i, |G.stat N i ω - pE (fun i : Fin N => G.pr i) (G.stat N i)| ≤ s then 1 else 0 := by
  have hsC : 0 < Ok.sC C r := by
    have : 0 < C := by linarith
    rw [Ok.sC]
    positivity
  obtain ⟨c₀, hc₀, htail⟩ := exists_tail C (Ok.sC C r) s (by linarith) hsC hs
  obtain ⟨M, hM⟩ := exists_pow_exp_small (1 + 6 * C + 2 + 1) c₀ (n₀ + 1) hc₀
  refine ⟨M, fun m hm {I Q Dn J} _ _ _ _ {N G θ} hG hJ => ?_⟩
  refine half_le_pE_good hG.isProb (G.stat N) (fun i => htail _ hG.isProb (G.stat N i) m hG.one_le_m (by
    rw [Fintype.card_fin]; exact hG.N_le) (hG.stat_bddDiff i)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hM m hm)
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.one_le_m
  have h2 : (m : ℝ) ≤ (m : ℝ) ^ (n₀ + 1) := le_self_pow₀ h1 (by omega)
  have h3 : (1 : ℝ) ≤ (m : ℝ) ^ (n₀ + 1) := one_le_pow₀ h1
  have h4 : (m : ℝ) ^ n₀ ≤ (m : ℝ) ^ (n₀ + 1) := pow_le_pow_right₀ h1 (by omega)
  have h5 : Fintype.card (Q ⊕ (Bool × Fin N × Ty) ⊕ Bool ⊕ J) = Fintype.card Q + (6 * N + (2 + Fintype.card J)) := by
    have : Fintype.card Ty = 3 := rfl
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, this]
    ring
  rw [h5]
  push_cast
  have h6 := hG.card_Q
  have h7 := hG.N_le
  have h8 : C * (m : ℝ) ≤ C * (m : ℝ) ^ (n₀ + 1) := mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

end TModel

end AntimagicTrees
