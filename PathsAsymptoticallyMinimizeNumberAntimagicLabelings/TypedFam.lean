/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedGood

/-!
# The random greedy theorem for good types

For good types the number of families of disjoint options is bounded below. The error terms are collected with
one small parameter `η`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

namespace TModel

/-- The constant in front of the error terms. -/
def eC (C : ℝ) (r : ℕ) : ℝ := 4 + 2 * ((C * C ^ r) * (C * C ^ r))

/-- A linear function exceeds a constant from some place on. -/
theorem exists_mul_ge (a b : ℝ) (hb : 0 < b) : ∃ M : ℕ, ∀ x : ℝ, (M : ℝ) ≤ x → a ≤ b * x := by
  obtain ⟨M, hM⟩ := exists_nat_ge (a / b)
  exact ⟨M, fun x hx => by rw [mul_comm, ← div_le_iff₀ hb]; linarith⟩

/-- The conditions on `m` in the count of the families. -/
theorem fam_params (C R₀ η s ε c₁ a₆ a₇ a₄ a₂ : ℝ) (hC : 0 < C) (hη : 0 < η) (hs : 0 < s) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ R : ℝ, 0 < m → (m : ℝ) ≤ C * R → R₀ ≤ R ∧ a₂ ≤ R ∧ 1 ≤ η * R ∧
      a₄ / m ≤ s ∧ c₁ * (2 * C) ≤ ε * m ∧ a₆ ≤ η * m ∧ a₇ ≤ η * m := by
  obtain ⟨M₁, h₁⟩ := exists_mul_ge (C * R₀) 1 one_pos
  obtain ⟨M₂, h₂⟩ := exists_mul_ge (C * a₂) 1 one_pos
  obtain ⟨M₃, h₃⟩ := exists_mul_ge C η hη
  obtain ⟨M₄, h₄⟩ := exists_mul_ge a₄ s hs
  obtain ⟨M₅, h₅⟩ := exists_mul_ge (c₁ * (2 * C)) ε hε
  obtain ⟨M₆, h₆⟩ := exists_mul_ge a₆ η hη
  obtain ⟨M₇, h₇⟩ := exists_mul_ge a₇ η hη
  refine ⟨M₁ + M₂ + M₃ + M₄ + M₅ + M₆ + M₇, fun m hm R hm0 hR => ?_⟩
  have hc : ∀ M' : ℕ, M' ≤ m → (M' : ℝ) ≤ m := fun M' h => by exact_mod_cast h
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have k₁ := h₁ m (hc _ (by omega))
  have k₂ := h₂ m (hc _ (by omega))
  have k₃ := h₃ m (hc _ (by omega))
  rw [one_mul] at k₁ k₂
  refine ⟨le_of_mul_le_mul_left (k₁.trans hR) hC, le_of_mul_le_mul_left (k₂.trans hR) hC, ?_, ?_,
    h₅ m (hc _ (by omega)), h₆ m (hc _ (by omega)), h₇ m (hc _ (by omega))⟩
  · refine le_of_mul_le_mul_left (a := C) ?_ hC
    have := mul_le_mul_of_nonneg_left hR hη.le
    linarith
  · rw [div_le_iff₀ hm0']
    exact h₄ m (hc _ (by omega))

namespace Ok

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] [Fintype J] {m N : ℕ} {G : TModel I Q Dn J m}
variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

/-- The exponent of the greedy theorem for good types. -/
theorem exponent_ge {ω : Fin N → Ty} {s η x R l lR : ℝ} (hsη : s ≤ η) (hη : 0 ≤ η)
    (hRdef : R = Fintype.card Q) (hx0 : x ≤ 1) (hx : 1 - 2 * η ≤ x)
    (e6 : C * (C * C ^ r) * (r : ℝ) ^ 2 ≤ η * m)
    (h1 : |G.cost N ω - pE (fun i : Fin N => G.pr i) (G.cost N)| ≤ s)
    (h2 : |G.obj N ω - pE (fun i : Fin N => G.pr i) (G.obj N)| ≤ s) :
    l * lR - R - m - G.costE N + ∑ q, uE (fun X => G.Φ q X * G.g0 N q X) - eC C r * η * m ≤
      l * lR - ∑ v, D ((G.gm ω).d v) + x * (m * G.obj N ω) - η * R := by
  have hm0 := hG.m_pos
  have hRm := hG.card_Q
  rw [← hRdef] at hRm
  have h1 := hG.sum_D_le h1
  have h2 := hG.obj_ge h2
  have h3 := abs_le.1 (hG.abs_obj_le ω)
  rw [← hRdef] at h1
  have hC := hG.C_pos
  rw [eC]
  generalize C * C ^ r = K at *
  have h4 : m * G.obj N ω - 2 * η * (m * (K * K)) ≤ x * (m * G.obj N ω) := by
    have h5 : (1 - x) * (m * G.obj N ω) ≤ 2 * η * (m * (K * K)) := by
      calc _ ≤ (1 - x) * (m * (K * K)) := mul_le_mul_of_nonneg_left h3.2 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hm0.le (mul_self_nonneg K))
    linarith
  have h5 := mul_le_mul_of_nonneg_right hsη hm0.le
  have h6 := mul_le_mul_of_nonneg_left hRm hη
  linarith

/-- The test sums for good types. -/
theorem test_ge {ω : Fin N → Ty} {s η x R : ℝ} (hθ : θ ≤ 1) (hsη : s ≤ η) (hη : 0 ≤ η)
    (hRdef : R = Fintype.card Q) (hx0 : x ≤ 1) (hx : 1 - 2 * η ≤ x)
    (e7 : C * ((2 * r : ℕ) : ℝ) ^ 2 ≤ η * m) (j : J)
    (h1 : |G.tst N j ω - pE (fun i : Fin N => G.pr i) (G.tst N j)| ≤ s) :
    θ * Fintype.card Dn - eC C r * η * m ≤ x * (m * G.tst N j ω) - η * R := by
  have hm0 := hG.m_pos
  have hRm := hG.card_Q
  rw [← hRdef] at hRm
  have h4 := hG.tst_ge hθ j h1
  have h5 := (hG.tst_mem j ω).2
  have hC := hG.C_pos
  have hK : 0 ≤ C * C ^ r := by positivity
  rw [eC]
  generalize C * C ^ r = K at *
  have h6 : m * G.tst N j ω - 2 * η * (m * K) ≤ x * (m * G.tst N j ω) := by
    have h7 : (1 - x) * (m * G.tst N j ω) ≤ 2 * η * (m * K) := by
      calc _ ≤ (1 - x) * (m * K) := mul_le_mul_of_nonneg_left h5 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h7 := mul_le_mul_of_nonneg_right hsη hm0.le
  have h8 := mul_le_mul_of_nonneg_left hRm hη
  have h9 : 2 * K ≤ 1 + 2 * (K * K) := by nlinarith [sq_nonneg (K - 1)]
  have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ η * m by positivity)
  linarith

end Ok

/-- The count of the families with explicit conditions. -/
theorem fam_core {C : ℝ} {r n₀ : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hC0 : 0 < C) {K : ℝ}
    (hK : K = C * C ^ r) (hK1 : 1 ≤ K) {ε R₀ : ℝ}
    (hgreedy : ∀ {V E J : Type} [Fintype V] [Fintype E] [Fintype J] (G : GreedyModel V E),
      G.Ok (Ok.gC C r) (r + 1) → R₀ ≤ G.R → ∀ L : ℕ, G.R ≤ 1 / η * (G.R - L) → ∀ ψ : J → E → ℝ,
      (∀ j e, |ψ j e| ≤ Ok.gC C r) → (Fintype.card J : ℝ) ≤ G.R ^ (n₀ + 1) →
      ∑ v, (∑ e, (if v ∈ G.vs e then G.b e else 0) - G.d v) ^ 2 ≤ ε * G.R →
      Real.exp (L * Real.log G.R - ∑ v, D (G.d v) + L / G.R * ∑ e, G.b e * Real.log (G.β e / G.b e) - η * G.R) ≤
        L.factorial * ∑ H ∈ Finset.univ.filter (fun H : Finset E => G.IsMatching H ∧ H.card = L ∧
          ∀ j, L / G.R * ∑ e, G.b e * ψ j e - η * G.R ≤ ∑ e ∈ H, ψ j e), ∏ e ∈ H, G.β e)
    (hε : 0 < ε) {s : ℝ} (hs0 : 0 < s) (hsη : s ≤ η) (hs1 : s ≤ 1) (hsε : s * (2 * C * (4 + 4 * C)) ≤ ε) {c₁ : ℝ}
    (hc₁ : c₁ = 4 * (C ^ 2 * (r * C * (r * (C * (r : ℝ) ^ 2)))))
    {m : ℕ} {I Q Dn J : Type} [Fintype I] [Fintype Q] [Fintype Dn]
    [Fintype J] {N : ℕ} {G : TModel I Q Dn J m} {θ : ℝ} (hG : G.Ok N C θ r) (hθ : θ ≤ 1)
    (hJ : (Fintype.card J : ℝ) ≤ (m : ℝ) ^ n₀) (ω : Fin N → Ty)
    (hω : ∀ i, |G.stat N i ω - pE (fun i : Fin N => G.pr i) (G.stat N i)| ≤ s) {R : ℝ} (hRdef : R = Fintype.card Q)
    (L : ℕ) (hL1 : (L : ℝ) ≤ (1 - η) * R) (hL2 : (1 - η) * R - 1 ≤ L) (e1 : R₀ ≤ R) (e2 : C ^ n₀ ≤ R)
    (e3 : 1 ≤ η * R) (e4 : C * (r : ℝ) ^ 2 / m ≤ s) (e5 : c₁ * (2 * C) ≤ ε * m)
    (e6 : C * K * (r : ℝ) ^ 2 ≤ η * m) (e7 : C * ((2 * r : ℕ) : ℝ) ^ 2 ≤ η * m) :
    Real.exp (L * Real.log R - R - m - G.costE N +
        ∑ q, uE (fun X => G.Φ q X * G.g0 N q X) - eC C r * η * m) ≤
      L.factorial * (((m : ℝ)⁻¹ ^ m) ^ L * (G.fam ω L (θ * Fintype.card Dn - eC C r * η * m)).card) := by
  have hm0 := hG.m_pos
  have hR := hG.R_pos'
  have hRm := hG.card_Q
  have hmR := hG.card_row
  rw [← hRdef] at hR hRm hmR
  have hgm := gm_R (G := G) ω
  rw [← hRdef] at hgm
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  -- the hypotheses of the greedy theorem
  have g2 : (G.gm ω).R ≤ 1 / η * ((G.gm ω).R - L) := by
    rw [hgm, div_mul_eq_mul_div, one_mul, le_div_iff₀ hη]
    linarith
  have g4 : (Fintype.card J : ℝ) ≤ (G.gm ω).R ^ (n₀ + 1) := by
    rw [hgm]
    calc (Fintype.card J : ℝ) ≤ (m : ℝ) ^ n₀ := hJ
      _ ≤ (C * R) ^ n₀ := pow_le_pow_left₀ hm0.le hmR _
      _ = C ^ n₀ * R ^ n₀ := mul_pow _ _ _
      _ ≤ R * R ^ n₀ := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = R ^ (n₀ + 1) := by rw [pow_succ, mul_comm]
  have g5 : ∑ v, (∑ e, (if v ∈ (G.gm ω).vs e then (G.gm ω).b e else 0) - (G.gm ω).d v) ^ 2 ≤ ε * (G.gm ω).R := by
    refine (hG.sum_sq_le hs0.le e4 (fun q => hω (Sum.inl q)) fun κ k t => hω (Sum.inr (Sum.inl (κ, k, t)))).trans ?_
    rw [← hc₁, hgm]
    have h1 : s ^ 2 ≤ s := by nlinarith
    have h2 : (4 + 4 * C) * s ^ 2 * m ≤ (4 + 4 * C) * s * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hm0.le
    have h3 := mul_le_mul_of_nonneg_right hsε hm0.le
    have h4 := mul_le_mul_of_nonneg_left hmR hε.le
    refine le_of_mul_le_mul_left (a := 2 * C) ?_ (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C by positivity)
    linarith
  have key := hgreedy (G.gm ω) (hG.gm_ok ω) (by rw [hgm]; exact e1) L g2 (G.psi ω) (hG.abs_psi_le ω) g4 g5
  -- the ratio `L / R`
  have hq1 : (L : ℝ) / R ≤ 1 := by
    rw [div_le_one hR]
    nlinarith
  have hq0 : 0 ≤ (L : ℝ) / R := div_nonneg hL0 hR.le
  have hq2 : 1 - 2 * η ≤ (L : ℝ) / R := by
    rw [le_div_iff₀ hR]
    linarith
  rw [hgm, hG.sum_log_eq] at key
  have hbeta : ∀ H : Finset (G.Opt ω), H.card = L → ∏ e ∈ H, (G.gm ω).β e = ((m : ℝ)⁻¹ ^ m) ^ L := by
    intro H hH
    change ∏ _e ∈ H, (m : ℝ)⁻¹ ^ m = _
    rw [Finset.prod_const, hH]
  -- the exponent
  have hexp := hG.exponent_ge (l := (L : ℝ)) (lR := Real.log R) hsη hη.le hRdef hq1 hq2 (hK ▸ e6)
    (hω (Sum.inr (Sum.inr (Sum.inl false)))) (hω (Sum.inr (Sum.inr (Sum.inl true))))
  refine (Real.exp_le_exp.2 hexp).trans (key.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_comm (((m : ℝ)⁻¹ ^ m) ^ L), ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := G.fam ω L (θ * Fintype.card Dn - eC C r * η * m))
    (fun H hH => ?_) fun H _ _ => Finset.prod_nonneg fun e _ => ((hG.gm_ok ω).β_pos e).le).trans
      (Finset.sum_le_sum fun H hH => le_of_eq (hbeta H (mem_fam.1 hH).2.1))
  rw [Finset.mem_filter] at hH
  refine mem_fam.2 ⟨hH.2.1, hH.2.2.1, fun j => le_trans ?_ (hH.2.2.2 j)⟩
  rw [hG.sum_psi_eq]
  exact hG.test_ge hθ hsη hη.le hRdef hq1 hq2 e7 j (hω (Sum.inr (Sum.inr (Sum.inr j))))

/-- For good types and large `m`, a lower bound for the number of families of `L` disjoint options whose test sum is at least
`θ |Dn| - eC C r * η * m` for every test. -/
theorem exists_fam (C : ℝ) (r n₀ : ℕ) (η : ℝ) (hC : 1 ≤ C) (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ s : ℝ, 0 < s ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ {I Q Dn J : Type} [Fintype I] [Fintype Q] [Fintype Dn]
      [Fintype J] {N : ℕ} {G : TModel I Q Dn J m} {θ : ℝ}, G.Ok N C θ r → θ ≤ 1 →
      (Fintype.card J : ℝ) ≤ (m : ℝ) ^ n₀ → ∀ ω : Fin N → Ty,
      (∀ i, |G.stat N i ω - pE (fun i : Fin N => G.pr i) (G.stat N i)| ≤ s) →
      ∀ L : ℕ, (L : ℝ) ≤ (1 - η) * Fintype.card Q → (1 - η) * Fintype.card Q - 1 ≤ L →
      Real.exp (L * Real.log (Fintype.card Q) - Fintype.card Q - m - G.costE N +
          ∑ q, uE (fun X => G.Φ q X * G.g0 N q X) - eC C r * η * m) ≤
        L.factorial * (((m : ℝ)⁻¹ ^ m) ^ L * (G.fam ω L (θ * Fintype.card Dn - eC C r * η * m)).card) := by
  have hC0 : 0 < C := by linarith
  set K := C * C ^ r with hK
  have hK1 : 1 ≤ K := by nlinarith [one_le_pow₀ hC (n := r)]
  have hTT : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have hgC : 1 ≤ Ok.gC C r := by
    have h1 : 0 ≤ (r : ℝ) ^ 2 * K := by positivity
    rw [Ok.gC]
    nlinarith
  obtain ⟨ε, hε, R₀, hgreedy⟩ := greedy_count (Ok.gC C r) (1 / η) η η (r + 1) (n₀ + 1) hgC hTT hη hη
  obtain ⟨s, hs⟩ : ∃ s, s = min η (min 1 (ε / (2 * C * (4 + 4 * C)))) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsη : s ≤ η := by rw [hs]; exact min_le_left _ _
  have hs1 : s ≤ 1 := by rw [hs]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hsε : s * (2 * C * (4 + 4 * C)) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (by rw [hs]; exact (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M, hM⟩ := fam_params C R₀ η s ε (4 * (C ^ 2 * (r * C * (r * (C * (r : ℝ) ^ 2)))))
    (C * K * (r : ℝ) ^ 2) (C * ((2 * r : ℕ) : ℝ) ^ 2) (C * (r : ℝ) ^ 2) (C ^ n₀) hC0 hη hs0 hε
  refine ⟨s, hs0, M, fun m hm {I Q Dn J} _ _ _ _ {N G θ} hG hθ hJ ω hω L hL1 hL2 => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hM m hm (Fintype.card Q) hG.one_le_m hG.card_row
  exact fam_core hη hη1 hC0 hK hK1 hgreedy hε hs0 hsη hs1 hsε rfl hG hθ hJ ω hω rfl L hL1 hL2 e1 e2 e3 e4 e5 e6 e7

end TModel

end AntimagicTrees
