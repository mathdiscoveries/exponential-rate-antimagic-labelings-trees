/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.CutOf

/-!
# The lower bound for a tree with a cut

For one tree with a cut and donors, the greedy theorem gives many initial labelings and the repair turns them into good
labelings. The result is a lower bound with explicit errors (Sections 6 and 7 of the written proof).
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The conclusion of the theorem on the typed model for trees with `m` edges. -/
def TypedAt (C : ℝ) (r n₀ : ℕ) (δ : ℝ) (m : ℕ) : Prop :=
  ∀ {I Q Dn J : Type} [Fintype I] [Fintype Q] [Fintype Dn] [Fintype J] {N : ℕ} {G : TModel I Q Dn J m} {θ : ℝ},
    G.Ok N C θ r → θ ≤ 1 → (Fintype.card J : ℝ) ≤ (m : ℝ) ^ n₀ → ∀ pc : I → ℝ,
    (∀ c, ∀ k, 1 ≤ k → k ≤ m → G.pi N ({c}, 0) k = pc c) →
    ∃ Qs : Finset Q, (m : ℝ) - (G.places Qs).card ≤ δ * m ∧
      Real.exp (Real.log m.factorial - G.costE N - G.ent + G.logU N - δ * m) ≤
        (TModel.Ok.inits G N Qs (θ * Fintype.card Dn - δ * m)).card

/-- The number of elements of a filtered set does not depend on the instance that decides the predicate. -/
theorem card_filter_inst {α : Type*} (s : Finset α) (p : α → Prop) (i j : DecidablePred p) :
    (@Finset.filter α p i s).card = (@Finset.filter α p j s).card := by rw [Subsingleton.elim i j]

/-- The logarithm of the count after the repair. -/
theorem repair_log {q w A P m good : ℕ} {c X Y : ℝ} (h : q ^ (4 * w) * A ≤ P ^ 2 * (m ^ (4 * w) * good)) (hc : 0 < c)
    (hm : 1 ≤ m) (hq : c * m ≤ q) (hA : Real.exp X ≤ A) (hP : (P : ℝ) ≤ Real.exp Y) :
    0 < good ∧ X - 2 * Y - 4 * w * Real.log c⁻¹ ≤ Real.log good := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < q := (mul_pos hc hm').trans_le hq
  have h1 : (q : ℝ) ^ (4 * w) * A ≤ (P : ℝ) ^ 2 * ((m : ℝ) ^ (4 * w) * good) := by exact_mod_cast h
  have h2 : (c * m) ^ (4 * w) * Real.exp X ≤ Real.exp Y ^ 2 * ((m : ℝ) ^ (4 * w) * good) := by
    calc _ ≤ (q : ℝ) ^ (4 * w) * A := by gcongr
      _ ≤ _ := h1
      _ ≤ _ := by gcongr
  have h3 : c ^ (4 * w) * Real.exp X ≤ Real.exp Y ^ 2 * good := by
    rw [mul_pow] at h2
    have h4 : (0 : ℝ) < (m : ℝ) ^ (4 * w) := by positivity
    refine le_of_mul_le_mul_left ?_ h4
    calc _ = c ^ (4 * w) * (m : ℝ) ^ (4 * w) * Real.exp X := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h4 : 0 < c ^ (4 * w) * Real.exp X := by positivity
  have h5 : 0 < good := by
    rcases Nat.eq_zero_or_pos good with h6 | h6
    · rw [h6, Nat.cast_zero, mul_zero] at h3; linarith
    · exact h6
  refine ⟨h5, ?_⟩
  have h6 := Real.log_le_log h4 h3
  have h7 : (good : ℝ) ≠ 0 := by exact_mod_cast h5.ne'
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) h7, Real.log_exp, Real.log_pow,
    Real.log_pow, Real.log_exp] at h6
  rw [Real.log_inv]
  push_cast at h6
  linarith

/-- The gap between the load and one, in the two cases for the type `A`. -/
theorem gap_arith {l a κ ξ η₀ z w e η im : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hξ : ξ ≤ κ / 2) (hl0 : 0 ≤ l) (hl : l ≤ 1 - η₀)
    (hη₀ : 0 ≤ η₀) (hz : z = η₀ * κ / 8) (him0 : 0 ≤ im) (him : im ≤ z) (hη : η ≤ z) (he : e ≤ z)
    (hw : w ≤ (1 - l + im) * (1 - κ)) (ha : a = l ∨ a = 0) : w + η + e + z ≤ (1 - a) * (1 - ξ) := by
  have h1 : η₀ * κ ≤ (1 - l) * κ := mul_le_mul_of_nonneg_right (by linarith) hκ.le
  have h2 : im * (1 - κ) ≤ im := by nlinarith
  have h3 : (1 - l) * ξ ≤ (1 - l) * (κ / 2) := mul_le_mul_of_nonneg_left hξ (by linarith)
  have h4 : w + η + e + z ≤ (1 - l) * (1 - ξ) := by nlinarith
  rcases ha with rfl | rfl
  · exact h4
  · refine h4.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    linarith

variable {u v : ℝ → ℝ} {M : ℝ} {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable {R : Rooting T} {F : Fin (m + 1) → Finset ℕ} {Z : Finset ℕ} {K Δ ϱ : ℕ} {Dn : Finset R.Coord} {two lt : Prop}
  {Y : Finset (Fin (m + 1))} {lf : Fin (m + 1) → R.Coord} {τ β : ℝ}

/-- In the case of one type there are few leaves. -/
theorem CutData.leaves_le (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β) (h2 : ¬ two) :
    (numDegree T 1 : ℝ) ≤ β * m := by
  refine le_trans ?_ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h.bad_le)
  rw [numDegree]
  refine Nat.cast_le.2 (Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  have h1 := (Finset.mem_filter.1 hv).2
  rw [R.degree_eq_card_star] at h1
  exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- The conditions on the constants for a tree with `m` edges. -/
structure CoreNum (T : SimpleGraph (Fin (m + 1))) (K Δ B : ℕ) (two : Prop) (M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c : ℝ)
    (r n₀ w : ℕ) : Prop where
  hm : 2 ≤ m
  hK : 1 ≤ K
  hκ : κ = 1 - max (1 - Real.exp (-M)) (3 / 4)
  hE : E = Real.exp (3 * M)
  hM : 0 ≤ M
  hξ0 : 0 < ξ
  hξ : ξ ≤ κ / 2
  hη₀ : 0 < η₀
  hη₀1 : η₀ ≤ 1
  hz : z = η₀ * κ / 8
  hmz : 1 / (m : ℝ) ≤ z
  hη0 : 0 ≤ η
  hη : η ≤ z
  hτz : 2 * τ * E ≤ z
  hℓ : (numDegree T 1 : ℝ) ≤ (1 - η₀) * m
  hη₁ : two → η₁ * m ≤ numDegree T 1
  hη₁0 : 0 < η₁
  hC1 : ((K + 2 : ℕ) : ℝ) ≤ C
  hC2 : E ^ ((K + 1) ^ Δ) ≤ C
  hC3 : (((K + 1) ^ Δ : ℕ) : ℝ) ≤ C
  hC4 : η₁⁻¹ ≤ C
  hC5 : 2 * η₀⁻¹ ≤ C
  hr : 4 * (K + 1) ^ Δ + 2 * B + 2 ≤ r
  hn₀ : (m : ℝ) * ((K + 2) * m + 1 : ℕ) ^ (2 * B) ≤ (m : ℝ) ^ n₀
  hθ₀ : θ₀ = ξ * (η₀ * ξ) ^ (2 * B + 2)
  hβ : 0 ≤ β
  hτ : 0 ≤ τ
  hw : (β + δ') * m ≤ w
  hc : 0 < c
  hcp : (c * m + 1) + 64 * B ^ 2 * (10 * w + 1) + 1 ≤ θ₀ * (τ * m / 2) - δ' * m
  hδ' : 0 ≤ δ'

variable {B : ℕ} {κ ξ η₀ η₁ z η δ' E C θ₀ c x : ℝ} {r n₀ w : ℕ}

theorem CoreNum.pos (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) :
    (0 : ℝ) < m ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < z ∧ 1 ≤ E ∧ ξ ≤ 1 / 8 ∧ 0 < C ∧ 0 ≤ θ₀ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by have := hn.hm; omega : 0 < m)
  have hκ0 : 0 < κ := by
    rw [hn.hκ]
    have : max (1 - Real.exp (-M)) (3 / 4) < 1 := max_lt (by linarith [Real.exp_pos (-M)]) (by norm_num)
    linarith
  have hκ1 : κ ≤ 1 / 4 := by rw [hn.hκ]; linarith [le_max_right (1 - Real.exp (-M)) (3 / 4 : ℝ)]
  refine ⟨hm', hκ0, hκ1, ?_, ?_, by linarith [hn.hξ], (inv_pos.2 hn.hη₁0).trans_le hn.hC4, ?_⟩
  · rw [hn.hz]; exact div_pos (mul_pos hn.hη₀ hκ0) (by norm_num)
  · rw [hn.hE]; exact Real.one_le_exp (by linarith [hn.hM])
  · rw [hn.hθ₀]; exact mul_nonneg hn.hξ0.le (pow_nonneg (mul_nonneg hn.hη₀.le hn.hξ0.le) _)

/-- The proportion of the labels of type `A`. -/
def al (R : Rooting T) (two : Prop) : ℝ := ((if two then R.leaves else ∅ : Finset R.Coord).card : ℝ) / m

theorem CutData.al_cases (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β) (hm : (0 : ℝ) < m) :
    R.al two = (numDegree T 1 : ℝ) / m ∨ R.al two = 0 ∧ (numDegree T 1 : ℝ) / m ≤ β := by
  by_cases h2 : two
  · left
    rw [al, ite_eq_left h2, card_leaves h.root]
  · right
    rw [al, ite_eq_right h2, Finset.card_empty, Nat.cast_zero, zero_div]
    exact ⟨rfl, by rw [div_le_iff₀ hm]; exact h.leaves_le h2⟩

theorem CutData.al_mem (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) : 0 ≤ R.al two ∧ R.al two ≤ 1 - η₀ := by
  obtain ⟨hm', -⟩ := hn.pos
  have hl1 : (numDegree T 1 : ℝ) / m ≤ 1 - η₀ := by rw [div_le_iff₀ hm']; exact hn.hℓ
  have hl0 : 0 ≤ (numDegree T 1 : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm'.le
  refine ⟨div_nonneg (Nat.cast_nonneg _) hm'.le, ?_⟩
  rcases h.al_cases hm' with h1 | ⟨h1, -⟩ <;> rw [h1] <;> linarith

/-- The numbers of the cut satisfy the hypotheses of the typed model. -/
theorem CutData.num (hp : IsPotential u v M) (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) :
    Cut.Num (R.cut K Δ ϱ Dn two) K ((K + 1) ^ Δ) (grid u v m) (R.al two) ξ ((K + 2) * m) B E C r := by
  obtain ⟨hm', hκ0, hκ1, hz0, hE1, hξ1, hC0, -⟩ := hn.pos
  have hm1 : 1 ≤ m := by have := hn.hm; omega
  obtain ⟨hα0, hα1⟩ := h.al_mem hn
  have hη₀ := hn.hη₀
  refine ⟨hm1, hn.hK, hE1, fun i j => ?_, fun i j => ?_, hp.grid_row hm1, hp.grid_col hm1, ?_, by linarith, hn.hξ0,
    by linarith, ?_, ?_, hn.hC2, hn.hC3, fun hne => ?_, ?_, hn.hr⟩
  · rw [hn.hE, ← Real.exp_neg]; exact (hp.grid_mem hm1 i j).1
  · rw [hn.hE]; exact (hp.grid_mem hm1 i j).2
  · exact div_mul_cancel₀ _ hm'.ne'
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hm1
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hn.hC1 hm'.le
  · have h2 : two := by
      by_contra h2
      change (if two then R.leaves else ∅ : Finset R.Coord).Nonempty at hne
      rw [ite_eq_right h2] at hne
      exact Finset.not_nonempty_empty hne
    have h3 : η₁ ≤ R.al two := by
      rw [al, ite_eq_left h2, card_leaves h.root, le_div_iff₀ hm']
      exact hn.hη₁ h2
    exact (inv_le_of_inv_le₀ hn.hη₁0 hn.hC4).trans h3
  · have h2 : C⁻¹ ≤ η₀ / 2 := by
      rw [inv_le_comm₀ hC0 (by linarith), inv_div, div_eq_mul_inv]
      exact hn.hC5
    have h3 : η₀ * (1 / 2) ≤ (1 - R.al two) * (1 - ξ) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith

/-- The load stays away from the largest possible value. -/
theorem CutData.gap (hp : IsPotential u v M) (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) (s : ℝ) :
    load (prodDensity u v) T s + η + 2 * Dn.card * (E * (m : ℝ)⁻¹) + z ≤ (1 - R.al two) * (1 - ξ) := by
  obtain ⟨hm', hκ0, hκ1, hz0, hE1, hξ1, hC0, -⟩ := hn.pos
  have hm1 : 1 ≤ m := by have := hn.hm; omega
  have hl1 : (numDegree T 1 : ℝ) / m ≤ 1 - η₀ := by rw [div_le_iff₀ hm']; exact hn.hℓ
  have hl0 : 0 ≤ (numDegree T 1 : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm'.le
  have hdon : 2 * (Dn.card : ℝ) * (E * (m : ℝ)⁻¹) ≤ z := by
    refine le_trans ?_ hn.hτz
    have h1 := mul_le_mul_of_nonneg_right h.card_Dn_le (mul_nonneg (by linarith : 0 ≤ 2 * E) (inv_nonneg.2 hm'.le))
    have h2 : τ * m * (2 * E * (m : ℝ)⁻¹) = 2 * τ * E := by
      rw [show τ * m * (2 * E * (m : ℝ)⁻¹) = 2 * τ * E * (m * (m : ℝ)⁻¹) by ring, mul_inv_cancel₀ hm'.ne', mul_one]
    linarith
  have h1 := load_le T hp R.isTree hm1 s
  rw [show max (1 - Real.exp (-M)) (3 / 4) = 1 - κ by rw [hn.hκ]; ring] at h1
  exact gap_arith hκ0 (by linarith) hn.hξ hl0 hl1 hn.hη₀.le hn.hz (div_nonneg zero_le_one hm'.le) hn.hmz hn.hη hdon h1
    ((h.al_cases hm').imp_right fun h2 => h2.1)

theorem CutData.model_ok (hp : IsPotential u v M) (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) (hl : Cut.Laws u v (grid u v m) K η) :
    ((R.cut K Δ ϱ Dn two).model (grid u v m) (R.al two) ξ ((K + 2) * m) B).Ok ((K + 2) * m) C
      (ξ * ((1 - R.al two) * ξ) ^ (2 * B + 2)) r := by
  obtain ⟨hm', hκ0, hκ1, hz0, hE1, hξ1, hC0, -⟩ := hn.pos
  obtain ⟨hα0, hα1⟩ := h.al_mem hn
  have hnum := h.num hp hn
  refine Cut.model_ok h.ok hnum fun k _ => ?_
  have h1 : (1 - R.al two) * (1 - ξ) ≤ (1 - Cut.pA m (R.al two) k) * (1 - ξ) :=
    mul_le_mul_of_nonneg_right (by linarith [(Cut.pA_mem (m := m) hα0 k).2]) (by linarith)
  have h2 := h.gap hp hn ((k : ℝ) / m)
  have h3 := Cut.mainLoad_le h.ok hnum hn.hη0 hp hl (k := k) (s := (k : ℝ) / m)
    ⟨div_le_div_of_nonneg_right (by linarith) hm'.le, le_rfl⟩
  have h4 := Cut.loadAt_le h.ok hnum k
  have h5 := Cut.donorLoad_le h.ok hnum k
  change _ ≤ 2 * (Dn.card : ℝ) * (E * (m : ℝ)⁻¹) at h5
  linarith

/-- The lower bound `θ` of the model for the probability that a donor passes a test lies between `θ₀` and `1`. -/
theorem CutData.theta_mem (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) :
    θ₀ ≤ ξ * ((1 - R.al two) * ξ) ^ (2 * B + 2) ∧ ξ * ((1 - R.al two) * ξ) ^ (2 * B + 2) ≤ 1 := by
  obtain ⟨hm', hκ0, hκ1, hz0, hE1, hξ1, hC0, -⟩ := hn.pos
  obtain ⟨hα0, hα1⟩ := h.al_mem hn
  have hη₀ := hn.hη₀
  have hξ0 := hn.hξ0
  have h0 : 0 ≤ (1 - R.al two) * ξ := mul_nonneg (by linarith) hξ0.le
  constructor
  · rw [hn.hθ₀]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hη₀.le hξ0.le) ?_ _) hξ0.le
    exact mul_le_mul_of_nonneg_right (by linarith) hξ0.le
  · have h1 : ((1 - R.al two) * ξ) ^ (2 * B + 2) ≤ 1 := pow_le_one₀ h0 (by nlinarith)
    have h2 := pow_nonneg h0 (2 * B + 2)
    nlinarith

/-- The error in the exponent. -/
def err (m K : ℕ) (η β τ z ξ : ℝ) : ℝ := η * (m + 1) + β * m +
  ((η * ((K + 2) * m) + 2 * (τ * m)) / z + 2 * ξ * (m + 2 * (τ * m)) / z)

/-- The exponent of the greedy theorem for the cut. -/
theorem CutData.cost (hp : IsPotential u v M) (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) (hl : Cut.Laws u v (grid u v m) K η)
    (hg : (∑ i : Fin m, ∑ j : Fin m, grid u v m i j * Real.log (grid u v m i j)) ≤
      (m : ℝ) ^ 2 * (entropy (prodDensity u v) + η)) {G : TModel R.Coord (R.cut K Δ ϱ Dn two).Row
        {d // d ∈ (R.cut K Δ ϱ Dn two).Dn} (Fin m × (Fin (2 * B) → Fin ((K + 2) * m + 1))) m}
    (hG : G = (R.cut K Δ ϱ Dn two).model (grid u v m) (R.al two) ξ ((K + 2) * m) B) :
    G.costE ((K + 2) * m) + G.ent - G.logU ((K + 2) * m) ≤ m * rate (prodDensity u v) T + err m K η β τ z ξ := by
  obtain ⟨hm', hκ0, hκ1, hz0, hE1, hξ1, hC0, -⟩ := hn.pos
  have h1 : (numDegree T 1 : ℝ) ≤ m := hn.hℓ.trans (by nlinarith [hn.hη₀])
  have hcost := Cut.cost_le_rate h.ok (h.num hp hn) hn.hη0 hp hl hz0 (h.gap hp hn) hg
    hp.minimizer.admissible.entropy_nonneg hn.hβ (h.al_cases hm') (by exact_mod_cast h1)
  rw [hG]
  refine hcost.trans ?_
  have hDn := h.card_Dn_le
  have h3 : (η * ((K + 2) * m : ℕ) + 2 * (Dn.card : ℝ)) / z ≤ (η * ((K + 2) * m) + 2 * (τ * m)) / z := by
    refine div_le_div_of_nonneg_right ?_ hz0.le
    push_cast
    linarith
  have h4 : 2 * ξ * (m + 2 * (Dn.card : ℝ)) / z ≤ 2 * ξ * (m + 2 * (τ * m)) / z := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ?_) hz0.le
    linarith [hn.hξ0]
  change _ + (_ + ((η * ((K + 2) * m : ℕ) + 2 * (Dn.card : ℝ)) / z + 2 * ξ * (m + 2 * (Dn.card : ℝ)) / z)) ≤ _
  rw [err]
  linarith

/-- The greedy theorem for the cut. -/
theorem CutData.greedy (hp : IsPotential u v M) (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) (hl : Cut.Laws u v (grid u v m) K η)
    (hg : (∑ i : Fin m, ∑ j : Fin m, grid u v m i j * Real.log (grid u v m i j)) ≤
      (m : ℝ) ^ 2 * (entropy (prodDensity u v) + η)) (hT : TypedAt C r n₀ δ' m) {G : TModel R.Coord (R.cut K Δ ϱ Dn two).Row
        {d // d ∈ (R.cut K Δ ϱ Dn two).Dn} (Fin m × (Fin (2 * B) → Fin ((K + 2) * m + 1))) m}
    (hG : G = (R.cut K Δ ϱ Dn two).model (grid u v m) (R.al two) ξ ((K + 2) * m) B) :
    ∃ Qs, ∃ a : ℝ, θ₀ * (τ * m / 2) - δ' * m ≤ a ∧ a ≤ m ∧ (m : ℝ) - (G.places Qs).card ≤ δ' * m ∧
      Real.exp (Real.log m.factorial - m * rate (prodDensity u v) T - err m K η β τ z ξ - δ' * m) ≤
        (TModel.Ok.inits G ((K + 2) * m) Qs a).card := by
  obtain ⟨hm', hκ0, hκ1, hz0, hE1, hξ1, hC0, hθ₀0⟩ := hn.pos
  obtain ⟨hθθ, hθ1⟩ := h.theta_mem hn
  have hcost := h.cost hp hn hl hg hG
  have hmod := h.model_ok hp hn hl
  rw [← hG] at hmod
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ξ * ((1 - R.al two) * ξ) ^ (2 * B + 2) := ⟨_, rfl⟩
  rw [← hθ] at hmod hθθ hθ1
  have hJ : (Fintype.card (Fin m × (Fin (2 * B) → Fin ((K + 2) * m + 1))) : ℝ) ≤ (m : ℝ) ^ n₀ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    exact hn.hn₀
  obtain ⟨Qs, hQs, hcount⟩ := hT hmod hθ1 hJ
    (fun c => if ({c} : Finset R.Coord) ⊆ (R.cut K Δ ϱ Dn two).EA then R.al two else 1 - R.al two) fun c k hk1 hk2 => by
      have h1 : k < (K + 2) * m := lt_of_le_of_lt hk2 (by
        have : (K + 2) * m = K * m + m + m := by ring
        omega)
      have h2 : Cut.pA m (R.al two) k = R.al two := by rw [Cut.pA, ite_eq_left ⟨hk1, hk2⟩]
      rw [hG, Cut.pi_eq _ h1, ite_eq_left (Finset.card_singleton c), h2]
  have hcardDn : (Fintype.card {d // d ∈ (R.cut K Δ ϱ Dn two).Dn} : ℝ) = Dn.card := by
    rw [Fintype.card_coe]; rfl
  rw [hcardDn] at hcount
  refine ⟨Qs, _, ?_, ?_, hQs, (Real.exp_le_exp.2 ?_).trans hcount⟩
  · have := mul_le_mul hθθ h.le_card_Dn (div_nonneg (mul_nonneg hn.hτ hm'.le) (by norm_num)) (hθ₀0.trans hθθ)
    linarith
  · have h1 : (Dn.card : ℝ) ≤ m := by
      have h2 : Dn.card ≤ m := (Finset.card_le_univ _).trans_eq R.card_coord
      exact_mod_cast h2
    have h3 : θ * (Dn.card : ℝ) ≤ 1 * Dn.card := mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
    have h4 : 0 ≤ δ' * m := mul_nonneg hn.hδ' hm'.le
    linarith
  · linarith

/-- **The lower bound for one tree with a cut.** -/
theorem core_step (hp : IsPotential u v M) (h : R.CutData F Z K Δ ϱ Dn two lt Y lf τ β) (hB : 1 ≤ B)
    (hF : ∀ v, (F v).card ≤ B) (hZ : ∀ z ∈ Z, m < z)
    (hn : CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c r n₀ w) (hl : Cut.Laws u v (grid u v m) K η)
    (hg : (∑ i : Fin m, ∑ j : Fin m, grid u v m i j * Real.log (grid u v m i j)) ≤
      (m : ℝ) ^ 2 * (entropy (prodDensity u v) + η)) (hT : TypedAt C r n₀ δ' m) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < (Finset.univ.filter fun L => R.Good F Z (R.lab L)).card ∧
      Real.log m.factorial - m * rate (prodDensity u v) T - err m K η β τ z ξ - δ' * m -
          2 * (x * (m + 1) + 2 * w * Real.log x⁻¹) - 4 * w * Real.log c⁻¹ ≤
        Real.log (Finset.univ.filter fun L => R.Good F Z (R.lab L)).card := by
  obtain ⟨hm', hκ0, hκ1, hz0, hE1, hξ1, hC0, hθ₀0⟩ := hn.pos
  have hm1 : 1 ≤ m := by have := hn.hm; omega
  obtain ⟨Qs, a, ha, ham, hQs, hcount⟩ := h.greedy hp hn hl hg hT rfl
  have ha0 : 0 ≤ a := by
    refine le_trans ?_ (hn.hcp.trans ha)
    have := mul_nonneg hn.hc.le hm'.le
    positivity
  have hpa : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le ha0
  have hpm : ⌊a⌋₊ ≤ m := by exact_mod_cast hpa.trans ham
  have hbad : (Cut.bad (R.cut K Δ ϱ Dn two) Qs lt F Y).card + Z.card ≤ w := by
    have h1 := Nat.cast_le (α := ℝ).2 (h.card_bad_le Qs)
    have h2 : ((Finset.univ.filter fun c => (R.cut K Δ ϱ Dn two).rowOf c ∉ Qs).card : ℝ) ≤ δ' * m := by
      have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R.Coord))
        (p := fun c => (R.cut K Δ ϱ Dn two).rowOf c ∈ Qs)
      rw [Finset.card_univ, R.card_coord] at h3
      have h4 : (((((R.cut K Δ ϱ Dn two).model (grid u v m) (R.al two) ξ ((K + 2) * m) B).places Qs).card : ℕ) : ℝ) +
          ((Finset.univ.filter fun c => (R.cut K Δ ϱ Dn two).rowOf c ∉ Qs).card : ℕ) = m := by
        have h5 : (((R.cut K Δ ϱ Dn two).model (grid u v m) (R.al two) ξ ((K + 2) * m) B).places Qs).card =
            (Finset.univ.filter fun c => (R.cut K Δ ϱ Dn two).rowOf c ∈ Qs).card := by
          exact card_filter_inst Finset.univ (fun c => (R.cut K Δ ϱ Dn two).rowOf c ∈ Qs) _ _
        rw [h5]
        exact_mod_cast h3
      linarith
    rw [Nat.cast_add] at h1
    have h3 : ((Cut.bad (R.cut K Δ ϱ Dn two) Qs lt F Y).card : ℝ) + Z.card ≤ w := by
      linarith [h.bad_le, hn.hw]
    exact_mod_cast h3
  obtain ⟨q, hq⟩ : ∃ q, q = ⌈c * m⌉₊ := ⟨_, rfl⟩
  have hq1 : c * m ≤ q := hq ▸ Nat.le_ceil _
  have hq2 : (q : ℝ) < c * m + 1 := hq ▸ Nat.ceil_lt_add_one (mul_nonneg hn.hc.le hm'.le)
  have hqp : q + 64 * B ^ 2 * (10 * w + 1) ≤ ⌊a⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith [hn.hcp]
  have hrep := Cut.card_inits_le h.ok (g := grid u v m) (α := R.al two) (ξ := ξ) (N := (K + 2) * m) (a := a) (Qs := Qs)
    le_rfl hn.hm h.root (lt := lt) h.leaf (fun h1 c hc => by
      change _ ∈ if two then R.leaves else ∅
      rw [ite_eq_left (h.lt_two h1)]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩) hB hF hZ h.lf_spec hpa hpm hbad hqp
  have hsm := card_smallSets_le (Fin (m + 1)) (2 * w) hx hx1
  rw [Fintype.card_fin] at hsm
  obtain ⟨h1, h2⟩ := repair_log hrep hn.hc hm1 hq1 hcount hsm
  refine ⟨h1, le_trans (le_of_eq ?_) h2⟩
  push_cast
  ring

end Rooting

end AntimagicTrees
