/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Donors
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.NearStarMain
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.RateBound

/-!
# The lower bound for trees that are not close to a star

The theorem `main_case` is the first inequality of (A) with an error `δ m`, for large `m` and trees in which at least a
fixed proportion of `m` vertices are not leaves. The lists have at most `B` elements, the forbidden values are larger
than `m`, and the number of forbidden values plus the number of vertices with `F v ≠ {0}` is at most `ε₀ m`.
It combines `core` with the two kinds of donors.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open Filter Topology
open scoped Classical

namespace Rooting

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))} {R : Rooting T}

theorem card_inn : R.inn.card = (Finset.univ.filter fun v => T.degree v ≠ 1).card := by
  refine congrArg Finset.card (Finset.ext fun v => ?_)
  rw [inn, Finset.mem_filter, Finset.mem_filter, R.degree_eq_card_star]

/-- Different vertices that have a leaf among their children have different leaves. -/
theorem card_inn_le : R.inn.card ≤ R.noLeaf.card + numDegree T 1 := by
  have h1 : R.inn ⊆ R.noLeaf ∪ (R.leaves.image fun c => R.par c.1) := by
    intro v hv
    have h2 := (Finset.mem_filter.1 hv).2
    by_cases h3 : ∃ c : R.Coord, R.par c.1 = v ∧ (R.star c.1).card = 1
    · obtain ⟨c, h4, h5⟩ := h3
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩, h4⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩)
  have h2 : R.leaves.card ≤ numDegree T 1 := by
    rw [leaves, numDegree]
    refine Finset.card_le_card_of_injOn (fun c => c.1) (fun c hc => ?_) fun _ _ _ _ h => Subtype.ext h
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [R.degree_eq_card_star]; exact (Finset.mem_filter.1 hc).2⟩)
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_image_le.trans h2) _))

end Rooting

theorem floor_half {τ m : ℝ} (h0 : 0 ≤ τ * m) (h : 2 ≤ τ * m) : (⌊τ * m⌋₊ : ℝ) ≤ τ * m ∧ τ * m / 2 ≤ ⌊τ * m⌋₊ :=
  ⟨Nat.floor_le h0, by linarith [Nat.lt_floor_add_one (τ * m)]⟩

/-- The number of vertices that are not retained is small for large `K`, `Δ` and `m`. -/
theorem notRet_arith {m K Δ ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hK : 8 ≤ ν * K) (hΔ : 8 ≤ ν * Δ) (hK0 : 0 < K) (hΔ0 : 0 < Δ)
    (hm : 2 ≤ ν * m) (hm0 : 0 ≤ m) : 1 + 2 * m / K + (m + 1) / Δ ≤ ν * m := by
  have h1 : 2 * m / K ≤ ν * m / 4 := by
    rw [div_le_iff₀ hK0]
    nlinarith
  have h2 : (m + 1) / Δ ≤ ν * (m + 1) / 8 := by
    rw [div_le_iff₀ hΔ0]
    nlinarith
  linarith

variable {u v : ℝ → ℝ} {M : ℝ}

/-- **The lower bound for the trees that are not close to a star.** -/
theorem main_case (hp : IsPotential u v M) {B : ℕ} (hB : 1 ≤ B) {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∀ (F : Fin (m + 1) → Finset ℕ) (Z : Finset ℕ), (∀ v, (F v).card ≤ B) → (∀ z ∈ Z, m < z) →
        (Z.card : ℝ) + (Finset.univ.filter fun v => F v ≠ {0}).card ≤ ε₀ * m →
        2 * η₀ * m ≤ (Finset.univ.filter fun v => T.degree v ≠ 1).card →
        0 < goodCount T F Z ∧
          -(m * rate (prodDensity u v) T) - δ * m ≤ Real.log (goodCount T F Z / m.factorial) := by
  obtain ⟨τ₀, hτ₀, hcore⟩ := core hp hB hδ hη₀ hη₀1
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂, τ₂ = min τ₀ η₀ := ⟨_, rfl⟩
  have t20 : 0 < τ₂ := hτ₂ ▸ lt_min hτ₀ hη₀
  have t21 : τ₂ ≤ η₀ := hτ₂ ▸ min_le_right _ _
  obtain ⟨β₂, b20, hc₂⟩ := hcore τ₂ t20 (hτ₂ ▸ min_le_left _ _)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min (β₂ / 4) (η₀ / 2) := ⟨_, rfl⟩
  have c00 : 0 < c₀ := hc₀ ▸ lt_min (by linarith) (by linarith)
  have c01 : c₀ ≤ β₂ / 4 := hc₀ ▸ min_le_left _ _
  have c02 : c₀ ≤ η₀ / 2 := hc₀ ▸ min_le_right _ _
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁, τ₁ = min τ₀ (c₀ / 2) := ⟨_, rfl⟩
  have t10 : 0 < τ₁ := hτ₁ ▸ lt_min hτ₀ (by linarith)
  have t11 : τ₁ ≤ c₀ / 2 := hτ₁ ▸ min_le_right _ _
  obtain ⟨β₁, b10, hc₁⟩ := hcore τ₁ t10 (hτ₁ ▸ min_le_left _ _)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = min (β₁ / 8) (c₀ / 8) := ⟨_, rfl⟩
  have n0 : 0 < ν := hν ▸ lt_min (by linarith) (by linarith)
  have n1 : ν ≤ β₁ / 8 := hν ▸ min_le_left _ _
  have n2 : ν ≤ c₀ / 8 := hν ▸ min_le_right _ _
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈8 / ν⌉₊ := ⟨_, rfl⟩
  have hK8 : 8 ≤ ν * K := by
    have h1 : 8 / ν ≤ K := hK ▸ Nat.le_ceil _
    rw [div_le_iff₀ n0] at h1
    linarith
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hK8; linarith
    · exact h
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = min (β₁ / 8) η₀ := ⟨_, rfl⟩
  have e0 : 0 < η₁ := hη₁ ▸ lt_min (by linarith) hη₀
  have e1 : η₁ ≤ β₁ / 8 := hη₁ ▸ min_le_left _ _
  have e2 : η₁ ≤ η₀ := hη₁ ▸ min_le_right _ _
  obtain ⟨m₁, hm₁⟩ := hc₁ K K hK0 η₁ e0
  obtain ⟨m₂, hm₂⟩ := hc₂ K K hK0 η₁ e0
  refine ⟨ν, n0, m₁ + m₂ + ⌈2 / ν⌉₊ + ⌈2 / τ₁⌉₊ + ⌈2 / τ₂⌉₊ + 1, fun m hm T hT F Z hF hZ hsp hin => ?_⟩
  have ce : ∀ y : ℝ, 0 < y → ⌈2 / y⌉₊ ≤ m → 2 ≤ y * m := fun y hy h => by
    have h1 : 2 / y ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast h)
    rw [div_le_iff₀ hy] at h1
    linarith
  have a1 := ce ν n0 (by omega)
  have a2 := ce τ₁ t10 (by omega)
  have a3 := ce τ₂ t20 (by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have mm : ∀ {x y : ℝ}, x ≤ y → x * m ≤ y * m := fun h => mul_le_mul_of_nonneg_right h hm'.le
  -- a root that is not a leaf
  obtain ⟨r, hr⟩ : (Finset.univ.filter fun v => T.degree v ≠ 1).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) < 2 * η₀ * m := by positivity
    exact_mod_cast h1.trans_le hin
  obtain ⟨R, hR⟩ := exists_rooting hT r
  have hroot : (R.star R.root).card ≠ 1 := by
    rw [hR, ← R.degree_eq_card_star]
    exact (Finset.mem_filter.1 hr).2
  obtain ⟨ϱ, hϱ, hres⟩ := R.exists_residue hK0
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hNR : ((R.notRet K K ϱ).card : ℝ) ≤ ν * m :=
    (Rooting.card_notRet_le hT hK0 hK0 hres).trans (notRet_arith n0 (by linarith) hK8 hK8 hK0' hK0' a1 hm'.le)
  have hinn : (R.inn.card : ℝ) = (Finset.univ.filter fun v => T.degree v ≠ 1).card := by rw [Rooting.card_inn]
  rw [← hinn] at hin
  have hℓ : (numDegree T 1 : ℝ) ≤ (1 - η₀) * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1)))) (p := fun v => T.degree v = 1)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (numDegree T 1 : ℝ) + R.inn.card = m + 1 := by
      rw [hinn, numDegree]
      exact_mod_cast h1
    have h3 := mm (by linarith : ν ≤ η₀)
    linarith
  have hZ0 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ (Finset.univ.filter fun v => F v ≠ {0}).card := Nat.cast_nonneg _
  have q1 := mm n1
  have q2 := mm n2
  have q3 := mm c01
  have q4 := mm c02
  by_cases hcase : (R.noLeaf.card : ℝ) ≤ c₀ * m
  · obtain ⟨f1, f2⟩ := floor_half (by linarith) a3
    have q5 := mm t21
    obtain ⟨Dn, Y, lf, hcd⟩ := Rooting.cutData_leaf (F := F) (Z := Z) hroot hϱ f1 f2 (by
      have h1 : ((⌊τ₂ * m⌋₊ : ℕ) : ℝ) + (R.noLeaf.card + (R.notRet K K ϱ).card) ≤ R.inn.card := by linarith
      exact_mod_cast h1) (β := β₂) (by linarith)
    refine hm₂ m (by omega) T R F Z ϱ Dn True True Y lf hF hZ hℓ (fun _ => ?_) hcd
    have h1 : (R.inn.card : ℝ) ≤ R.noLeaf.card + numDegree T 1 := by exact_mod_cast R.card_inn_le
    have h2 := mm e2
    linarith
  · obtain ⟨f1, f2⟩ := floor_half (by linarith) a2
    have q5 := mm t11
    push Not at hcase
    obtain ⟨Dn, Y, lf, hcd⟩ := Rooting.cutData_inner (F := F) (Z := Z) hroot hϱ f1 f2 (by
      have h1 : ((⌊τ₁ * m⌋₊ : ℕ) : ℝ) + 2 * (R.notRet K K ϱ).card ≤ R.noLeaf.card := by linarith
      exact_mod_cast h1) (η₁ * m ≤ numDegree T 1) (β := β₁) (by
        have h2 := mm e1
        split_ifs with h1
        · linarith
        · push Not at h1; linarith)
    exact hm₁ m (by omega) T R F Z ϱ Dn _ False Y lf hF hZ hℓ id hcd

end AntimagicTrees
