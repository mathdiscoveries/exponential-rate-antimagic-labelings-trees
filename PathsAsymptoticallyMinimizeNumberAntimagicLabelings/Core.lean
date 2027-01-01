/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.CoreStep

/-!
# The lower bound for trees with a cut, with an error `δ m`

The constants of the lower bound are chosen in the order `δ`, `η₀`, `τ`, `β`, `K`, `Δ`, `η₁`, and the number of
edges is large compared with all of them.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- All errors together are at most `δ m`. -/
theorem err_total {m δ z ξ τ η β δ' x w K Lx Lc : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ) (hz : 0 < z) (hξ0 : 0 ≤ ξ) (hτ1 : τ ≤ 1)
    (hξ : ξ ≤ z * δ / 96) (hτ : τ ≤ z * δ / 64) (hη0 : 0 ≤ η) (hη : η ≤ δ / 32) (hηK : η * (K + 2) ≤ δ * z / 16)
    (hβ0 : 0 ≤ β) (hβ : β ≤ δ / 16) (hδ' : δ' ≤ δ / 16) (hx0 : 0 ≤ x) (hx : x ≤ δ / 64) (hw : w ≤ 3 * β * m)
    (hLx : 0 ≤ Lx) (hLc : 0 ≤ Lc) (hβL : β * (1 + Lx + Lc) ≤ δ / 512) :
    (η * (m + 1) + β * m + ((η * ((K + 2) * m) + 2 * (τ * m)) / z + 2 * ξ * (m + 2 * (τ * m)) / z)) + δ' * m +
      2 * (x * (m + 1) + 2 * w * Lx) + 4 * w * Lc ≤ δ * m := by
  have h1 : η * (m + 1) ≤ δ / 16 * m := by nlinarith
  have h2 : β * m ≤ δ / 16 * m := by nlinarith
  have h3 : (η * ((K + 2) * m) + 2 * (τ * m)) / z ≤ δ / 16 * m + δ / 32 * m := by
    rw [div_le_iff₀ hz]
    have h4 := mul_le_mul_of_nonneg_right hηK (by linarith : 0 ≤ m)
    have h5 := mul_le_mul_of_nonneg_right hτ (by linarith : 0 ≤ m)
    nlinarith
  have h4 : 2 * ξ * (m + 2 * (τ * m)) / z ≤ δ / 16 * m := by
    rw [div_le_iff₀ hz]
    have h5 : m + 2 * (τ * m) ≤ 3 * m := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 2 * ξ)
    have h7 := mul_le_mul_of_nonneg_right hξ (by linarith : 0 ≤ m)
    nlinarith
  have h5 : δ' * m ≤ δ / 16 * m := by nlinarith
  have h6 : x * (m + 1) ≤ δ / 32 * m := by nlinarith
  have h7 : w * (Lx + Lc) ≤ 3 * (δ / 512) * m := by
    have h8 := mul_le_mul_of_nonneg_right hw (add_nonneg hLx hLc)
    have h9 := mul_le_mul_of_nonneg_right hβL (by linarith : 0 ≤ m)
    have h10 : 0 ≤ β * m := by positivity
    nlinarith
  have h8 : 0 < δ * m := by positivity
  nlinarith

/-- The number of tests is at most a power of `m`. -/
theorem card_tests_le {K B m : ℕ} (h : K + 3 ≤ m) : m * ((K + 2) * m + 1) ^ (2 * B) ≤ m ^ (4 * B + 1) := by
  have h4 : (K + 2) * m + 1 ≤ m ^ 2 := by
    have h5 : (K + 3) * m ≤ m * m := Nat.mul_le_mul_right _ h
    have h6 : (K + 3) * m = (K + 2) * m + m := by ring
    rw [pow_two]
    omega
  calc _ ≤ m * (m ^ 2) ^ (2 * B) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)
    _ = m ^ (4 * B + 1) := by ring

/-- There are more donors than the exchanges can use up. -/
theorem donors_arith {B c m θ₀ τ β δ' w : ℝ} (hc : c = θ₀ * τ / 16) (hm : 0 ≤ m) (hβ : 0 ≤ β) (hδ : δ' ≤ c)
    (hβ2 : 2560 * B ^ 2 * β ≤ c) (hw : w ≤ 3 * β * m) (h : 2 + 64 * B ^ 2 ≤ c * m) :
    (c * m + 1) + 64 * B ^ 2 * (10 * w + 1) + 1 ≤ θ₀ * (τ * m / 2) - δ' * m := by
  have h4 : θ₀ * (τ * m / 2) = 8 * (c * m) := by rw [hc]; ring
  have h5 : δ' * m ≤ c * m := mul_le_mul_of_nonneg_right hδ hm
  have h6 : 64 * B ^ 2 * (10 * w) ≤ c * m := by
    have h7 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 640 * B ^ 2)
    have h8 := mul_le_mul_of_nonneg_right hβ2 hm
    have h9 : 0 ≤ B ^ 2 * (β * m) := by positivity
    linarith
  rw [h4]
  have h10 := sq_nonneg B
  linarith

variable {u v : ℝ → ℝ} {M : ℝ}

/-- **The lower bound for all large trees with a cut.** -/
theorem core (hp : IsPotential u v M) {B : ℕ} (hB : 1 ≤ B) {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ β : ℝ, 0 < β ∧ ∀ K Δ : ℕ, 1 ≤ K → ∀ η₁ : ℝ, 0 < η₁ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))) (R : Rooting T) (F : Fin (m + 1) → Finset ℕ)
        (Z : Finset ℕ) (ϱ : ℕ) (Dn : Finset R.Coord) (two lt : Prop) (Y : Finset (Fin (m + 1))) (lf : Fin (m + 1) → R.Coord),
        (∀ v, (F v).card ≤ B) → (∀ z ∈ Z, m < z) → (numDegree T 1 : ℝ) ≤ (1 - η₀) * m →
        (two → η₁ * m ≤ numDegree T 1) → R.CutData F Z K Δ ϱ Dn two lt Y lf τ β →
        0 < goodCount T F Z ∧
          -(m * rate (prodDensity u v) T) - δ * m ≤ Real.log (goodCount T F Z / m.factorial) := by
  have hM : 0 ≤ M := (abs_nonneg (u 0)).trans (hp.abs_u_le 0)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 - max (1 - Real.exp (-M)) (3 / 4) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    have : max (1 - Real.exp (-M)) (3 / 4) < 1 := max_lt (by linarith [Real.exp_pos (-M)]) (by norm_num)
    linarith
  have hκ1 : κ ≤ 1 / 4 := by rw [hκ]; linarith [le_max_right (1 - Real.exp (-M)) (3 / 4 : ℝ)]
  obtain ⟨z, hz⟩ : ∃ z, z = η₀ * κ / 8 := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (3 * M) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = min (κ / 2) (z * δ / 96) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by rw [hξ]; exact lt_min (by positivity) (by positivity)
  have hξ1 : ξ ≤ κ / 2 := hξ ▸ min_le_left _ _
  have hξ2 : ξ ≤ z * δ / 96 := hξ ▸ min_le_right _ _
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ = ξ * (η₀ * ξ) ^ (2 * B + 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ₀ := by rw [hθ₀]; positivity
  have hθ1 : θ₀ ≤ 1 := by
    rw [hθ₀]
    have h1 : (η₀ * ξ) ^ (2 * B + 2) ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
    have h2 : 0 < (η₀ * ξ) ^ (2 * B + 2) := by positivity
    nlinarith
  refine ⟨min 1 (min (z / (2 * E)) (z * δ / 64)), by positivity, fun τ hτ hττ => ?_⟩
  have hτ1 : τ ≤ 1 := hττ.trans (min_le_left _ _)
  have hτ2 : 2 * τ * E ≤ z := by
    have h1 := hττ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hτ3 : τ ≤ z * δ / 64 := hττ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c, hc⟩ : ∃ c, c = θ₀ * τ / 16 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by rw [hc]; nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = min 1 (δ / 64) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := hx ▸ min_le_left _ _
  have hx2 : x ≤ δ / 64 := hx ▸ min_le_right _ _
  have hLx : 0 ≤ Real.log x⁻¹ := Real.log_nonneg ((one_le_inv₀ hx0).2 hx1)
  have hLc : 0 ≤ Real.log c⁻¹ := Real.log_nonneg ((one_le_inv₀ hc0).2 hc1)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨β, hβ⟩ : ∃ β, β = min (δ / 16) (min (c / (2560 * B ^ 2)) (δ / 512 / (1 + Real.log x⁻¹ + Real.log c⁻¹))) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hβ1 : β ≤ δ / 16 := hβ ▸ min_le_left _ _
  have hβ2 : 2560 * B ^ 2 * β ≤ c := by
    have h1 : β ≤ c / (2560 * B ^ 2) := hβ ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hβ3 : β * (1 + Real.log x⁻¹ + Real.log c⁻¹) ≤ δ / 512 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hβ ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β, hβ0, fun K Δ hK η₁ hη₁ => ?_⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min β (min c (δ / 16)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ' := by rw [hδ']; positivity
  have hδ1 : δ' ≤ β := hδ' ▸ min_le_left _ _
  have hδ2 : δ' ≤ c := hδ' ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ' ≤ δ / 16 := hδ' ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη⟩ : ∃ η, η = min z (min (δ / 32) (δ * z / 16 / (K + 2))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ z := hη ▸ min_le_left _ _
  have hη2 : η ≤ δ / 32 := hη ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η * (K + 2) ≤ δ * z / 16 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hη ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = (K + 1) ^ Δ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((K + 2 : ℕ) : ℝ) + E ^ r₀ + r₀ + η₁⁻¹ + 2 * η₀⁻¹ := ⟨_, rfl⟩
  have k1 : (1 : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 2)
  have k2 : 0 < E ^ r₀ := by positivity
  have k3 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have k4 : 0 < η₁⁻¹ := by positivity
  have k5 : 0 < 2 * η₀⁻¹ := by positivity
  obtain ⟨m₁, h1⟩ := TModel.typed_main C (4 * r₀ + 2 * B + 2) (4 * B + 1) δ' (by linarith) (by omega) hδ0
  obtain ⟨m₂, h2⟩ := hp.exists_laws K hη0
  obtain ⟨m₃, h3⟩ := hp.grid_entropy hη0
  refine ⟨m₁ + m₂ + m₃ + 2 + ⌈z⁻¹⌉₊ + ⌈β⁻¹⌉₊ + (K + 3) + ⌈(2 + 64 * B ^ 2) / c⌉₊, fun m hm T R F Z ϱ Dn two lt Y lf hF hZ
    hℓ htwo hcd => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm' : (0 : ℝ) < m := by linarith
  have ce : ∀ y : ℝ, ⌈y⌉₊ ≤ m → y ≤ m := fun y hy => (Nat.le_ceil y).trans (by exact_mod_cast hy)
  have a1 := ce z⁻¹ (by omega)
  have a2 := ce β⁻¹ (by omega)
  have a3 := ce ((2 + 64 * B ^ 2) / c) (by omega)
  have b2 : 1 ≤ β * m := by
    rw [inv_le_iff_one_le_mul₀ hβ0] at a2
    linarith
  have b3 : 2 + 64 * (B : ℝ) ^ 2 ≤ c * m := by
    rw [div_le_iff₀ hc0] at a3
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = ⌈2 * β * m⌉₊ := ⟨_, rfl⟩
  have hw1 : 2 * β * m ≤ w := hw ▸ Nat.le_ceil _
  have hw2 : (w : ℝ) ≤ 3 * β * m := by
    have h4 : (w : ℝ) < 2 * β * m + 1 := hw ▸ Nat.ceil_lt_add_one (by positivity)
    linarith
  have hn : Rooting.CoreNum T K Δ B two M τ β κ ξ η₀ η₁ z η δ' E C θ₀ c (4 * r₀ + 2 * B + 2) (4 * B + 1) w := by
    refine ⟨by omega, hK, hκ, hE, hM, hξ0, hξ1, hη₀, hη₀1, hz, ?_, hη0.le, hη1, hτ2, hℓ, htwo, hη₁, by linarith,
      by rw [← hr₀]; linarith, by rw [← hr₀]; linarith, by linarith, by linarith, by rw [hr₀], ?_, hθ₀, hβ0.le, hτ.le, ?_, hc0,
      ?_, hδ0.le⟩
    · rw [one_div]
      exact inv_le_of_inv_le₀ hz0 a1
    · exact_mod_cast card_tests_le (B := B) (by omega : K + 3 ≤ m)
    · exact (mul_le_mul_of_nonneg_right (by linarith : β + δ' ≤ 2 * β) hm'.le).trans hw1
    · exact donors_arith hc hm'.le hβ0.le hδ2 hβ2 hw2 b3
  have hT : TypedAt C (4 * r₀ + 2 * B + 2) (4 * B + 1) δ' m := by
    intro I Q Dn J _ _ _ _ N G θ h4 h5 h6 pc h7
    exact h1 m (by omega) h4 h5 h6 pc h7
  obtain ⟨g1, g2⟩ := R.core_step hp hcd hB hF hZ hn (h2 m (by omega) hm1) (h3 m (by omega) hm1) hT hx0 hx1
  have hgc : goodCount T F Z = (Finset.univ.filter fun L => R.Good F Z (R.lab L)).card := by
    rw [R.goodCount_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hgc] at g1 g2
  refine ⟨g1, ?_⟩
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [Real.log_div (by exact_mod_cast g1.ne') hf]
  have h4 := err_total (K := K) hm1' hδ hz0 hξ0.le hτ1 hξ2 hτ3 hη0.le hη2 hη3 hβ0.le hβ1 hδ3 hx0.le hx2 hw2 hLx hLc hβ3
  rw [Rooting.err] at g2
  linarith

end AntimagicTrees
