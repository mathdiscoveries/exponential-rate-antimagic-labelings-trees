/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.CostIneq
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeLoad
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedGood

/-!
# The cost of the typed model of a tree

The exponent of the typed model of a tree is at most `m` times the rate, up to a small multiple of `m` (the comparison
of (6.1) with `G(T)` in Section 8 of the written proof): `costE - logU` is a sum of the costs of the loads at the
integers, and `ent` is a sum over the retained vertices of degree two.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory
open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

namespace Cut

variable {R : Rooting T} {G : R.Cut} {K r₀ : ℕ} {g : Fin m → Fin m → ℝ} {α ξ : ℝ} {N B : ℕ} {E C : ℝ} {r : ℕ}

/-- The probability that `k` has the type of a sum. -/
theorem prAt_U {k : ℕ} (hk : k < N) :
    prAt N (G.model g α ξ N B).pr k Ty.U = (1 - pA m α k) * (1 - ξ) := by
  rw [prAt, ite_eq_left hk]
  rfl

theorem costE_eq : (G.model g α ξ N B).costE N = ∑ k ∈ Finset.range N, (1 - pA m α k) * (1 - ξ) *
    D (((1 - pA m α k) * (1 - ξ))⁻¹ * loadAt G g α ξ N B k) := by
  rw [TModel.costE, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single Ty.U]
  · rw [target_sum k k.2, ite_eq_left rfl]
    rfl
  · intro t _ ht
    rw [target_sum k k.2, ite_eq_right ht, D_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The term `logU` sorted by the values of the sums. -/
theorem logU_eq (h : G.Ok K r₀) (hK : 1 ≤ K) (hN : K * m < N) :
    (G.model g α ξ N B).logU N = ∑ k ∈ Finset.range N, loadAt G g α ξ N B k * Real.log ((1 - pA m α k) * (1 - ξ)) := by
  simp only [loadAt, Finset.sum_mul]
  rw [Finset.sum_comm, TModel.logU]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases h1 : p.1.card = 1
  · simp [model, h1]
  · have h2 : (G.model g α ξ N B).lab p = false := by simp [model, h1]
    simp only [h1, h2, ite_true, ite_false]
    simp only [mul_comm _ (Real.log _), ← uE_mul_left]
    rw [← uE_sum]
    congr 1
    funext X
    have h3 : pv p X ∈ Finset.range N := Finset.mem_range.2 ((pv_form_lt h hK hN hp X).trans_lt hN)
    rw [Finset.sum_eq_single_of_mem _ h3 fun k _ hk => by rw [ite_eq_right fun h' => hk h'.symm, mul_zero, mul_zero],
      ite_eq_left rfl, mul_one, pi_eq p (Finset.mem_range.1 h3), ite_eq_right h1]

theorem costE_sub_logU (h : G.Ok K r₀) (hK : 1 ≤ K) (hN : K * m < N)
    (hq : ∀ k < N, 0 < (1 - pA m α k) * (1 - ξ)) (hW : ∀ k < N, loadAt G g α ξ N B k < (1 - pA m α k) * (1 - ξ)) :
    (G.model g α ξ N B).costE N - (G.model g α ξ N B).logU N =
      ∑ k ∈ Finset.range N, costFn ((1 - pA m α k) * (1 - ξ)) (loadAt G g α ξ N B k) := by
  rw [costE_eq, logU_eq h hK hN, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k hk => costFn_eq (hq k (Finset.mem_range.1 hk)) (hW k (Finset.mem_range.1 hk))

theorem loadAt_nonneg (hn : Num G K r₀ g α ξ N B E C r) (k : ℕ) : 0 ≤ loadAt G g α ξ N B k := by
  refine Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact le_rfl
  · refine uE_nonneg hn.one_le_m fun X => mul_nonneg ?_ (by split_ifs <;> norm_num)
    exact Finset.prod_nonneg fun v _ => (fac_pos hn v X).le

/-- The cost at one integer. The numbers `W`, `e`, `w`, `η` are the load, the part of the load from the donors,
the value of the limit function and the error in the laws. -/
theorem term_le {p ξ W w e η z : ℝ} (hz : 0 < z) (hp : p ≤ 1) (hp0 : 0 ≤ p) (hξ : 0 ≤ ξ) (hW : 0 ≤ W) (hw : 0 ≤ w)
    (hη : 0 ≤ η) (he : 0 ≤ e) (hWw : W ≤ w + η + e) (h : w + η + e + z ≤ p * (1 - ξ)) :
    costFn (p * (1 - ξ)) W ≤ costFn p w + ((η + e) / z + 2 * ξ * W / z) := by
  have h0 : p * (1 - ξ) ≤ p := by nlinarith
  have h1 := costFn_shift (p := p) hz hW h0 (by linarith)
  have h2 := (costFn_step (p := p) (W := W) (e := w + η + e - W) hz (by linarith) (by linarith) (by linarith)).1
  have h3 := (costFn_step (p := p) (W := w) (e := η + e) hz (by linarith) (by linarith) (by linarith)).2
  rw [show W + (w + η + e - W) = w + (η + e) by ring] at h2
  have h4 : 2 * (p - p * (1 - ξ)) * W / z ≤ 2 * ξ * W / z := by
    refine div_le_div_of_nonneg_right ?_ hz.le
    have : 0 ≤ ξ * W := mul_nonneg hξ hW
    nlinarith
  linarith

variable {u w : ℝ → ℝ} {η M z : ℝ}

/-- The sum of the costs of the loads is at most `m` times the two integrals of the rate, up to the errors. -/
theorem sum_cost_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (hη : 0 ≤ η) (hp : IsPotential u w M)
    (hl : Laws u w g K η) (hz : 0 < z)
    (hgap : ∀ s, load (prodDensity u w) T s + η + 2 * G.Dn.card * (E * (m : ℝ)⁻¹) + z ≤ (1 - α) * (1 - ξ)) :
    ∑ k ∈ Finset.range N, costFn ((1 - pA m α k) * (1 - ξ)) (loadAt G g α ξ N B k) ≤
      m * ((∫ s in (0 : ℝ)..1, (D (α + load (prodDensity u w) T s) - D α)) +
        ∫ s in Set.Ioi (1 : ℝ), D (load (prodDensity u w) T s)) +
      ((η * N + 2 * G.Dn.card) / z + 2 * ξ * (m + 2 * G.Dn.card) / z) := by
  have hm := hn.one_le_m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hα0 := hn.α_nonneg
  obtain ⟨W, hW⟩ : ∃ W, W = loadAt G g α ξ N B := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = load (prodDensity u w) T := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = donorLoad G g := ⟨_, rfl⟩
  have hf0 : ∀ s, 0 ≤ f s := fun s => hf ▸ load_nonneg T hp s
  have hfc : Continuous f := hf ▸ continuous_load T hp
  have hW0 : ∀ k, 0 ≤ W k := fun k => hW ▸ loadAt_nonneg hn k
  have he0 : ∀ k, 0 ≤ e k := fun k => he ▸ donorLoad_nonneg hn k
  have hf1 : ∀ s, f s < 1 - α := fun s => by
    have h1 := hgap s
    have h2 : 0 ≤ 2 * (G.Dn.card : ℝ) * (E * (m : ℝ)⁻¹) := by have := hn.one_le_E; positivity
    have h3 : (1 - α) * (1 - ξ) ≤ 1 - α := by nlinarith [hn.α_lt, hn.ξ_pos]
    rw [← hf] at h1
    linarith
  -- the cost at one integer
  have key : ∀ k : ℕ, ∀ s ∈ Set.Icc (((k : ℝ) - 1) / m) ((k : ℝ) / m),
      costFn ((1 - pA m α k) * (1 - ξ)) (W k) ≤ costFn (1 - pA m α k) (f s) +
        ((η + e k) / z + 2 * ξ * W k / z) := by
    intro k s hs
    obtain ⟨h1, h2⟩ := pA_mem (m := m) hα0 k
    have h3 : (1 - α) * (1 - ξ) ≤ (1 - pA m α k) * (1 - ξ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [hn.ξ_lt])
    have h4 := donorLoad_le h hn k
    have h5 := mainLoad_le h hn hη hp hl hs
    have h6 := loadAt_le h hn k
    have h7 := hgap s
    rw [← hf] at h5 h7
    rw [← he] at h4 h6
    rw [← hW] at h6
    exact term_le hz (by linarith) (by linarith [hn.α_lt]) hn.ξ_pos.le (hW0 k) (hf0 s) hη (he0 k) (by linarith)
      (by linarith)
  obtain ⟨n, hNn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hn.N_gt; omega⟩
  have hmn : m ≤ n := by
    have h1 := hn.N_gt
    have h2 := Nat.le_mul_of_pos_left m hn.one_le_K
    omega
  obtain ⟨er, her⟩ : ∃ er : ℕ → ℝ, er = fun k => (η + e k) / z + 2 * ξ * W k / z := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k => costFn ((1 - pA m α k) * (1 - ξ)) (W k) := ⟨_, rfl⟩
  have hcast : ∀ i : ℕ, ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m),
      x ∈ Set.Icc ((((i + 1 : ℕ) : ℝ) - 1) / m) (((i + 1 : ℕ) : ℝ) / m) := fun i x hx => by
    rwa [show ((i + 1 : ℕ) : ℝ) - 1 = i by push_cast; ring]
  have k0 : c 0 ≤ er 0 := by
    have h1 := key 0 (-1 / m) ⟨by simp, by
      rw [div_le_div_iff_of_pos_right hm']; norm_num⟩
    have h2 : f (-1 / m) = 0 := by
      rw [hf]
      refine load_eq_zero T hp fun h3 => ?_
      have : (-1 : ℝ) / m < 0 := div_neg_of_neg_of_pos (by norm_num) hm'
      linarith [h3.1]
    have h3 : pA m α 0 = 0 := by simp [pA]
    rw [h2, h3, costFn_one_sub] at h1
    rw [hc, her]
    simp only [h3]
    simpa using h1
  have k1 : ∀ i, 0 ≤ i → i < m → ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m),
      c (i + 1) - er (i + 1) ≤ D (α + f x) - D α := by
    intro i _ hi x hx
    have h1 := key (i + 1) x (hcast i x hx)
    have h3 : pA m α (i + 1) = α := by rw [pA, ite_eq_left ⟨by omega, by omega⟩]
    rw [h3, costFn_one_sub] at h1
    rw [hc, her]
    simp only [h3]
    linarith
  have k2 : ∀ i, m ≤ i → i < n → ∀ x ∈ Set.Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m),
      c (i + 1) - er (i + 1) ≤ D (f x) := by
    intro i hi _ x hx
    have h1 := key (i + 1) x (hcast i x hx)
    have h3 : pA m α (i + 1) = 0 := by rw [pA, ite_eq_right (by omega)]
    rw [h3, costFn_one_sub, D_zero, zero_add, sub_zero] at h1
    rw [hc, her]
    simp only [h3]
    linarith
  have hD : Continuous fun s => D (f s) := continuous_D.comp hfc
  have s1 := sum_Ico_le_integral hm (f := fun s => D (α + f s) - D α)
    ((continuous_D.comp (continuous_const.add hfc)).sub continuous_const) (fun i => c (i + 1) - er (i + 1)) (Nat.zero_le m) k1
  have s2 := sum_Ico_le_integral hm hD (fun i => c (i + 1) - er (i + 1)) hmn k2
  rw [Nat.cast_zero, zero_div, div_self hm'.ne'] at s1
  rw [div_self hm'.ne'] at s2
  have s3 : ∫ x in (1 : ℝ)..((n : ℝ) / m), D (f x) ≤ ∫ s in Set.Ioi (1 : ℝ), D (f s) := by
    rw [intervalIntegral.integral_of_le (by rw [le_div_iff₀ hm']; exact_mod_cast (by omega : 1 * m ≤ n))]
    refine setIntegral_mono_set (hf ▸ integrable_D_load T hp).integrableOn ?_ Set.Ioc_subset_Ioi_self.eventuallyLE
    exact Filter.Eventually.of_forall fun s => D_nonneg (by linarith [hf1 s])
  have s4 : ∑ k ∈ Finset.range N, c k - ∑ k ∈ Finset.range N, er k =
      (c 0 - er 0) + (∑ i ∈ Finset.Ico 0 m, (c (i + 1) - er (i + 1)) + ∑ i ∈ Finset.Ico m n, (c (i + 1) - er (i + 1))) := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn, ← Finset.range_eq_Ico, ← Finset.sum_sub_distrib, hNn,
      Finset.sum_range_succ']
    ring
  have s5 : ∑ k ∈ Finset.range N, er k ≤ (η * N + 2 * G.Dn.card) / z + 2 * ξ * (m + 2 * G.Dn.card) / z := by
    have h1 := sum_donorLoad_le h hn (Finset.range N)
    have h2 := sum_mainLoad_le h hn (Finset.range N)
    have h3 : ∑ k ∈ Finset.range N, W k ≤ m + 2 * G.Dn.card := by
      refine (Finset.sum_le_sum fun k _ => (congrFun hW k).trans_le (loadAt_le h hn k)).trans ?_
      rw [Finset.sum_add_distrib]
      linarith
    rw [← he] at h1
    rw [her, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (N : ℝ) η]
    refine add_le_add (div_le_div_of_nonneg_right (by linarith) hz.le) (div_le_div_of_nonneg_right ?_ hz.le)
    exact mul_le_mul_of_nonneg_left h3 (by linarith [hn.ξ_pos])
  have s6 := mul_le_mul_of_nonneg_left s3 hm'.le
  rw [← hf, ← hW]
  have s7 : ∑ k ∈ Finset.range N, costFn ((1 - pA m α k) * (1 - ξ)) (W k) = ∑ k ∈ Finset.range N, c k := by rw [hc]
  rw [s7, mul_add]
  linarith

/-- The entropy term is a sum over the retained vertices of degree two. -/
theorem ent_le (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (hI : 0 ≤ η)
    (hg : (∑ i : Fin m, ∑ j : Fin m, g i j * Real.log (g i j)) ≤ (m : ℝ) ^ 2 * η) :
    (G.model g α ξ N B).ent ≤ numDegree T 2 * η := by
  have hm := hn.one_le_m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ q : G.Row, uE (fun X => (G.model g α ξ N B).Φ q X * Real.log ((G.model g α ξ N B).Φ q X)) ≤
      (G.twosAt q.1).card * η := by
    intro q
    have h2 : (fun X => (G.model g α ξ N B).Φ q X * Real.log ((G.model g α ξ N B).Φ q X)) = fun X =>
        ∑ v ∈ G.twosAt q.1, (∏ v ∈ G.twosAt q.1, R.fac G.ch g v X) * Real.log (R.fac G.ch g v X) := by
      funext X
      rw [model_Φ, Real.log_prod fun v _ => (fac_pos hn v X).ne', Finset.mul_sum]
    rw [h2, uE_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
    obtain ⟨hv1, hv2, hv3⟩ := mem_twosAt.1 hv
    have hpar := h.ch_par v hv1 hv2
    have hne : v ≠ G.ch v := fun h' => by
      have := depth_ch hpar
      rw [← h'] at this
      omega
    rw [peel_star hm hn.row hn.col (G.twosAt q.1)
      (fun v hv => h.ch_par v (mem_twosAt.1 hv).1 (mem_twosAt.1 hv).2.1) v
      (fun X => Real.log (R.fac G.ch g v X)) fun c hc => ?_]
    · simp only [hv, ite_true]
      have h3 := uE_two (I := R.Coord) hm hne fun i j => g i j * Real.log (g i j)
      refine (le_of_eq h3).trans ?_
      calc _ ≤ (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ((m : ℝ) ^ 2 * η)) := by gcongr
        _ = η := by field_simp
    · intro X t
      have h3 : c ≠ v := fun h' => hc (h' ▸ mem_star_self v)
      have h4 : c ≠ G.ch v := fun h' => hc (h' ▸ R.mem_star.2 (Or.inr hpar))
      exact congrArg Real.log (free_fac (g := g) h3 h4 X t)
  rw [TModel.ent]
  refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hI
  have h2 : ∑ q : G.Row, (G.twosAt q.1).card = (G.S.filter fun v => (R.star v.1).card = 2).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := G.rowOf) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ => congrArg Finset.card ?_
    ext v
    rw [mem_twosAt, Finset.mem_filter, Finset.mem_filter, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
  have h3 : (G.S.filter fun v => (R.star v.1).card = 2).card ≤ numDegree T 2 := by
    rw [numDegree]
    refine Finset.card_le_card_of_injOn (fun v => v.1) (fun v hv => ?_) fun a _ b _ hab => Subtype.ext hab
    have := (Finset.mem_filter.1 hv).2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [R.degree_eq_card_star]; exact this
  exact_mod_cast h2.trans_le h3

/-- The exponent of the typed model is at most `m` times the rate, up to the errors. The type `A` is used for all labels at
leaves, or for no label. -/
theorem cost_le_rate (h : G.Ok K r₀) (hn : Num G K r₀ g α ξ N B E C r) (hη : 0 ≤ η) (hp : IsPotential u w M)
    (hl : Laws u w g K η) (hz : 0 < z)
    (hgap : ∀ s, load (prodDensity u w) T s + η + 2 * G.Dn.card * (E * (m : ℝ)⁻¹) + z ≤ (1 - α) * (1 - ξ))
    (hg : (∑ i : Fin m, ∑ j : Fin m, g i j * Real.log (g i j)) ≤ (m : ℝ) ^ 2 * (entropy (prodDensity u w) + η))
    (hI : 0 ≤ entropy (prodDensity u w)) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hα : α = (numDegree T 1 : ℝ) / m ∨ α = 0 ∧ (numDegree T 1 : ℝ) / m ≤ η₁) (hℓ : numDegree T 1 ≤ m) :
    (G.model g α ξ N B).costE N + (G.model g α ξ N B).ent - (G.model g α ξ N B).logU N ≤
      m * rate (prodDensity u w) T + (η * (m + 1) + η₁ * m +
        ((η * N + 2 * G.Dn.card) / z + 2 * ξ * (m + 2 * G.Dn.card) / z)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hn.one_le_m
  have hq : ∀ k, 0 < (1 - pA m α k) * (1 - ξ) := fun k => by
    have := (pA_mem (m := m) hn.α_nonneg k).2
    exact mul_pos (by linarith [hn.α_lt]) (by linarith [hn.ξ_lt])
  have hWq : ∀ k, loadAt G g α ξ N B k < (1 - pA m α k) * (1 - ξ) := fun k => by
    have h1 : (1 - α) * (1 - ξ) ≤ (1 - pA m α k) * (1 - ξ) :=
      mul_le_mul_of_nonneg_right (by linarith [(pA_mem (m := m) hn.α_nonneg k).2]) (by linarith [hn.ξ_lt])
    have h2 := hgap ((k : ℝ) / m)
    have h3 := mainLoad_le h hn hη hp hl (k := k) (s := (k : ℝ) / m)
      ⟨by rw [div_le_div_iff_of_pos_right hm']; linarith, le_rfl⟩
    linarith [loadAt_le h hn k, donorLoad_le h hn k]
  have h1 := costE_sub_logU h hn.one_le_K hn.N_gt (fun k _ => hq k) fun k _ => hWq k
  have h2 := sum_cost_le h hn hη hp hl hz hgap
  have h3 := ent_le h hn (η := entropy (prodDensity u w) + η) (by linarith) hg
  have h4 : (numDegree T 2 : ℝ) ≤ m + 1 := by
    have h5 : numDegree T 2 ≤ m + 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
    exact_mod_cast h5
  obtain ⟨f, hf⟩ : ∃ f, f = load (prodDensity u w) T := ⟨_, rfl⟩
  have hf0 : ∀ s, 0 ≤ f s := fun s => hf ▸ load_nonneg T hp s
  have hfc : Continuous f := hf ▸ continuous_load T hp
  have hf1 : ∀ s, f s < 1 - α := fun s => by
    have h1 := hgap s
    have h2 : 0 ≤ 2 * (G.Dn.card : ℝ) * (E * (m : ℝ)⁻¹) := by have := hn.one_le_E; positivity
    have h3 : (1 - α) * (1 - ξ) ≤ 1 - α := by nlinarith [hn.α_lt, hn.ξ_pos]
    rw [← hf] at h1
    linarith
  have h5 : (∫ s in (0 : ℝ)..1, (D (α + f s) - D α)) ≤
      (∫ s in (0 : ℝ)..1, (D (min 1 ((numDegree T 1 : ℝ) / m + f s)) - D ((numDegree T 1 : ℝ) / m))) + η₁ := by
    rcases hα with hα | ⟨hα, hα1⟩
    · rw [← hα]
      have h6 : ∀ s, min 1 (α + f s) = α + f s := fun s => min_eq_right (by linarith [hf1 s])
      simp only [h6]
      linarith
    · obtain ⟨l, hl⟩ : ∃ l, l = (numDegree T 1 : ℝ) / m := ⟨_, rfl⟩
      have hl0 : 0 ≤ l := hl ▸ by positivity
      have hl1 : l ≤ 1 := by rw [hl, div_le_one hm']; exact_mod_cast hℓ
      rw [← hl] at hα1 ⊢
      have c1 : Continuous fun s => D (min 1 (l + f s)) - D l :=
        (continuous_D.comp (continuous_const.min (continuous_const.add hfc))).sub continuous_const
      have c2 : Continuous fun s => D (α + f s) - D α :=
        (continuous_D.comp (continuous_const.add hfc)).sub continuous_const
      have h6 : (∫ s in (0 : ℝ)..1, (D (α + f s) - D α)) ≤ ∫ s in (0 : ℝ)..1, ((D (min 1 (l + f s)) - D l) + η₁) := by
        refine intervalIntegral.integral_mono_on zero_le_one (c2.intervalIntegrable _ _)
          ((c1.add continuous_const).intervalIntegrable _ _) fun s _ => ?_
        rw [hα, zero_add, D_zero, sub_zero]
        have h7 : f s < 1 := by have := hf1 s; rw [hα] at this; linarith
        have h8 : D (f s) ≤ D (min 1 (l + f s)) :=
          D_mono (hf0 s) (le_min h7.le (by linarith)) (min_le_left _ _)
        linarith [D_le_self hl0 hl1]
      rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)] at h6
      simpa using h6
  have h6 : (m : ℝ) * rate (prodDensity u w) T = numDegree T 2 * entropy (prodDensity u w) +
      m * ((∫ s in (0 : ℝ)..1, (D (min 1 ((numDegree T 1 : ℝ) / m + f s)) - D ((numDegree T 1 : ℝ) / m))) +
        ∫ s in Set.Ioi (1 : ℝ), D (f s)) := by
    rw [rate, ← hf]
    field_simp
    ring
  rw [← hf] at h2
  have h7 := mul_le_mul_of_nonneg_left h5 hm'.le
  have h8 := mul_le_mul_of_nonneg_right h4 hη
  rw [h6, mul_add]
  rw [mul_add] at h2 h7
  linarith

end Cut

end Rooting

end AntimagicTrees
