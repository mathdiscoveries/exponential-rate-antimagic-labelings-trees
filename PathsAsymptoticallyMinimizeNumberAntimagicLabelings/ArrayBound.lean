/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.CountEquiv
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Entropy
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.ProductForm
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.RiemannSums

/-!
# The number of arrays with given rows and columns

Section 11 of the written proof, for one record. The numbers `R` are the labels that have a successor, the
numbers `K` are the successors, and a successor map is counted through the sums `i + j`. The auxiliary rows
take the remaining sums. The entropy bound of `Entropy.lean` is applied with the weights of the minimizer in
product form.

Labels are numbered from `0`, so the label `i + 1` belongs to `i : Fin m`, and the sum `s + 1` to
`s : Fin (2 m)`.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory
open scoped Classical

/-- `entropy_bound` for rows without a given order: any order can be used to break ties. -/
theorem entropy_bound_unordered {ρ S : Type*} [Fintype ρ] [Fintype S] {Q : ℕ} (hQ : 0 < Q) (X : Finset (ρ → S))
    (Sym : ρ → Finset S) (Conf : ρ → ρ → S → S → Prop)
    (w : ρ → S → ℝ) (hw : ∀ i s, 0 < w i s) (hX : ∀ x ∈ X, ∀ i, x i ∈ Sym i)
    (hC : ∀ x ∈ X, ∀ i j, j ≠ i → ¬ Conf i j (x i) (x j)) (k : ρ → ℕ)
    (hk : ∀ x ∈ X, ∀ i, ∀ s ∈ Sym i, s ≠ x i →
      ∃ B : Finset ρ, i ∉ B ∧ B.card = k i ∧ ∀ j ∈ B, Conf i j s (x j)) :
    X.card * Real.log X.card + ∑ x ∈ X, ∑ i, Real.log (w i (x i)) ≤
      ∑ x ∈ X, ∑ i, (∑ q : Fin Q,
        Real.log (w i (x i) + (((Q - q : ℕ) : ℝ) / Q) ^ k i * ∑ s ∈ Sym i, w i s)) / Q := by
  let o : LinearOrder ρ := LinearOrder.lift' (Fintype.equivFin ρ) (Fintype.equivFin ρ).injective
  exact entropy_bound hQ X Sym Conf w hw hX hC k hk

/-- The mean over the times of the logarithm of the expected available weight. -/
theorem mean_log_le {Q : ℕ} (hQ : 0 < Q) {η : ℝ} (hη : 0 < η)
    (hmean : (∑ q : Fin Q, Real.log (((Q - q : ℕ) : ℝ) / Q)) / Q ≤ -1 + η) {k : ℕ} (hk : k ≤ 2)
    {a b K m : ℝ} (ha : 0 < a) (haK : a ≤ K) (hm : 0 < m) (hb0 : 0 ≤ b) (hb : b ≤ (1 + η) * m)
    (hK : K * Q ^ 2 ≤ η * m) :
    (∑ q : Fin Q, Real.log (a + (((Q - q : ℕ) : ℝ) / Q) ^ k * b)) / Q ≤ Real.log m + 2 * η + k * (-1 + η) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : ∀ q : Fin Q, Real.log (a + (((Q - q : ℕ) : ℝ) / Q) ^ k * b) ≤
      Real.log m + 2 * η + k * Real.log (((Q - q : ℕ) : ℝ) / Q) := by
    intro q
    have hq : (1 : ℝ) ≤ (Q - q : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt q.isLt
    set p : ℝ := ((Q - q : ℕ) : ℝ) / Q with hp
    have hp0 : 0 < p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one hQ0]
      exact_mod_cast Nat.sub_le _ _
    have hpk : p ^ 2 ≤ p ^ k := pow_le_pow_of_le_one hp0.le hp1 hk
    have hp2 : 1 ≤ Q ^ 2 * p ^ 2 := by
      rw [← mul_pow, hp, mul_div_cancel₀ _ hQ0.ne']
      exact one_le_pow₀ hq
    have h2 : a ≤ η * m * p ^ k := by
      calc a ≤ K * 1 := by linarith
        _ ≤ K * (Q ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hp2 (ha.le.trans haK)
        _ = K * Q ^ 2 * p ^ 2 := by ring
        _ ≤ η * m * p ^ 2 := mul_le_mul_of_nonneg_right hK (by positivity)
        _ ≤ η * m * p ^ k := mul_le_mul_of_nonneg_left hpk (by positivity)
    have h3 : a + p ^ k * b ≤ m * (1 + 2 * η) * p ^ k := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ p ^ k)
      nlinarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hm.ne' (by positivity), Real.log_pow] at h4
    have h5 := Real.log_le_sub_one_of_pos (x := 1 + 2 * η) (by positivity)
    linarith
  have h2 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => h1 q
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at h2
  rw [div_le_iff₀ hQ0] at hmean ⊢
  have h3 := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  nlinarith

variable {m : ℕ}

/-- The successor maps from `R` to `K` with distinct sums, given by the sums: `p i = i + j + 1` when `j` is the
successor of `i`. -/
def succMaps (R K : Finset (Fin m)) : Finset (R → Fin (2 * m)) :=
  Finset.univ.filter fun p => Function.Injective p ∧
    (∀ i : R, ∃ j ∈ K, (p i : ℕ) = (i : Fin m) + (j : ℕ) + 1) ∧
    ∀ i i' : R, i ≠ i' → (p i : ℕ) + (i' : Fin m) ≠ (p i' : ℕ) + (i : Fin m)

/-- The possible choices of a row. -/
def rowSym (R K : Finset (Fin m)) (n : ℕ) : R ⊕ Fin n → Finset (Fin (2 * m))
  | Sum.inl i => Finset.univ.filter fun s => ∃ j ∈ K, (s : ℕ) = (i : Fin m) + (j : ℕ) + 1
  | Sum.inr _ => Finset.univ

/-- Two choices conflict if they use the same sum or, for real rows, the same column. -/
def rowConf (R : Finset (Fin m)) (n : ℕ) : R ⊕ Fin n → R ⊕ Fin n → Fin (2 * m) → Fin (2 * m) → Prop
  | Sum.inl i, Sum.inl i', s, s' => s = s' ∨ (s : ℕ) + (i' : Fin m) = (s' : ℕ) + (i : Fin m)
  | _, _, s, s' => s = s'

/-- The weights `f(i/m, j/m)` of a real row and `h(s/m)` of an auxiliary row. -/
def rowWeight (u v : ℝ → ℝ) (R : Finset (Fin m)) (n : ℕ) : R ⊕ Fin n → Fin (2 * m) → ℝ
  | Sum.inl i, s => Real.exp (u ((((i : Fin m) : ℕ) + 1 : ℝ) / m) + u ((((s : ℕ) : ℝ) - ((i : Fin m) : ℕ)) / m) +
      v ((((s : ℕ) : ℝ) + 1) / m))
  | Sum.inr _, s => Real.exp (v ((((s : ℕ) : ℝ) + 1) / m))

/-- The number of conflicting rows: two for a real row, one for an auxiliary row. -/
def rowMult (R : Finset (Fin m)) (n : ℕ) : R ⊕ Fin n → ℕ
  | Sum.inl _ => 2
  | Sum.inr _ => 1

theorem rowConf_of_eq (R : Finset (Fin m)) (n : ℕ) (r r' : R ⊕ Fin n) (s : Fin (2 * m)) : rowConf R n r r' s s := by
  rcases r with i | a <;> rcases r' with i' | a' <;> simp [rowConf]

/-- The successor of a successor map is a bijection onto `K`. -/
theorem exists_col {R K : Finset (Fin m)} (hRK : R.card = K.card) {p : R → Fin (2 * m)} (hp : p ∈ succMaps R K) :
    ∃ e : R ≃ K, ∀ i : R, (p i : ℕ) = (i : Fin m) + ((e i : Fin m) : ℕ) + 1 := by
  obtain ⟨-, -, h2, h3⟩ := Finset.mem_filter.1 hp
  choose c hc1 hc2 using h2
  have hinj : Function.Injective fun i : R => (⟨c i, hc1 i⟩ : K) := by
    intro i i' h
    by_contra hne
    have h4 : c i = c i' := congrArg Subtype.val h
    refine h3 i i' hne ?_
    rw [hc2, hc2, h4]
    omega
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simpa using hRK⟩
  exact ⟨Equiv.ofBijective _ hbij, hc2⟩

/-- The arrays: every sum is used once, and the real rows form a successor map. -/
def arrays (R K : Finset (Fin m)) (n : ℕ) : Finset (R ⊕ Fin n → Fin (2 * m)) :=
  (Finset.univ.filter fun e : R ⊕ Fin n ≃ Fin (2 * m) => (fun i => e (Sum.inl i)) ∈ succMaps R K).image
    fun e : R ⊕ Fin n ≃ Fin (2 * m) => (⇑e : R ⊕ Fin n → Fin (2 * m))

theorem card_arrays (R K : Finset (Fin m)) {n : ℕ} (hn : R.card + n = 2 * m) :
    (arrays R K n).card = (succMaps R K).card * n.factorial := by
  have hc : Fintype.card (R ⊕ Fin n) = Fintype.card (Fin (2 * m)) := by simpa using hn
  rw [arrays, Finset.card_image_of_injective _ fun e e' h => DFunLike.coe_injective h]
  have h := card_restrict hc (J := R) ⟨Sum.inl, Sum.inl_injective⟩ (succMaps R K)
  have h1 : (succMaps R K).filter Function.Injective = succMaps R K :=
    Finset.filter_true_of_mem fun p hp => (Finset.mem_filter.1 hp).2.1
  rw [h1] at h
  have h2 : Fintype.card (R ⊕ Fin n) - Fintype.card R = n := by simp
  rw [h2] at h
  convert h

/-- Every other choice of a row conflicts with two (respectively one) other rows of the array. -/
theorem exists_conf {R K : Finset (Fin m)} (hRK : R.card = K.card) {n : ℕ} {x : R ⊕ Fin n → Fin (2 * m)}
    (hx : x ∈ arrays R K n) (r : R ⊕ Fin n) (s : Fin (2 * m)) (hs : s ∈ rowSym R K n r) (hsx : s ≠ x r) :
    ∃ B : Finset (R ⊕ Fin n), r ∉ B ∧ B.card = rowMult R n r ∧ ∀ r' ∈ B, rowConf R n r r' s (x r') := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨c, hc⟩ := exists_col hRK (Finset.mem_filter.1 he).2
  obtain ⟨r1, hr1⟩ := e.surjective s
  have h1 : r ≠ r1 := fun h => hsx (by rw [h, hr1])
  rcases r with i | a
  · obtain ⟨-, j, hj, hsj⟩ := Finset.mem_filter.1 hs
    obtain ⟨i', hi'⟩ := c.surjective ⟨j, hj⟩
    have h2 : (e (Sum.inl i') : ℕ) = (i' : Fin m) + (j : ℕ) + 1 := by rw [hc, hi']
    have h3 : i ≠ i' := fun h => hsx (Fin.ext (by rw [hsj, h, h2]))
    have h4 : Sum.inl i' ≠ r1 := fun h => by
      rw [← h] at hr1
      rw [hr1, hsj] at h2
      exact h3 (Subtype.ext (Fin.ext (by omega)))
    refine ⟨{Sum.inl i', r1}, ?_, Finset.card_pair h4, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h3 (Sum.inl_injective h), h1⟩
    · intro r' hr'
      rcases Finset.mem_insert.1 hr' with rfl | hr'
      · refine Or.inr ?_
        rw [h2, hsj]
        omega
      · rw [Finset.mem_singleton.1 hr', hr1]
        exact rowConf_of_eq _ _ _ _ _
  · refine ⟨{r1}, by simpa using h1, Finset.card_singleton _, fun r' hr' => ?_⟩
    rw [Finset.mem_singleton.1 hr', hr1]
    exact rowConf_of_eq _ _ _ _ _

theorem mem_rowSym {R K : Finset (Fin m)} {n : ℕ} {x : R ⊕ Fin n → Fin (2 * m)}
    (hx : x ∈ arrays R K n) (r : R ⊕ Fin n) : x r ∈ rowSym R K n r := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  rcases r with i | a
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_filter.1 he).2).2.2.1 i⟩
  · exact Finset.mem_univ _

theorem not_rowConf {R K : Finset (Fin m)} {n : ℕ} {x : R ⊕ Fin n → Fin (2 * m)}
    (hx : x ∈ arrays R K n) (r r' : R ⊕ Fin n) (h : r' ≠ r) : ¬ rowConf R n r r' (x r) (x r') := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  have h1 : e r ≠ e r' := fun h' => h (e.injective h'.symm)
  rcases r with i | a <;> rcases r' with i' | a'
  · have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 he).2).2.2.2 i i' fun h' => h (by rw [h'])
    simp only [rowConf, not_or]
    exact ⟨h1, h2⟩
  all_goals exact h1

/-- If all terms are at most `M`, then a sum over a set of labels is at least the sum over all labels minus `M` for
each missing label. -/
theorem sum_subset_ge (R : Finset (Fin m)) (g : Fin m → ℝ) {M : ℝ} (hg : ∀ i, g i ≤ M) :
    ∑ i, g i - (m - R.card) * M ≤ ∑ i : R, g i := by
  rw [Finset.sum_coe_sort R g, ← Finset.sum_add_sum_compl R g]
  have h1 : ∑ i ∈ Rᶜ, g i ≤ ∑ i ∈ Rᶜ, M := Finset.sum_le_sum fun i _ => hg i
  rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by simpa using Finset.card_le_univ R)] at h1
  linarith

/-- Formula (11.1), as a lower bound: the weights of an array. -/
theorem sum_log_weight_ge {u v : ℝ → ℝ} {M : ℝ} (hu : ∀ x, |u x| ≤ M) {R K : Finset (Fin m)}
    (hRK : R.card = K.card) {n : ℕ} {x : R ⊕ Fin n → Fin (2 * m)} (hx : x ∈ arrays R K n) :
    2 * ∑ j ∈ Finset.range m, u (((j : ℝ) + 1) / m) + ∑ s ∈ Finset.range (2 * m), v (((s : ℝ) + 1) / m) -
      2 * (m - R.card) * M ≤ ∑ r, Real.log (rowWeight u v R n r (x r)) := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨c, hc⟩ := exists_col hRK (Finset.mem_filter.1 he).2
  have h1 : ∑ r, v ((((e r : ℕ) : ℝ) + 1) / m) = ∑ s ∈ Finset.range (2 * m), v (((s : ℝ) + 1) / m) := by
    rw [e.sum_comp (fun s : Fin (2 * m) => v ((((s : ℕ) : ℝ) + 1) / m)),
      Fin.sum_univ_eq_sum_range (fun s => v (((s : ℝ) + 1) / m)) (2 * m)]
  have h2 : ∑ r, Real.log (rowWeight u v R n r (e r)) =
      ∑ i : R, u ((((i : Fin m) : ℕ) + 1 : ℝ) / m) + ∑ j : K, u ((((j : Fin m) : ℕ) + 1 : ℝ) / m) +
        ∑ s ∈ Finset.range (2 * m), v (((s : ℝ) + 1) / m) := by
    rw [← h1, ← c.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [rowWeight, Real.log_exp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h3 : ∀ i : R, (((e (Sum.inl i) : ℕ) : ℝ) - ((i : Fin m) : ℕ)) / m = (((c i : Fin m) : ℕ) + 1 : ℝ) / m := by
      intro i
      have : ((e (Sum.inl i) : ℕ) : ℝ) = ((i : Fin m) : ℕ) + ((c i : Fin m) : ℕ) + 1 := by exact_mod_cast hc i
      rw [this]
      congr 1
      ring
    simp only [h3]
    ring
  have h4 := sum_subset_ge R (fun i => u (((i : ℕ) + 1 : ℝ) / m)) fun i => (abs_le.1 (hu _)).2
  have h5 := sum_subset_ge K (fun i => u (((i : ℕ) + 1 : ℝ) / m)) fun i => (abs_le.1 (hu _)).2
  rw [Fin.sum_univ_eq_sum_range (fun j => u (((j : ℝ) + 1) / m)) m] at h4 h5
  rw [← hRK] at h5
  rw [h2]
  linarith

/-- The total weight of a real row is at most a Riemann sum of `f(x, ·)`. -/
theorem sum_rowSym_le (u v : ℝ → ℝ) (R K : Finset (Fin m)) (n : ℕ) (i : R) :
    ∑ s ∈ rowSym R K n (Sum.inl i), rowWeight u v R n (Sum.inl i) s ≤
      ∑ j ∈ Finset.range m, Real.exp (u ((((i : Fin m) : ℕ) + 1 : ℝ) / m) + u (((j : ℝ) + 1) / m) +
        v ((((i : Fin m) : ℕ) + 1 : ℝ) / m + ((j : ℝ) + 1) / m)) := by
  let g : Fin m → Fin (2 * m) := fun j => ⟨(i : Fin m) + (j : ℕ) + 1, by omega⟩
  have hg : Function.Injective g := fun a b h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [g] at this
    omega)
  have h1 : rowSym R K n (Sum.inl i) ⊆ Finset.univ.image g := by
    intro s hs
    obtain ⟨-, j, -, hj⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, Fin.ext hj.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun s _ _ => (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [Finset.sum_image fun a _ b _ h => hg h, ← Fin.sum_univ_eq_sum_range (fun j =>
    Real.exp (u ((((i : Fin m) : ℕ) + 1 : ℝ) / m) + u (((j : ℝ) + 1) / m) +
        v ((((i : Fin m) : ℕ) + 1 : ℝ) / m + ((j : ℝ) + 1) / m))) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g]
  push_cast
  congr 3
  · congr 1
    ring
  · ring

end AntimagicTrees
