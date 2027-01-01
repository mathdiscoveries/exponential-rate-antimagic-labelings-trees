/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Finite product probability spaces

Finitely many independent random variables with finitely many values, the integration over one of them, and
McDiarmid's inequality in the form that is needed, for a fixed deviation (`exists_tail`). The random types of the
integers and the uniform choice of the labels in Section 5 of the written proof are treated with these lemmas.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The expectation of `f` when the coordinates `ω i` are independent with the weights `p i`. -/
def pE (p : ι → κ → ℝ) (f : (ι → κ) → ℝ) : ℝ := ∑ ω, (∏ i, p i (ω i)) * f ω

/-- Every `p i` is a probability vector. -/
structure IsProb (p : ι → κ → ℝ) : Prop where
  nonneg : ∀ i t, 0 ≤ p i t
  sum_eq : ∀ i, ∑ t, p i t = 1

section
variable {p : ι → κ → ℝ}

theorem pE_add (f g : (ι → κ) → ℝ) : pE p (fun ω => f ω + g ω) = pE p f + pE p g := by
  simp only [pE, mul_add, Finset.sum_add_distrib]

theorem pE_sub (f g : (ι → κ) → ℝ) : pE p (fun ω => f ω - g ω) = pE p f - pE p g := by
  simp only [pE, mul_sub, Finset.sum_sub_distrib]

theorem pE_mul_left (c : ℝ) (f : (ι → κ) → ℝ) : pE p (fun ω => c * f ω) = c * pE p f := by
  simp only [pE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem pE_mul_right (c : ℝ) (f : (ι → κ) → ℝ) : pE p (fun ω => f ω * c) = pE p f * c := by
  simp only [pE, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem pE_sum {J : Type*} (s : Finset J) (f : J → (ι → κ) → ℝ) :
    pE p (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, pE p (f j) := by
  simp only [pE, Finset.mul_sum]
  exact Finset.sum_comm

theorem pE_mono (hp : IsProb p) {f g : (ι → κ) → ℝ} (h : ∀ ω, f ω ≤ g ω) : pE p f ≤ pE p g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (Finset.prod_nonneg fun i _ => hp.nonneg i _)

theorem pE_nonneg (hp : IsProb p) {f : (ι → κ) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ pE p f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (Finset.prod_nonneg fun i _ => hp.nonneg i _) (h ω)

/-- The product rule for independent variables. -/
theorem pE_prod (h : ι → κ → ℝ) : pE p (fun ω => ∏ i, h i (ω i)) = ∏ i, ∑ t, p i t * h i t := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, pE]
  exact Finset.sum_congr rfl fun ω _ => Finset.prod_mul_distrib.symm

theorem pE_const (hp : IsProb p) (c : ℝ) : pE p (fun _ => c) = c := by
  have h1 := pE_prod (p := p) fun _ _ => 1
  simp only [Finset.prod_const_one, mul_one, hp.sum_eq] at h1
  have h2 := pE_mul_left (p := p) c fun _ => 1
  rw [h1, mul_one] at h2
  exact h2

/-- The average over the coordinate `i`. -/
def avg (p : ι → κ → ℝ) (i : ι) (f : (ι → κ) → ℝ) (ω : ι → κ) : ℝ := ∑ t, p i t * f (Function.update ω i t)

/-- Integration over one coordinate first. -/
theorem pE_avg (hp : IsProb p) (i : ι) (f : (ι → κ) → ℝ) : pE p (avg p i f) = pE p f := by
  have h1 : pE p (avg p i f) =
      ∑ q : (ι → κ) × κ, (∏ j, p j (q.1 j)) * p i q.2 * f (Function.update q.1 i q.2) := by
    rw [pE, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [avg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : pE p f = ∑ q : (ι → κ) × κ, (∏ j, p j (q.1 j)) * p i q.2 * f q.1 := by
    rw [pE, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, hp.sum_eq, mul_one]
  rw [h1, h2]
  refine Finset.sum_bij' (fun q _ => (Function.update q.1 i q.2, q.1 i))
    (fun q _ => (Function.update q.1 i q.2, q.1 i)) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun q _ => by simp) (fun q _ => by simp) fun q _ => ?_
  have h3 : ∀ ω : ι → κ, ∏ j, p j (ω j) = p i (ω i) * ∏ j ∈ Finset.univ.erase i, p j (ω j) := fun ω =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h4 : ∏ j ∈ Finset.univ.erase i, p j (Function.update q.1 i q.2 j) =
      ∏ j ∈ Finset.univ.erase i, p j (q.1 j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only
  rw [h3 q.1, h3 (Function.update q.1 i q.2), h4, Function.update_self]
  ring

/-- The averages over the coordinate `i` decide an inequality between expectations. -/
theorem pE_le_of_avg (hp : IsProb p) (i : ι) {f g : (ι → κ) → ℝ} (h : ∀ ω, avg p i f ω ≤ g ω) :
    pE p f ≤ pE p g := by
  rw [← pE_avg hp i f]
  exact pE_mono hp h

theorem abs_pE_le (hp : IsProb p) {f : (ι → κ) → ℝ} {c : ℝ} (h : ∀ ω, |f ω| ≤ c) : |pE p f| ≤ c := by
  rw [abs_le]
  constructor
  · rw [← pE_const hp (-c)]
    exact pE_mono hp fun ω => (abs_le.1 (h ω)).1
  · rw [← pE_const hp c]
    exact pE_mono hp fun ω => (abs_le.1 (h ω)).2

/-- `f` changes by at most `c` if one coordinate changes. -/
def BddDiff (f : (ι → κ) → ℝ) (c : ℝ) : Prop := ∀ ω i t, |f (Function.update ω i t) - f ω| ≤ c

theorem BddDiff.two {f : (ι → κ) → ℝ} {c : ℝ} (h : BddDiff f c) (ω : ι → κ) (i : ι) (t t' : κ) :
    |f (Function.update ω i t) - f (Function.update ω i t')| ≤ c := by
  have h1 := h (Function.update ω i t') i t
  rwa [Function.update_idem] at h1

theorem abs_avg_sub_avg_le (hp : IsProb p) {f : (ι → κ) → ℝ} (i : ι) {ω ω' : ι → κ} {c : ℝ}
    (h : ∀ t, |f (Function.update ω i t) - f (Function.update ω' i t)| ≤ c) :
    |avg p i f ω - avg p i f ω'| ≤ c := by
  rw [avg, avg, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ t, |p i t * f (Function.update ω i t) - p i t * f (Function.update ω' i t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, p i t * c := Finset.sum_le_sum fun t _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp.nonneg i t)]
        exact mul_le_mul_of_nonneg_left (h t) (hp.nonneg i t)
    _ = c := by rw [← Finset.sum_mul, hp.sum_eq, one_mul]

theorem BddDiff.avg (hp : IsProb p) {f : (ι → κ) → ℝ} {c : ℝ} (h : BddDiff f c) (i : ι) :
    BddDiff (avg p i f) c := by
  intro ω j t
  refine abs_avg_sub_avg_le hp i fun s => ?_
  by_cases hij : j = i
  · subst hij
    rw [Function.update_idem, sub_self, abs_zero]
    exact (abs_nonneg _).trans (h ω j t)
  · rw [Function.update_comm hij]
    exact h _ _ _

/-- The step of McDiarmid's inequality for one coordinate. -/
theorem avg_exp_le (hp : IsProb p) {f : (ι → κ) → ℝ} {c s : ℝ} (h : BddDiff f c) (hs : 0 ≤ s) (hsc : s * c ≤ 1)
    (i : ι) (ω : ι → κ) :
    avg p i (fun ω => Real.exp (s * f ω)) ω ≤ Real.exp (s ^ 2 * c ^ 2) * Real.exp (s * avg p i f ω) := by
  have hc : 0 ≤ c := by
    by_contra hc
    have h1 : Nonempty κ := by
      by_contra hκ
      rw [not_nonempty_iff] at hκ
      have := hp.sum_eq i
      simp at this
    exact hc ((abs_nonneg _).trans (h ω i h1.some))
  set a := avg p i f ω with ha
  have h1 : ∀ t, |f (Function.update ω i t) - a| ≤ c := fun t => by
    have h2 : f (Function.update ω i t) - a = ∑ t', p i t' * (f (Function.update ω i t) - f (Function.update ω i t')) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hp.sum_eq, one_mul, ha, avg]
    rw [h2]
    calc _ ≤ ∑ t', |p i t' * (f (Function.update ω i t) - f (Function.update ω i t'))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t', p i t' * c := Finset.sum_le_sum fun t' _ => by
          rw [abs_mul, abs_of_nonneg (hp.nonneg i t')]
          exact mul_le_mul_of_nonneg_left (h.two ω i t t') (hp.nonneg i t')
      _ = c := by rw [← Finset.sum_mul, hp.sum_eq, one_mul]
  have h3 : ∀ t, Real.exp (s * f (Function.update ω i t)) ≤
      Real.exp (s * a) * (1 + s * (f (Function.update ω i t) - a) + s ^ 2 * c ^ 2) := by
    intro t
    have h4 : s * f (Function.update ω i t) = s * a + s * (f (Function.update ω i t) - a) := by ring
    rw [h4, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h5 : |s * (f (Function.update ω i t) - a)| ≤ s * c := by
      rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (h1 t) hs
    have h6 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h5.trans hsc))).2
    have h7 : (s * (f (Function.update ω i t) - a)) ^ 2 ≤ (s * c) ^ 2 :=
      sq_le_sq' (abs_le.1 h5).1 (abs_le.1 h5).2
    rw [mul_pow s c] at h7
    linarith
  calc avg p i (fun ω => Real.exp (s * f ω)) ω
      ≤ ∑ t, p i t * (Real.exp (s * a) * (1 + s * (f (Function.update ω i t) - a) + s ^ 2 * c ^ 2)) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h3 t) (hp.nonneg i t)
    _ = Real.exp (s * a) * ((∑ t, p i t) * (1 - s * a + s ^ 2 * c ^ 2) + s * avg p i f ω) := by
        rw [avg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = Real.exp (s * a) * (1 + s ^ 2 * c ^ 2) := by rw [hp.sum_eq, ← ha]; ring
    _ ≤ Real.exp (s * a) * Real.exp (s ^ 2 * c ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (s ^ 2 * c ^ 2)]
    _ = _ := mul_comm _ _

/-- The exponential moment in McDiarmid's inequality. -/
theorem pE_exp_le (hp : IsProb p) {f : (ι → κ) → ℝ} {c s : ℝ} (h : BddDiff f c) (hs : 0 ≤ s) (hsc : s * c ≤ 1) :
    pE p (fun ω => Real.exp (s * f ω)) ≤ Real.exp (Fintype.card ι * (s ^ 2 * c ^ 2) + s * pE p f) := by
  have key : ∀ S : Finset ι, ∃ g : (ι → κ) → ℝ, BddDiff g c ∧ (∀ i ∈ S, ∀ ω t, g (Function.update ω i t) = g ω) ∧
      pE p g = pE p f ∧ pE p (fun ω => Real.exp (s * f ω)) ≤
        Real.exp (S.card * (s ^ 2 * c ^ 2)) * pE p (fun ω => Real.exp (s * g ω)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨f, h, by simp, rfl, by simp⟩
    | insert i S hi ih =>
      obtain ⟨g, h1, h2, h3, h4⟩ := ih
      refine ⟨avg p i g, h1.avg hp i, fun j hj ω t => ?_, (pE_avg hp i g).trans h3, h4.trans ?_⟩
      · by_cases hij : j = i
        · subst hij
          simp only [avg, Function.update_idem]
        · simp only [avg]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [Function.update_comm hij, h2 j ((Finset.mem_insert.1 hj).resolve_left hij)]
      · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← pE_mul_left]
        exact pE_le_of_avg hp i fun ω => avg_exp_le hp h1 hs hsc i ω
  obtain ⟨g, -, h2, h3, h4⟩ := key Finset.univ
  refine h4.trans ?_
  have hconst : ∀ ω ω' : ι → κ, g ω = g ω' := by
    intro ω ω'
    have h5 : ∀ S : Finset ι, g (fun i => if i ∈ S then ω' i else ω i) = g ω := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [← ih, ← h2 i (Finset.mem_univ i) (fun j => if j ∈ S then ω' j else ω j) (ω' i)]
        congr 1
        funext j
        by_cases hij : j = i
        · subst hij; simp
        · rw [Function.update_of_ne hij]
          simp [Finset.mem_insert, hij]
    rw [← h5 Finset.univ]
    simp
  have h6 : ∀ ω, g ω = pE p f := fun ω => by
    rw [← h3, ← pE_const hp (g ω)]
    exact congrArg (pE p) (funext fun ω' => hconst ω ω')
  have h7 : (fun ω => Real.exp (s * g ω)) = fun _ => Real.exp (s * pE p f) := funext fun ω => by rw [h6]
  rw [h7, pE_const hp, ← Real.exp_add, Finset.card_univ]

/-- **McDiarmid's inequality**, in the form used here: the variables are independent and have finitely many
values, their number is at most `K m`, one of them changes `f` by at most `C / m`, and the deviation `t` is fixed. -/
theorem exists_tail (K C t : ℝ) (hK : 0 < K) (hC : 0 < C) (ht : 0 < t) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (p : ι → κ → ℝ), IsProb p →
      ∀ (f : (ι → κ) → ℝ) (m : ℕ), 1 ≤ m → (Fintype.card ι : ℝ) ≤ K * m → BddDiff f (C / m) →
        pE p (fun ω => if t ≤ |f ω - pE p f| then 1 else 0) ≤ 2 * Real.exp (-(c₀ * m)) := by
  set θ := min (1 / C) (t / (2 * K * C ^ 2)) with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨θ * t / 2, by positivity, ?_⟩
  intro ι κ _ _ _ p hp f m hm hN hf
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ1 : θ * C ≤ 1 := (le_div_iff₀ hC).1 (min_le_left _ _)
  have hθ2 : θ * (2 * K * C ^ 2) ≤ t := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have one : ∀ g : (ι → κ) → ℝ, BddDiff g (C / m) →
      pE p (fun ω => if t ≤ g ω - pE p g then 1 else 0) ≤ Real.exp (-(θ * t / 2 * m)) := by
    intro g hg
    have h1 := pE_exp_le hp hg (s := θ * m) (by positivity) (by field_simp; linarith)
    have h2 : pE p (fun ω => if t ≤ g ω - pE p g then 1 else 0) ≤
        pE p (fun ω => Real.exp (-(θ * m * (pE p g + t))) * Real.exp (θ * m * g ω)) := by
      refine pE_mono hp fun ω => ?_
      split_ifs with h
      · rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h3 : 0 ≤ θ * m * (g ω - pE p g - t) := mul_nonneg (by positivity) (by linarith)
        linarith
      · positivity
    refine h2.trans ?_
    rw [pE_mul_left]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (θ * m) ^ 2 * (C / m) ^ 2 = θ ^ 2 * C ^ 2 := by field_simp
    rw [h3]
    have h4 : (Fintype.card ι : ℝ) * (θ ^ 2 * C ^ 2) ≤ K * m * (θ ^ 2 * C ^ 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h5 : θ * m / 2 * (θ * (2 * K * C ^ 2)) ≤ θ * m / 2 * t := mul_le_mul_of_nonneg_left hθ2 (by positivity)
    linarith
  have h1 := one f hf
  have h2 := one (fun ω => -f ω) fun ω i t => by
    rw [neg_sub_neg, abs_sub_comm]
    exact hf ω i t
  have h3 : pE p (fun ω => -f ω) = -pE p f := by
    have := pE_mul_left (p := p) (-1) f
    simpa only [neg_one_mul] using this
  calc _ ≤ pE p (fun ω => (if t ≤ f ω - pE p f then (1 : ℝ) else 0) +
        if t ≤ -f ω - pE p (fun ω => -f ω) then 1 else 0) := by
        refine pE_mono hp fun ω => ?_
        rw [h3]
        have h4 : (0 : ℝ) ≤ (if t ≤ f ω - pE p f then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h5 : (0 : ℝ) ≤ (if t ≤ -f ω - -pE p f then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        by_cases h : t ≤ |f ω - pE p f|
        · rw [ite_eq_left h]
          rcases le_abs.1 h with h6 | h6
          · rw [ite_eq_left h6]; linarith
          · rw [ite_eq_left (show t ≤ -f ω - -pE p f by linarith)]; linarith
        · rw [ite_eq_right h]
          exact add_nonneg h4 h5
    _ ≤ _ := by rw [pE_add]; linarith

end

end AntimagicTrees
