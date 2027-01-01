/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedProd
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyModel
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Typed options

The model of Section 5 of the written proof in an abstract form. The places `I` are divided into rows, every row
has finitely many forms, namely its labels and its sums, and a density `Φ`. For random types `ω` of the
integers an option is a row with labels for which the values of the forms are different and have accepted types.
The weight of an option is `Φ` divided by the probabilities of the types. This file defines the model and the
statistics whose concentration is needed.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- The data of the typed model: the rows of the places, the forms of a row, the labels among the forms, the
accepted types, the distribution of the types, the densities, and the tests. A test `j` has for every donor `g`
the additional shifted forms `ext j g`, whose values must be new and of type `H`, and the stronger condition
`acc'` on the types of the forms in the row of `g`. -/
structure TModel (I Q Dn J : Type*) (m : ℕ) where
  /-- The row of a place. -/
  row : I → Q
  /-- The forms of a row. -/
  forms : Q → Finset (Finset I × ℕ)
  /-- The forms that are labels. -/
  lab : Finset I × ℕ → Bool
  /-- The types that a form accepts. -/
  acc : Finset I × ℕ → Ty → Prop
  /-- The distribution of the type of an integer. -/
  pr : ℕ → Ty → ℝ
  /-- The density of a row. -/
  Φ : Q → (I → Fin m) → ℝ
  /-- The row of a donor. -/
  dq : Dn → Q
  /-- The new values of a test. -/
  ext : J → Dn → Finset (Finset I × ℕ)
  /-- The types accepted in a test. -/
  acc' : Dn → Finset I × ℕ → Ty → Prop

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] {m : ℕ} (G : TModel I Q Dn J m) (N : ℕ)

/-- The indicator of the accepted types. -/
def ac (p : Finset I × ℕ) (t : Ty) : ℝ := if G.acc p t then 1 else 0

/-- The probability that `k` has a type accepted by `p`. -/
def pi (p : Finset I × ℕ) (k : ℕ) : ℝ := ∑ t, prAt N G.pr k t * G.ac p t

/-- The factor of the form `p` in the weight of an option. -/
def hW (X : I → Fin m) (p : Finset I × ℕ) (t : Ty) : ℝ := G.ac p t * (G.pi N p (pv p X))⁻¹

/-- The values of the forms of the row are different. -/
def Inj (q : Q) (X : I → Fin m) : Prop := Set.InjOn (fun p => pv p X) (G.forms q)

/-- The weight for the types: the product of the factors if the values are different, and zero otherwise. -/
def Wt (q : Q) (X : I → Fin m) (ω : Fin N → Ty) : ℝ :=
  if G.Inj q X then pW (G.forms q) (G.hW N X) X ω else 0

variable {N}

/-- The labels `X` in the row `q` are an option for the types `ω`. -/
def Vld (ω : Fin N → Ty) (q : Q) (X : I → Fin m) : Prop :=
  G.Inj q X ∧ ∀ p ∈ G.forms q, G.acc p (tyAt ω (pv p X))

variable (N)

/-- The product of the inverse probabilities of the types. -/
def wv (q : Q) (X : I → Fin m) : ℝ := ∏ p ∈ G.forms q, (G.pi N p (pv p X))⁻¹

theorem Wt_eq (q : Q) (X : I → Fin m) (ω : Fin N → Ty) :
    G.Wt N q X ω = if G.Vld ω q X then G.wv N q X else 0 := by
  rw [Wt, Vld]
  by_cases h1 : G.Inj q X
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ p ∈ G.forms q, G.acc p (tyAt ω (pv p X))
    · rw [ite_eq_left ⟨h1, h2⟩, pW, wv]
      exact Finset.prod_congr rfl fun p hp => by rw [hW, ac, ite_eq_left (h2 p hp), one_mul]
    · rw [ite_eq_right fun h => h2 h.2, pW]
      push Not at h2
      obtain ⟨p, hp, h3⟩ := h2
      exact Finset.prod_eq_zero hp (by rw [hW, ac, ite_eq_right h3, zero_mul])
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]

/-- The target degree of the integer `k` of type `t`, as a label (`κ = true`) or as a sum (`κ = false`). -/
def target (κ : Bool) (k : ℕ) (t : Ty) : ℝ :=
  ∑ q, ∑ p ∈ G.forms q, if G.lab p = κ ∧ G.acc p t then
    (G.pi N p k)⁻¹ * uE (fun X => G.Φ q X * if pv p X = k then 1 else 0) else 0

/-- The total weight of the options with the value `k`, as a label or as a sum. -/
def dg (κ : Bool) (k : ℕ) (ω : Fin N → Ty) : ℝ :=
  ∑ q, ∑ p ∈ G.forms q, if G.lab p = κ then uE (fun X => G.Φ q X * G.Wt N q X ω * if pv p X = k then 1 else 0)
    else 0

variable {N}

/-- The option passes the test `j` at the donor `g`: the new values are different from each other and from the
values of the row, they have type `H`, and the values in the row have the types required by the donor. -/
def Pass (ω : Fin N → Ty) (j : J) (g : Dn) (X : I → Fin m) : Prop :=
  Set.InjOn (fun p => pv p X) (G.forms (G.dq g) ∪ G.ext j g : Finset _) ∧
    (∀ p ∈ G.forms (G.dq g), G.acc' g p (tyAt ω (pv p X))) ∧ ∀ p ∈ G.ext j g, tyAt ω (pv p X) = Ty.H

variable (N)

/-- The hypotheses on the typed model, with a constant `C` and a bound `r` for the number of forms. The constant
`θ` is a lower bound for the probability over the types that a donor passes a test, for labels with accepted types
for which the values in its row and the new values are different. -/
structure Ok (C θ : ℝ) (r : ℕ) [Fintype Dn] : Prop where
  one_le_C : 1 ≤ C
  one_le_r : 1 ≤ r
  one_le_m : 1 ≤ m
  θ_pos : 0 < θ
  card_I : Fintype.card I = m
  row_surj : Function.Surjective G.row
  card_row : (m : ℝ) ≤ C * Fintype.card Q
  lt_N : ∀ q, ∀ p ∈ G.forms q, ∀ X : I → Fin m, pv p X < N
  N_le : (N : ℝ) ≤ C * m
  forms_ne : ∀ q, ∀ p ∈ G.forms q, p.1.Nonempty
  forms_zero : ∀ q, ∀ p ∈ G.forms q, p.2 = 0
  forms_sub : ∀ q, ∀ p ∈ G.forms q, ∀ c ∈ p.1, G.row c = q
  lab_mem : ∀ c, ({c}, 0) ∈ G.forms (G.row c)
  lab_iff : ∀ q, ∀ p ∈ G.forms q, (G.lab p = true ↔ ∃ c, p = ({c}, 0))
  card_forms : ∀ q, (G.forms q).card ≤ r
  pr_nonneg : ∀ k t, 0 ≤ G.pr k t
  pr_sum : ∀ k, ∑ t, G.pr k t = 1
  Φ_ge : ∀ q X, C⁻¹ ≤ G.Φ q X
  Φ_le : ∀ q X, G.Φ q X ≤ C
  Φ_one : ∀ q, uE (G.Φ q) = 1
  pi_ge : ∀ q, ∀ p ∈ G.forms q, ∀ X : I → Fin m, C⁻¹ ≤ G.pi N p (pv p X)
  target_le : ∀ κ k t, G.target N κ k t ≤ 1
  card_Dn : (Fintype.card Dn : ℝ) ≤ m
  card_dq : ∀ q, (Finset.univ.filter fun g => G.dq g = q).card ≤ r
  ext_ne : ∀ j g, ∀ p ∈ G.ext j g, p.1.Nonempty
  ext_sub : ∀ j g, ∀ p ∈ G.ext j g, ∀ c ∈ p.1, G.row c = G.dq g
  ext_disj : ∀ j g, Disjoint (G.forms (G.dq g)) (G.ext j g)
  card_ext : ∀ j g, (G.ext j g).card ≤ r
  acc_of : ∀ g p t, G.acc' g p t → G.acc p t
  pass_mean : ∀ j g (X : I → Fin m), θ ≤
    (∏ p ∈ G.forms (G.dq g), (∑ t, prAt N G.pr (pv p X) t * if G.acc' g p t then 1 else 0) *
      (G.pi N p (pv p X))⁻¹) * ∏ p ∈ G.ext j g, prAt N G.pr (pv p X) Ty.H

variable {N} {G}

namespace Ok

variable [Fintype Dn] {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

theorem C_pos : 0 < C := by have := hG.one_le_C; linarith

theorem m_pos : (0 : ℝ) < m := by
  have := hG.one_le_m
  exact_mod_cast this

theorem card_Q : (Fintype.card Q : ℝ) ≤ m := by
  have h := Fintype.card_le_of_surjective G.row hG.row_surj
  rw [hG.card_I] at h
  exact_mod_cast h

theorem Φ_pos (q : Q) (X : I → Fin m) : 0 < G.Φ q X := (inv_pos.2 hG.C_pos).trans_le (hG.Φ_ge q X)

theorem isProb : IsProb (fun i : Fin N => G.pr i) := ⟨fun _ _ => hG.pr_nonneg _ _, fun _ => hG.pr_sum _⟩

omit hG in
theorem ac_mem (p : Finset I × ℕ) (t : Ty) : 0 ≤ G.ac p t ∧ G.ac p t ≤ 1 := by
  rw [ac]
  split_ifs <;> norm_num

theorem pi_inv_mem {q : Q} {p : Finset I × ℕ} (hp : p ∈ G.forms q) (X : I → Fin m) :
    0 < (G.pi N p (pv p X))⁻¹ ∧ (G.pi N p (pv p X))⁻¹ ≤ C := by
  have h1 := hG.pi_ge q p hp X
  have h2 := inv_pos.2 hG.C_pos
  exact ⟨inv_pos.2 (h2.trans_le h1), inv_le_of_inv_le₀ hG.C_pos h1⟩

theorem hW_mem {q : Q} (X : I → Fin m) : ∀ p ∈ G.forms q, ∀ t, 0 ≤ G.hW N X p t ∧ G.hW N X p t ≤ C := by
  intro p hp t
  have h1 := hG.pi_inv_mem hp X
  have h2 := ac_mem (G := G) p t
  refine ⟨mul_nonneg h2.1 h1.1.le, ?_⟩
  calc _ ≤ 1 * C := mul_le_mul h2.2 h1.2 h1.1.le zero_le_one
    _ = C := one_mul C

theorem Wt_mem (q : Q) (X : I → Fin m) (ω : Fin N → Ty) : 0 ≤ G.Wt N q X ω ∧ G.Wt N q X ω ≤ C ^ r := by
  have hC := hG.C_pos
  rw [Wt]
  split_ifs
  · exact ⟨pW_nonneg (fun p hp t => (hG.hW_mem X p hp t).1) X ω,
      pW_le (fun p hp t => (hG.hW_mem X p hp t).1) hG.one_le_C (fun p hp t => (hG.hW_mem X p hp t).2)
        (hG.card_forms q) X ω⟩
  · exact ⟨le_rfl, by positivity⟩

theorem wv_pos (q : Q) (X : I → Fin m) : 0 < G.wv N q X :=
  Finset.prod_pos fun _ hp => (hG.pi_inv_mem hp X).1

theorem wv_le (q : Q) (X : I → Fin m) : G.wv N q X ≤ C ^ r :=
  ((Finset.prod_le_prod₀ (fun _ hp => (hG.pi_inv_mem hp X).1.le) fun _ hp => (hG.pi_inv_mem hp X).2).trans
    (by rw [Finset.prod_const])).trans (pow_le_pow_right₀ hG.one_le_C (hG.card_forms q))

theorem abs_Wt_update_le (q : Q) (X : I → Fin m) (ω : Fin N → Ty) (i : Fin N) (t : Ty) :
    |G.Wt N q X (Function.update ω i t) - G.Wt N q X ω| ≤
      C ^ r * ∑ p ∈ G.forms q, if pv p X = i then 1 else 0 := by
  have hC := hG.C_pos
  rw [Wt, Wt]
  split_ifs
  · exact abs_pW_update_le (fun p hp t => (hG.hW_mem X p hp t).1) hG.one_le_C
      (fun p hp t => (hG.hW_mem X p hp t).2) (hG.card_forms q) X ω i t
  · rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- The mean over the types of the weight is one if the values of the forms are different. -/
theorem pE_Wt (q : Q) (X : I → Fin m) (hX : G.Inj q X) : pE (fun i : Fin N => G.pr i) (G.Wt N q X) = 1 := by
  have h1 : G.Wt N q X = pW (G.forms q) (G.hW N X) X := funext fun ω => ite_eq_left hX
  rw [h1, pE_pW hG.pr_sum _ _ _ hX]
  refine Finset.prod_eq_one fun p hp => ?_
  have h2 := (hG.pi_inv_mem hp X).1
  simp only [hW, ← mul_assoc]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (inv_pos.1 h2).ne'

/-- The number of forms. -/
theorem sum_card_forms : ∑ q, ((G.forms q).card : ℝ) ≤ r * m := by
  calc _ ≤ ∑ _q : Q, (r : ℝ) := Finset.sum_le_sum fun q _ => by exact_mod_cast hG.card_forms q
    _ = Fintype.card Q * r := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ m * r := mul_le_mul_of_nonneg_right hG.card_Q (Nat.cast_nonneg r)
    _ = _ := mul_comm _ _

/-- Two different forms of a row have given values with probability at most `1 / m²`. -/
theorem uE_forms_pair_le {q : Q} {p p' : Finset I × ℕ} (hp : p ∈ G.forms q) (hp' : p' ∈ G.forms q) (hne : p ≠ p')
    (k k' : ℕ) : uE (fun X : I → Fin m => if pv p X = k ∧ pv p' X = k' then (1 : ℝ) else 0) ≤
      (m : ℝ)⁻¹ * (m : ℝ)⁻¹ := by
  have h1 := hG.forms_zero q p hp
  have h2 := hG.forms_zero q p' hp'
  simp only [pv, h1, h2, add_zero]
  exact uE_pair_le hG.one_le_m (fun h => hne (Prod.ext h (h1.trans h2.symm))) (hG.forms_ne q p hp)
    (hG.forms_ne q p' hp') k k'

end Ok

end TModel

end AntimagicTrees
