/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TypedGreedy
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.CountEquiv
public import Mathlib.Data.Fintype.BigOperators

/-!
# From families of options to bijections

A family of disjoint options in the rows `Qs` prescribes the labels in these rows. Every bijection that extends
these labels keeps the properties of the options. So the number of families is compared with the number of
bijections, and the types are averaged. This is the step "from histories to labelings" in Section 6 of the
written proof; the random choice of the types replaces the choice of the set `A` there.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- Double counting of the pairs in a relation. -/
theorem sum_card_comm {α β : Type*} {s : Finset α} {t : Finset β} (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ s, (t.filter fun b => R a b).card = ∑ b ∈ t, (s.filter fun a => R a b).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- If every `a` is related to at least `f` members of `B`, and every `b` to at most `y / x` members of `A`,
then `|A| f x ≤ y |B|`. -/
theorem double_count {α β : Type*} {A : Finset α} {B : Finset β} (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    {f x y : ℕ}
    (h1 : ∀ a ∈ A, f ≤ (B.filter fun b => R a b).card) (h2 : ∀ b ∈ B, (A.filter fun a => R a b).card * x ≤ y) :
    A.card * (f * x) ≤ y * B.card := by
  have h3 := Finset.card_nsmul_le_sum _ _ _ h1
  rw [sum_card_comm R, smul_eq_mul] at h3
  have h4 := Finset.sum_le_sum h2
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at h4
  rw [← mul_assoc, mul_comm y]
  exact (Nat.mul_le_mul_right _ h3).trans h4

namespace TModel

variable {I Q Dn J : Type*} [Fintype I] [Fintype Q] [Fintype Dn] {m N : ℕ} {G : TModel I Q Dn J m}

/-- The number of donors in the row of the option `e` for which `e` passes the test `j`. -/
def psi (G : TModel I Q Dn J m) (ω : Fin N → Ty) (j : J) (e : G.Opt ω) : ℝ :=
  ((Finset.univ.filter fun g => G.dq g = e.1.1 ∧ G.Pass ω j g e.1.2).card : ℝ)

/-- The families of `L` disjoint options whose test sums are at least `a`. -/
def fam (G : TModel I Q Dn J m) (ω : Fin N → Ty) (L : ℕ) (a : ℝ) : Finset (Finset (G.Opt ω)) :=
  Finset.univ.filter fun H => (G.gm ω).IsMatching H ∧ H.card = L ∧ ∀ j, a ≤ ∑ e ∈ H, G.psi ω j e

theorem mem_fam {ω : Fin N → Ty} {L : ℕ} {a : ℝ} {H : Finset (G.Opt ω)} : H ∈ G.fam ω L a ↔
    (G.gm ω).IsMatching H ∧ H.card = L ∧ ∀ j, a ≤ ∑ e ∈ H, G.psi ω j e := by
  simp [fam]

/-- The properties of a labeling `x` that is valid in the rows `Qs` for the types `ω`. -/
structure Init (G : TModel I Q Dn J m) (ω : Fin N → Ty) (Qs : Finset Q) (a : ℝ) (x : I → Fin m) : Prop where
  /-- Every row in `Qs` is an option. -/
  vld : ∀ q ∈ Qs, G.Vld ω q x
  /-- Values of the same kind in different rows are different. -/
  sep : ∀ q ∈ Qs, ∀ q' ∈ Qs, q ≠ q' → ∀ p ∈ G.forms q, ∀ p' ∈ G.forms q', G.lab p = G.lab p' → pv p x ≠ pv p' x
  /-- Every test is passed by many donors. -/
  many : ∀ j, a ≤ ((Finset.univ.filter fun g => G.dq g ∈ Qs ∧ G.Pass ω j g x).card : ℝ)

/-- The labeling `x` extends the options of the family `H`. -/
def Ext {ω : Fin N → Ty} (H : Finset (G.Opt ω)) (x : I → Fin m) : Prop :=
  ∀ e ∈ H, ∀ c, G.row c = e.1.1 → x c = e.1.2 c

/-- The rows of a family of options. -/
def rowsOf {ω : Fin N → Ty} (H : Finset (G.Opt ω)) : Finset Q := H.image fun e => e.1.1

/-- The places in the rows `Qs`. -/
def places (G : TModel I Q Dn J m) (Qs : Finset Q) : Finset I := Finset.univ.filter fun c => G.row c ∈ Qs

theorem pv_congr {p : Finset I × ℕ} {x y : I → Fin m} (h : ∀ c ∈ p.1, x c = y c) : pv p x = pv p y := by
  rw [pv, pv, val, val]
  congr 1
  exact Finset.sum_congr rfl fun c hc => by rw [h c hc]

namespace Ok

variable {C θ : ℝ} {r : ℕ} (hG : G.Ok N C θ r)
include hG

theorem vld_congr {ω : Fin N → Ty} {q : Q} {x y : I → Fin m} (h : ∀ c, G.row c = q → x c = y c) :
    G.Vld ω q x ↔ G.Vld ω q y := by
  have h1 : ∀ p ∈ G.forms q, pv p x = pv p y := fun p hp => pv_congr fun c hc => h c (hG.forms_sub q p hp c hc)
  rw [Vld, Vld, Inj, Inj]
  refine and_congr (Set.EqOn.injOn_iff fun p hp => h1 p hp) (forall₂_congr fun p hp => ?_)
  rw [h1 p hp]

theorem pass_congr {ω : Fin N → Ty} {j : J} {g : Dn} {x y : I → Fin m} (h : ∀ c, G.row c = G.dq g → x c = y c) :
    G.Pass ω j g x ↔ G.Pass ω j g y := by
  have h1 : ∀ p ∈ G.forms (G.dq g), pv p x = pv p y := fun p hp =>
    pv_congr fun c hc => h c (hG.forms_sub _ p hp c hc)
  have h2 : ∀ p ∈ G.ext j g, pv p x = pv p y := fun p hp => pv_congr fun c hc => h c (hG.ext_sub j g p hp c hc)
  rw [Pass, Pass]
  refine and_congr (Set.EqOn.injOn_iff fun p hp => ?_) (and_congr (forall₂_congr fun p hp => ?_)
    (forall₂_congr fun p hp => ?_))
  · rcases Finset.mem_union.1 (Finset.mem_coe.1 hp) with h3 | h3
    · exact h1 p h3
    · exact h2 p h3
  · rw [h1 p hp]
  · rw [h2 p hp]

omit hG in
/-- Two options of a family in the same row are equal. -/
theorem eq_of_row {ω : Fin N → Ty} {H : Finset (G.Opt ω)} (hH : (G.gm ω).IsMatching H) {e e' : G.Opt ω}
    (he : e ∈ H) (he' : e' ∈ H) (h : e.1.1 = e'.1.1) : e = e' := by
  by_contra hne
  refine Finset.disjoint_left.1 (hH e he e' he' hne) ((mem_vs e (vr e.1.1)).2 (rfl : e.1.1 = e.1.1)) ?_
  exact (mem_vs e' (vr e.1.1)).2 (h : e.1.1 = e'.1.1)

/-- Values of the same kind in different options of a family are different. -/
theorem pv_ne {ω : Fin N → Ty} {H : Finset (G.Opt ω)} (hH : (G.gm ω).IsMatching H) {e e' : G.Opt ω}
    (he : e ∈ H) (he' : e' ∈ H) (hne : e ≠ e') {p p' : Finset I × ℕ} (hp : p ∈ G.forms e.1.1)
    (hp' : p' ∈ G.forms e'.1.1) (hl : G.lab p = G.lab p') : pv p e.1.2 ≠ pv p' e'.1.2 := by
  intro h
  have hk := hG.lt_N _ p hp e.1.2
  refine Finset.disjoint_left.1 (hH e he e' he' hne)
    ((mem_vs e (vi (G.lab p, ⟨_, hk⟩))).2 ⟨p, hp, rfl, rfl⟩) ?_
  exact (mem_vs e' (vi (G.lab p, ⟨_, hk⟩))).2 ⟨p', hp', hl.symm, h.symm⟩

/-- An extension of a family of options has the properties `Init`. -/
theorem init_of_ext {ω : Fin N → Ty} {L : ℕ} {a : ℝ} {H : Finset (G.Opt ω)} (hH : H ∈ G.fam ω L a)
    {x : I → Fin m} (hx : ∀ e ∈ H, ∀ c, G.row c = e.1.1 → x c = e.1.2 c) : G.Init ω (rowsOf H) a x := by
  obtain ⟨-, hM, -, ha⟩ := Finset.mem_filter.1 hH
  refine ⟨fun q hq => ?_, fun q hq q' hq' hne p hp p' hp' hl => ?_, fun j => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
    exact (hG.vld_congr (hx e he)).2 e.2
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hq'
    rw [pv_congr fun c hc => hx e he c (hG.forms_sub _ p hp c hc),
      pv_congr fun c hc => hx e' he' c (hG.forms_sub _ p' hp' c hc)]
    exact hG.pv_ne hM he he' (fun h => hne (by rw [h])) hp hp' hl
  · refine (ha j).trans (le_of_eq ?_)
    unfold psi
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, rowsOf, Finset.mem_image]
      constructor
      · rintro ⟨e, he, h1, h2⟩
        exact ⟨⟨e, he, h1.symm⟩, (hG.pass_congr fun c hc => hx e he c (hc.trans h1)).2 h2⟩
      · rintro ⟨⟨e, he, h1⟩, h2⟩
        exact ⟨e, he, h1.symm, (hG.pass_congr fun c hc => hx e he c (hc.trans h1.symm)).1 h2⟩
    · intro e he e' he' hne
      refine Finset.disjoint_left.2 fun g hg hg' => hne (eq_of_row hM he he' ?_)
      exact (Finset.mem_filter.1 hg).2.1.symm.trans (Finset.mem_filter.1 hg').2.1

/-- The number of labelings of all places with prescribed labels in the row `q`. -/
theorem card_fixed (q : Q) (x : I → Fin m) :
    (Finset.univ.filter fun y : I → Fin m => ∀ c, G.row c = q → y c = x c).card *
      m ^ (Finset.univ.filter fun c => G.row c = q).card = m ^ m := by
  have h1 : (Finset.univ.filter fun y : I → Fin m => ∀ c, G.row c = q → y c = x c) =
      Fintype.piFinset fun c => if G.row c = q then {x c} else Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun c => ?_
    split_ifs with h <;> simp [h]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ c, (if G.row c = q then ({x c} : Finset (Fin m)) else Finset.univ).card =
      if G.row c = q then 1 else m := fun c => by split_ifs <;> simp
  rw [Finset.prod_congr rfl fun c _ => h2 c, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    ← pow_add]
  congr 1
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, hG.card_I]

/-- The number of families in the rows `Qs` that are extended by a given labeling. -/
theorem card_fam_ext_le {ω : Fin N → Ty} {L : ℕ} {a : ℝ} {Qs : Finset Q} (hQs : Qs.card = L) (x : I → Fin m) :
    ((G.fam ω L a).filter fun H => rowsOf H = Qs ∧ Ext H x).card *
      m ^ (G.places Qs).card ≤ m ^ (m * L) := by
  set A : Q → Finset (I → Fin m) := fun q => Finset.univ.filter fun y : I → Fin m => ∀ c, G.row c = q → y c = x c
    with hA
  have h1 : ((G.fam ω L a).filter fun H => rowsOf H = Qs ∧ Ext H x).card ≤
      (Fintype.piFinset fun q => if q ∈ Qs then A q else {x}).card := by
    refine Finset.card_le_card_of_injOn (fun H q => if h : ∃ e ∈ H, e.1.1 = q then h.choose.1.2 else x)
      (fun H hH => ?_) ?_
    · obtain ⟨hH1, hH2, hH3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hH)
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun q => ?_)
      have h2 : q ∈ Qs ↔ ∃ e ∈ H, e.1.1 = q := by rw [← hH2, rowsOf, Finset.mem_image]
      simp only
      by_cases h : ∃ e ∈ H, e.1.1 = q
      · rw [dite_eq_left h, ite_eq_left (h2.2 h), hA]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c hc => ?_⟩
        exact (hH3 _ h.choose_spec.1 c (hc.trans h.choose_spec.2.symm)).symm
      · rw [dite_eq_right h, ite_eq_right fun h' => h (h2.1 h')]
        exact Finset.mem_singleton_self _
    · intro H hH H' hH' hHH
      obtain ⟨hH1, hH2, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hH)
      obtain ⟨hH1', hH2', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hH')
      have hM := (Finset.mem_filter.1 hH1).2.1
      have hM' := (Finset.mem_filter.1 hH1').2.1
      have key : ∀ (H H' : Finset (G.Opt ω)), (G.gm ω).IsMatching H → (G.gm ω).IsMatching H' →
          rowsOf H = rowsOf H' →
          ((fun q => if h : ∃ e ∈ H, e.1.1 = q then h.choose.1.2 else x) =
            fun q => if h : ∃ e ∈ H', e.1.1 = q then h.choose.1.2 else x) → H ⊆ H' := by
        intro H H' hM hM' hr hf e he
        have h3 : ∃ e' ∈ H, e'.1.1 = e.1.1 := ⟨e, he, rfl⟩
        have h4 : ∃ e' ∈ H', e'.1.1 = e.1.1 := by
          have h7 : e.1.1 ∈ rowsOf H := Finset.mem_image_of_mem (fun e => e.1.1) he
          rw [hr] at h7
          exact Finset.mem_image.1 h7
        have h5 := congrFun hf e.1.1
        rw [dite_eq_left h3, dite_eq_left h4, eq_of_row hM h3.choose_spec.1 he h3.choose_spec.2] at h5
        have h6 : e = h4.choose := Subtype.ext (Prod.ext h4.choose_spec.2.symm h5)
        rw [h6]
        exact h4.choose_spec.1
      exact (key H H' hM hM' (hH2.trans hH2'.symm) hHH).antisymm
        (key H' H hM' hM (hH2'.trans hH2.symm) hHH.symm)
  refine (Nat.mul_le_mul_right _ h1).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have h2 : ∀ q, (if q ∈ Qs then A q else {x}).card = if q ∈ Qs then (A q).card else 1 := fun q => by
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun q _ => h2 q, Finset.prod_ite_mem, Finset.univ_inter]
  have h3 : (G.places Qs).card = ∑ q ∈ Qs, (Finset.univ.filter fun c => G.row c = q).card := by
    rw [places, Finset.card_eq_sum_card_fiberwise (f := G.row) (t := Qs) fun c hc => by simpa using hc]
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  rw [h3, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun q _ => hG.card_fixed q x, Finset.prod_const, hQs, ← pow_mul]

/-- Every family is extended by many bijections. -/
theorem le_card_ext {ω : Fin N → Ty} {L : ℕ} {a : ℝ} {H : Finset (G.Opt ω)} (hH1 : H ∈ G.fam ω L a) :
    (m - (G.places (rowsOf H)).card).factorial ≤ (Finset.univ.filter fun σ : I ≃ Fin m =>
      G.Init ω (rowsOf H) a σ ∧ Ext H σ).card := by
  have hM := (Finset.mem_filter.1 hH1).2.1
  have hex : ∀ c : {c // c ∈ G.places (rowsOf H)}, ∃ e ∈ H, e.1.1 = G.row c.1 := fun c =>
    Finset.mem_image.1 (Finset.mem_filter.1 c.2).2
  choose ee hee1 hee2 using hex
  have hinj : Function.Injective fun c : {c // c ∈ G.places (rowsOf H)} => (ee c).1.2 c.1 := by
    intro c c' hcc
    have hv : pv ({c.1}, 0) (ee c).1.2 = pv ({c'.1}, 0) (ee c').1.2 := by
      simp only [pv, val, Finset.sum_singleton, add_zero]
      simp only at hcc
      rw [hcc]
    have hm1 := hG.lab_mem c.1
    have hm2 := hG.lab_mem c'.1
    rw [← hee2 c] at hm1
    rw [← hee2 c'] at hm2
    by_cases he : ee c = ee c'
    · rw [← he] at hv hm2
      have h3 := (ee c).2.1 hm1 hm2 hv
      exact Subtype.ext (Finset.singleton_injective (Prod.ext_iff.1 h3).1)
    · refine absurd hv (hG.pv_ne hM (hee1 c) (hee1 c') he hm1 hm2 ?_)
      rw [(hG.lab_iff _ _ hm1).2 ⟨_, rfl⟩, (hG.lab_iff _ _ hm2).2 ⟨_, rfl⟩]
  have h2 := card_fiber (α := I) (β := Fin m) (by rw [hG.card_I, Fintype.card_fin])
    (Function.Embedding.subtype fun c => c ∈ G.places (rowsOf H)) _ hinj
  rw [hG.card_I, Fintype.card_coe] at h2
  rw [← h2]
  refine Finset.card_le_card fun σ hσ => ?_
  have h3 := (Finset.mem_filter.1 hσ).2
  have h4 : Ext H σ := by
    intro e he c hc
    have h5 : c ∈ G.places (rowsOf H) := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [hc]; exact Finset.mem_image_of_mem _ he⟩
    have h6 := h3 ⟨c, h5⟩
    rw [eq_of_row hM (hee1 ⟨c, h5⟩) he ((hee2 ⟨c, h5⟩).trans hc)] at h6
    exact h6
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hG.init_of_ext hH1 h4, h4⟩

/-- The families in the rows `Qs` against the bijections with the properties `Init`. -/
theorem card_fam_le (ω : Fin N → Ty) {L : ℕ} {a : ℝ} {Qs : Finset Q} (hQs : Qs.card = L) :
    ((G.fam ω L a).filter fun H => rowsOf H = Qs).card * ((m - (G.places Qs).card).factorial *
      m ^ (G.places Qs).card) ≤ m ^ (m * L) *
        (Finset.univ.filter fun σ : I ≃ Fin m => G.Init ω Qs a σ).card := by
  refine double_count (fun (H : Finset (G.Opt ω)) (σ : I ≃ Fin m) => Ext H σ) (fun H hH => ?_) fun σ _ => ?_
  · obtain ⟨hH1, rfl⟩ := Finset.mem_filter.1 hH
    refine (hG.le_card_ext hH1).trans (Finset.card_le_card fun σ hσ => ?_)
    have h := (Finset.mem_filter.1 hσ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩, h.2⟩
  · refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun H hH => ?_))
      (hG.card_fam_ext_le (ω := ω) (a := a) hQs σ)
    rw [Finset.mem_filter, Finset.mem_filter] at hH
    exact Finset.mem_filter.2 ⟨hH.1.1, hH.1.2, hH.2⟩

/-- The bijections with the properties `Init` for some types. -/
def inits (G : TModel I Q Dn J m) (N : ℕ) (Qs : Finset Q) (a : ℝ) : Finset (I ≃ Fin m) :=
  Finset.univ.filter fun σ : I ≃ Fin m => ∃ ω : Fin N → Ty, G.Init ω Qs a σ

/-- The mean over the types of the number of bijections with the properties `Init`: a bijection fits the types
only if every label in the rows `Qs` has an accepted type. -/
theorem pE_card_init_le {pc : I → ℝ} (hpc : ∀ c, ∀ k, 1 ≤ k → k ≤ m → G.pi N ({c}, 0) k = pc c) (Qs : Finset Q)
    (a : ℝ) : pE (fun i : Fin N => G.pr i) (fun ω =>
      ((Finset.univ.filter fun σ : I ≃ Fin m => G.Init ω Qs a σ).card : ℝ)) ≤
        (inits G N Qs a).card * ∏ c ∈ G.places Qs, pc c := by
  have h1 : ∀ ω : Fin N → Ty, ((Finset.univ.filter fun σ : I ≃ Fin m => G.Init ω Qs a σ).card : ℝ) ≤
      ∑ σ ∈ inits G N Qs a, pW ((G.places Qs).image fun c => ({c}, 0)) (fun p t => G.ac p t) σ ω := by
    intro ω
    have h2 : (Finset.univ.filter fun σ : I ≃ Fin m => G.Init ω Qs a σ) ⊆ inits G N Qs a := fun σ hσ =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, (Finset.mem_filter.1 hσ).2⟩
    have h0 : ∀ σ : I ≃ Fin m, 0 ≤ pW ((G.places Qs).image fun c => ({c}, 0)) (fun p t => G.ac p t) σ ω := fun σ =>
      pW_nonneg (fun p _ t => (ac_mem p t).1) _ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h2 fun σ _ _ => h0 σ)
    rw [← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have h3 := (Finset.mem_filter.1 hσ).2
    rw [pW]
    refine le_of_eq (Finset.prod_eq_one fun p hp => ?_).symm
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hp
    exact ite_eq_left ((h3.vld _ (Finset.mem_filter.1 hc).2).2 _ (hG.lab_mem c))
  refine (pE_mono hG.isProb h1).trans ?_
  rw [pE_sum]
  have h2 : ∀ σ ∈ inits G N Qs a, pE (fun i : Fin N => G.pr i)
      (pW ((G.places Qs).image fun c => ({c}, 0)) (fun p t => G.ac p t) (σ : I → Fin m)) =
        ∏ c ∈ G.places Qs, pc c := by
    intro σ _
    have hs : ∀ c c' : I, (({c}, 0) : Finset I × ℕ) = ({c'}, 0) → c = c' := fun c c' h =>
      Finset.singleton_injective (Prod.ext_iff.1 h).1
    have hv : ∀ c : I, pv (({c}, 0) : Finset I × ℕ) (σ : I → Fin m) = (σ c : ℕ) + 1 := fun c => by
      simp [pv, val]
    rw [pE_pW hG.pr_sum _ _ _ ?_, Finset.prod_image fun c _ c' _ h => hs c c' h]
    · refine Finset.prod_congr rfl fun c _ => ?_
      rw [← hpc c (pv (({c}, 0) : Finset I × ℕ) (σ : I → Fin m)) (by rw [hv]; omega) (by rw [hv]; exact (σ c).2)]
      rfl
    · intro p hp p' hp' h
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp')
      simp only [hv] at h
      rw [σ.injective (Fin.ext (by omega) : σ c = σ c')]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

end Ok

end TModel

end AntimagicTrees
