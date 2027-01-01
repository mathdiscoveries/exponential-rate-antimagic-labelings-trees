/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Rooted
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.SuccBound
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.TreeDegrees

/-!
# The upper bound for the number of antimagic labelings

Section 11 of the written proof. The tree is rooted at a leaf. A vertex of degree two then has one child, and
the label of its child edge is the successor of the label of its parent edge. The record of a labeling consists
of the labels of the edges that are not the child edge of a vertex of degree two, and of the set of the labels
that have a successor.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

variable {m : ℕ} {T : SimpleGraph (Fin (m + 1))}

namespace Rooting

variable (R : Rooting T)

/-- The edges whose lower end has degree two. -/
def twos : Finset R.Coord := Finset.univ.filter fun v => T.degree v.1 = 2

theorem card_twos (hroot : T.degree R.root = 1) : R.twos.card = numDegree T 2 := by
  rw [numDegree, twos]
  refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_) (fun v _ w _ h => Subtype.ext h) fun v hv => ?_
  · simpa using hv
  · have h : T.degree v = 2 := by simpa using hv
    exact ⟨⟨v, fun h' => by rw [h', hroot] at h; omega⟩, by simpa using h, rfl⟩

/-- A vertex of degree two other than the root has one child. -/
theorem exists_child {v : R.Coord} (hv : v ∈ R.twos) : ∃ c : R.Coord, R.children v.1 = {c} := by
  have h : T.degree v.1 = 2 := by simpa [twos] using hv
  rw [R.degree_eq_card_star, star_eq, Finset.card_insert_of_notMem (R.self_notMem_children v)] at h
  exact Finset.card_eq_one.1 (by omega)

/-- **Records** (Section 11): the number of antimagic labelings is at most the number of records times the
largest number of successor maps. -/
theorem antimagicCount_le (hroot : T.degree R.root = 1) (N : ℕ)
    (hN : ∀ S K : Finset (Fin m), S.card = numDegree T 2 → K.card = numDegree T 2 → (succMaps S K).card ≤ N) :
    antimagicCount T ≤ N * (m ^ (m - numDegree T 2) * m.choose (numDegree T 2)) := by
  have hch : ∀ v : R.twos, ∃ c : R.Coord, R.children v.1.1 = {c} := fun v => R.exists_child v.2
  choose c hc using hch
  have hpar : ∀ v : R.twos, R.par (c v).1 = v.1.1 := fun v =>
    R.mem_children.1 (by rw [hc]; exact Finset.mem_singleton_self _)
  have hcinj : Function.Injective c := fun v w h => Subtype.ext (Subtype.ext (by rw [← hpar, ← hpar, h]))
  set C : Finset R.Coord := Finset.univ.image c with hC
  have hCcard : C.card = numDegree T 2 := by
    rw [hC, Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_coe, R.card_twos hroot]
  set G : Finset (R.Coord ≃ Fin m) := Finset.univ.filter fun L => Function.Injective (R.vsum (R.lab L)) with hG
  have hAG : antimagicCount T = G.card := by
    rw [R.antimagicCount_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let rec' : (R.Coord ≃ Fin m) → ({w : R.Coord // w ∉ C} → Fin m) × Finset (Fin m) := fun L =>
    (fun w => L w.1, R.twos.image L)
  have hmaps : ∀ L ∈ G, rec' L ∈
      (Finset.univ : Finset ({w : R.Coord // w ∉ C} → Fin m)) ×ˢ Finset.powersetCard (numDegree T 2) Finset.univ := by
    intro L _
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩⟩
    rw [← R.card_twos hroot]
    exact Finset.card_image_of_injective _ L.injective
  have hcardrec : ((Finset.univ : Finset ({w : R.Coord // w ∉ C} → Fin m)) ×ˢ
      Finset.powersetCard (numDegree T 2) (Finset.univ : Finset (Fin m))).card =
      m ^ (m - numDegree T 2) * m.choose (numDegree T 2) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin]
    congr 2
    rw [Fintype.card_subtype_compl, R.card_coord, Fintype.card_coe, hCcard]
  rw [hAG, ← hcardrec]
  refine Finset.card_le_mul_card_image_of_maps_to hmaps N ?_
  rintro ⟨f, S⟩ hS
  have hScard : S.card = numDegree T 2 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hS).2).2
  rcases (G.filter fun L => rec' L = (f, S)).eq_empty_or_nonempty with he | ⟨L0, hL0⟩
  · rw [he]; exact Nat.zero_le _
  -- the labels of the child edges of the vertices of degree two
  set K : Finset (Fin m) := C.image L0 with hK
  have hKcard : K.card = numDegree T 2 := by
    rw [hK, Finset.card_image_of_injective _ L0.injective, hCcard]
  refine le_trans ?_ (hN S K hScard hKcard)
  have hrec : ∀ L ∈ G.filter fun L => rec' L = (f, S),
      (∀ w, w ∉ C → L w = L0 w) ∧ (∀ v ∈ R.twos, L v ∈ S) ∧ (∀ i ∈ S, L.symm i ∈ R.twos) := by
    intro L hL
    have h1 := (Finset.mem_filter.1 hL).2
    have h2 := (Finset.mem_filter.1 hL0).2
    have h3 : R.twos.image L = S := congrArg Prod.snd h1
    refine ⟨fun w hw => ?_, fun v hv => ?_, fun i hi => ?_⟩
    · exact congrFun ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm) ⟨w, hw⟩
    · rw [← h3]; exact Finset.mem_image_of_mem _ hv
    · rw [← h3] at hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      rwa [L.symm_apply_apply]
  have hKmem : ∀ L ∈ G.filter fun L => rec' L = (f, S), ∀ v, L (c v) ∈ K := by
    intro L hL v
    by_contra h
    have h1 : L0.symm (L (c v)) ∉ C := fun h2 => h (Finset.mem_image.2 ⟨_, h2, L0.apply_symm_apply _⟩)
    have h2 := (hrec L hL).1 _ h1
    rw [L0.apply_symm_apply] at h2
    rw [L.injective h2] at h1
    exact h1 (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  -- the successor map of a labeling
  let g : (R.Coord ≃ Fin m) → S → Fin (2 * m) := fun L i =>
    if h : L.symm i.1 ∈ R.twos then ⟨(i.1 : ℕ) + L (c ⟨L.symm i.1, h⟩) + 1, by omega⟩ else
      ⟨0, by have := i.1.isLt; omega⟩
  have hg : ∀ L ∈ G.filter fun L => rec' L = (f, S), ∀ i : S, ∃ v : R.twos, L v.1 = i.1 ∧
      (g L i : ℕ) = (i.1 : ℕ) + L (c v) + 1 := by
    intro L hL i
    have h := (hrec L hL).2.2 i.1 i.2
    refine ⟨⟨_, h⟩, L.apply_symm_apply _, ?_⟩
    simp only [g, dite_eq_left h]
  refine Finset.card_le_card_of_injOn g (fun L hL => ?_) fun L hL L' hL' h => ?_
  · have hgood : Function.Injective (R.vsum (R.lab L)) :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hL)).1).2
    have hv : ∀ v : R.twos, R.vsum (R.lab L) v.1.1 = L v.1 + L (c v) + 2 := by
      intro v
      rw [R.vsum_coe, hc, Finset.sum_singleton, lab, lab]
      omega
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩)
    · intro i i' hii
      obtain ⟨a, ha1, ha2⟩ := hg L hL i
      obtain ⟨b, hb1, hb2⟩ := hg L hL i'
      have h1 := hgood (a₁ := a.1.1) (a₂ := b.1.1) (by
        rw [hv, hv, ha1, hb1]
        have := congrArg Fin.val hii
        omega)
      have h2 : a.1 = b.1 := Subtype.ext h1
      exact Subtype.ext (by rw [← ha1, ← hb1, h2])
    · intro i
      obtain ⟨a, ha1, ha2⟩ := hg L hL i
      exact ⟨_, hKmem L hL a, ha2⟩
    · intro i i' hii h
      obtain ⟨a, ha1, ha2⟩ := hg L hL i
      obtain ⟨b, hb1, hb2⟩ := hg L hL i'
      have h1 : L (c a) = L (c b) := Fin.ext (by omega)
      have h2 := hcinj (L.injective h1)
      exact hii (Subtype.ext (by rw [← ha1, ← hb1, h2]))
  · -- the labels are recovered from the root downwards
    have hstep : ∀ n, ∀ w : R.Coord, R.depth w.1 = n → L w = L' w := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hw
        by_cases hwC : w ∈ C
        · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hwC
          have h1 := R.depth_par (c v).1 (c v).2
          rw [hpar] at h1
          have h2 := ih (R.depth v.1.1) (by omega) v.1 rfl
          let i : S := ⟨L v.1, (hrec L hL).2.1 _ v.2⟩
          obtain ⟨a, ha1, ha2⟩ := hg L hL i
          obtain ⟨b, hb1, hb2⟩ := hg L' hL' i
          have h3 : a = v := Subtype.ext (L.injective ha1)
          have h4 : b = v := Subtype.ext (L'.injective (hb1.trans h2))
          rw [h3] at ha2
          rw [h4] at hb2
          have h5 := congrArg Fin.val (congrFun h i)
          exact Fin.ext (by omega)
        · rw [(hrec L hL).1 w hwC, (hrec L' hL').1 w hwC]
    exact Equiv.ext fun w => hstep _ w rfl

end Rooting

/-- For `0 < h ≤ m`, `0 < ℓ ≤ m` and `h ≤ 2 ℓ` the value of `x log (e m / x)` at `h` is at most twice its value at `ℓ`. -/
theorem mul_log_le {m h l : ℝ} (hh : 0 < h) (hhm : h ≤ m) (hl : 0 < l) (hlm : l ≤ m) (hhl : h ≤ 2 * l) :
    h * Real.log (Real.exp 1 * m / h) ≤ 2 * (l * Real.log (Real.exp 1 * m / l)) := by
  have hm : 0 < m := hh.trans_le hhm
  have e : ∀ x, 0 < x → Real.log (Real.exp 1 * m / x) = 1 + Real.log m - Real.log x := fun x hx => by
    rw [Real.log_div (by positivity) hx.ne', Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  rw [e h hh, e l hl]
  rcases le_total (2 * l) m with h1 | h1
  · -- the tangent of `x log x` at `2 l`
    have h2 := Real.log_le_sub_one_of_pos (x := 2 * l / h) (by positivity)
    rw [Real.log_div (by positivity) hh.ne', Real.log_mul (by norm_num) hl.ne'] at h2
    have h3 : h * (2 * l / h - 1) = 2 * l - h := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 hh.le
    rw [h3] at h4
    have h5 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hl.ne'] at h5
    have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  · have h2 := Real.log_le_sub_one_of_pos (x := m / h) (by positivity)
    rw [Real.log_div hm.ne' hh.ne'] at h2
    have h3 : h * (m / h - 1) = m - h := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 hh.le
    rw [h3] at h4
    have h5 := Real.log_le_log hl hlm
    nlinarith

/-- **The upper bound in (B)**, for a tree that has an antimagic labeling. -/
theorem exists_upper_bound :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      0 < antimagicCount T →
        Real.log (antimagicCount T / m.factorial) ≤
          -gamma * m + C₀ * (numDegree T 1 * Real.log (Real.exp 1 * m / numDegree T 1)) + δ * m := by
  obtain ⟨u, v, M, hp⟩ := exists_isPotential
  have hM := hp.M_nonneg
  refine ⟨6 + 4 * M, by positivity, fun δ hδ => ?_⟩
  obtain ⟨m₀, hm₀, hmain⟩ := log_card_succMaps_le hp hδ
  refine ⟨m₀ + 1, fun m hm T hT hpos => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hdeg := numDegree_add hT hm1
  have hb := numBranch_add_two_le hT hm1
  obtain ⟨r, hr⟩ : ∃ r, T.degree r = 1 := by
    have h1 : 0 < numDegree T 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.1 h1
    exact ⟨r, (Finset.mem_filter.1 hr).2⟩
  obtain ⟨R, hR⟩ := exists_rooting hT r
  set n := numDegree T 2 with hn
  set l := numDegree T 1 with hl
  set h := m - n with hh
  have hnm : n + h = m := by omega
  have hh1 : 1 ≤ h := by omega
  have hhl : h ≤ 2 * l := by omega
  have hlm : l ≤ m := numDegree_one_le hT (by omega)
  set B : ℝ := n * (Real.log m - 2) + (2 * m - n) * (Real.log m - 1) - m * (gamma - 1) + 2 * (m - n) * M + δ * m -
    Real.log (2 * m - n).factorial with hB
  have hcount := R.antimagicCount_le (by rw [hR, hr]) ⌊Real.exp B⌋₊ fun S K hS hK => by
    refine Nat.le_floor ?_
    rcases (succMaps S K).eq_empty_or_nonempty with he | he
    · rw [he]; simpa using (Real.exp_pos _).le
    · have h1 := hmain m (by omega) S K (hS.trans hK.symm) he
      rw [hS, ← hn] at h1
      have h2 : (0 : ℝ) < (succMaps S K).card := by exact_mod_cast he.card_pos
      rw [← Real.log_le_iff_le_exp h2]
      linarith
  rw [← hn, ← hh] at hcount
  have hchoose : m.choose n = m.choose h := by rw [hh, Nat.choose_symm (by omega)]
  rw [hchoose] at hcount
  have hA : (0 : ℝ) < antimagicCount T := by exact_mod_cast hpos
  have hC : (0 : ℝ) < m.choose h := by exact_mod_cast Nat.choose_pos (by omega)
  have hcount' : (antimagicCount T : ℝ) ≤ Real.exp B * ((m : ℝ) ^ h * m.choose h) := by
    have h1 : (antimagicCount T : ℝ) ≤ (⌊Real.exp B⌋₊ : ℝ) * ((m : ℝ) ^ h * m.choose h) := by exact_mod_cast hcount
    exact h1.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (by positivity))
  have hlog := Real.log_le_log hA hcount'
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul (by positivity) hC.ne',
    Real.log_pow] at hlog
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [Real.log_div hA.ne' hf.ne']
  have h1 := log_choose_le m h hh1 (by omega)
  have hnmR : (n : ℝ) + h = m := by exact_mod_cast hnm
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh1
  have hlR : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hlmR : (l : ℝ) ≤ m := by exact_mod_cast hlm
  have hhlR : (h : ℝ) ≤ 2 * l := by exact_mod_cast hhl
  have hhmR : (h : ℝ) ≤ m := by exact_mod_cast (by omega : h ≤ m)
  have h2 := mul_log_le hhR hhmR hlR hlmR hhlR
  have h3 : (l : ℝ) ≤ l * Real.log (Real.exp 1 * m / l) := by
    refine le_mul_of_one_le_right hlR.le ?_
    rw [Real.log_div (by positivity) hlR.ne', Real.log_mul (Real.exp_pos 1).ne' hmR.ne', Real.log_exp]
    linarith [Real.log_le_log hlR hlmR]
  have h4 := log_factorial_ge m
  have h5 := log_factorial_ge (2 * m - n)
  have h6 : ((2 * m - n : ℕ) : ℝ) = m + h := by
    have : 2 * m - n = m + h := by omega
    rw [this]; push_cast; ring
  rw [h6] at h5
  have h7 : ((m : ℝ) + h) * Real.log m ≤ (m + h) * Real.log (m + h) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hmR (by linarith)) (by positivity)
  set φ := (l : ℝ) * Real.log (Real.exp 1 * m / l) with hφ
  have h8 : (2 + 2 * M) * h ≤ (2 + 2 * M) * (2 * φ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h9 : (n : ℝ) = m - h := by linarith
  rw [hB, h9] at hlog
  nlinarith

end AntimagicTrees
