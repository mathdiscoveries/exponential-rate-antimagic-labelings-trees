/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.DualMax
public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.DualBound

/-!
# The form of the minimizer (Lemma 2.2 of the written proof)

The first-order conditions show that the maximizer of the dual functional under `|u| ≤ 73` does not touch the
constraint. So `f(x, y) = e^(u(x) + u(y) + v(x + y))` has uniform marginals and `1 - Tf = e^v`, and by weak
duality `f` is a minimizer. The function `u` can be chosen continuous.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

variable {u v : ℝ → ℝ} {M : ℝ}

/-- The function `q(x) = ∫₀¹ e^(u(y) + v(x + y)) dy`. -/
def rowInt (u v : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Set.Icc (0 : ℝ) 1, Real.exp (u y + v (x + y))

theorem integrableOn_row (hu : Measurable u) (hv : Measurable v) (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M)
    (x : ℝ) : IntegrableOn (fun y => Real.exp (u y + v (x + y))) (Set.Icc 0 1) :=
  integrableOn_of_bdd (by simp) (Real.measurable_exp.comp (hu.add (hv.comp (measurable_const.add measurable_id))))
    (M := Real.exp (2 * M)) fun y => abs_exp_le ((abs_add_le _ _).trans (by linarith [hM y, hN (x + y)]))

theorem integral_exp_potential_mul (hu : Measurable u) (hv : Measurable v) (hM : ∀ x, |u x| ≤ M)
    (hN : ∀ x, |v x| ≤ M) {φ : ℝ → ℝ} (hφ : Measurable φ) {K : ℝ} (hK : ∀ x, |φ x| ≤ K) :
    ∫ q in square, Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) * φ q.1 =
      ∫ x in Set.Icc (0 : ℝ) 1, φ x * (Real.exp (u x) * rowInt u v x) := by
  have hi : IntegrableOn (fun q : ℝ × ℝ => Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) * φ q.1) square :=
    (integrableOn_exp_potential hu hv hM hN).mul_bdd (c := K) (hφ.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => hK _)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only
  rw [rowInt, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [← Real.exp_add]
  rw [add_assoc]
  ring

theorem integral_exp_potential_swap {φ : ℝ → ℝ} :
    ∫ q in square, Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) * φ q.2 =
      ∫ q in square, Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) * φ q.1 := by
  have h := measurePreserving_swap'.setIntegral_preimage_emb measurableEmbedding_swap'
    (fun q : ℝ × ℝ => Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) * φ q.1) square
  rw [swap_preimage] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_square fun q _ => ?_
  simp only
  rw [add_comm (u q.1), add_comm q.1]

/-- **The first-order condition** in the direction `φ`. -/
theorem first_order (hu : Measurable u) (hv : Measurable v) (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ ε, 0 < ε → ε ≤ δ → dualJ (fun x => u x + ε * φ x) v ≤ dualJ u v) :
    ∫ x in Set.Icc (0 : ℝ) 1, φ x * (1 - Real.exp (u x) * rowInt u v x) ≤ 0 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set P : ℝ × ℝ → ℝ := fun q => Real.exp (u q.1 + u q.2 + v (q.1 + q.2)) with hP
  have iP : IntegrableOn P square := integrableOn_exp_potential hu hv hM hN
  have mφ1 : Measurable fun q : ℝ × ℝ => φ q.1 := hφ.comp measurable_fst
  have mφ2 : Measurable fun q : ℝ × ℝ => φ q.2 := hφ.comp measurable_snd
  have i1 : IntegrableOn (fun q => P q * φ q.1) square :=
    iP.mul_bdd (c := 1) mφ1.aestronglyMeasurable (Eventually.of_forall fun q => hφ1 _)
  have i2 : IntegrableOn (fun q => P q * φ q.2) square :=
    iP.mul_bdd (c := 1) mφ2.aestronglyMeasurable (Eventually.of_forall fun q => hφ1 _)
  have ku : IntegrableOn u (Set.Icc 0 1) := integrableOn_of_bdd (by simp) hu hM
  have kφ : IntegrableOn φ (Set.Icc 0 1) := integrableOn_of_bdd (by simp) hφ hφ1
  set E := ∫ q in square, P q with hE
  set a := ∫ x in Set.Icc (0 : ℝ) 1, φ x with ha
  set b := ∫ q in square, P q * φ q.1 with hb
  have hb2 : ∫ q in square, P q * φ q.2 = b := integral_exp_potential_swap
  have key : ∀ ε, 0 < ε → ε ≤ min δ (1 / 2) → 2 * a - 2 * b ≤ ε * (4 * E) := by
    intro ε hε hε'
    have h1 := hmax ε hε (hε'.trans (min_le_left _ _))
    have hε2 : ε ≤ 1 / 2 := hε'.trans (min_le_right _ _)
    have bu' : ∀ x, |u x + ε * φ x| ≤ M + 1 := fun x => by
      refine (abs_add_le _ _).trans (add_le_add (hM x) ?_)
      rw [abs_mul, abs_of_pos hε]
      nlinarith [hφ1 x, abs_nonneg (φ x)]
    have iP' := integrableOn_exp_potential (u := fun x => u x + ε * φ x) (hu.add (hφ.const_mul ε)) hv bu'
      fun x => (hN x).trans (by linarith)
    have e1 : ∫ x in Set.Icc (0 : ℝ) 1, (u x + ε * φ x) = (∫ x in Set.Icc (0 : ℝ) 1, u x) + ε * a := by
      rw [integral_add ku (Integrable.const_mul kφ ε), integral_const_mul]
    have h2 : ∫ q in square, Real.exp (u q.1 + ε * φ q.1 + (u q.2 + ε * φ q.2) + v (q.1 + q.2)) ≤
        ∫ q in square, (P q + ε * (P q * φ q.1) + ε * (P q * φ q.2) + ε ^ 2 * 4 * P q) := by
      refine integral_mono iP' (iadd (iadd (iadd iP (Integrable.const_mul i1 ε)) (Integrable.const_mul i2 ε))
        (Integrable.const_mul iP _)) fun q => ?_
      set z := ε * (φ q.1 + φ q.2) with hz
      have h3 : |φ q.1 + φ q.2| ≤ 2 := (abs_add_le _ _).trans (by linarith [hφ1 q.1, hφ1 q.2])
      have h4 : |z| ≤ 1 := by
        rw [hz, abs_mul, abs_of_pos hε]
        nlinarith [abs_nonneg (φ q.1 + φ q.2)]
      have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h4)).2
      have h6 : z ^ 2 ≤ ε ^ 2 * 4 := by
        rw [hz, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := sq_le_sq' (by linarith [(abs_le.1 h3).1] : -2 ≤ φ q.1 + φ q.2) (abs_le.1 h3).2
        linarith
      have h7 : Real.exp (u q.1 + ε * φ q.1 + (u q.2 + ε * φ q.2) + v (q.1 + q.2)) = P q * Real.exp z := by
        rw [hP, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have h8 : 0 < P q := Real.exp_pos _
      simp only
      rw [h7]
      have h9 : P q * Real.exp z ≤ P q * (1 + z + ε ^ 2 * 4) :=
        mul_le_mul_of_nonneg_left (by linarith) h8.le
      refine h9.trans (le_of_eq ?_)
      rw [hz]
      ring
    rw [integral_add (iadd (iadd iP (Integrable.const_mul i1 ε)) (Integrable.const_mul i2 ε))
      (Integrable.const_mul iP _), integral_add (iadd iP (Integrable.const_mul i1 ε)) (Integrable.const_mul i2 ε),
      integral_add iP (Integrable.const_mul i1 ε), integral_const_mul, integral_const_mul, integral_const_mul,
      hb2] at h2
    simp only [dualJ, e1] at h1
    have h10 : ε * (2 * a - 2 * b) ≤ ε * (ε * (4 * E)) := by
      change _ - (∫ q in square, Real.exp (u q.1 + ε * φ q.1 + (u q.2 + ε * φ q.2) + v (q.1 + q.2))) ≤
        _ - ∫ q in square, P q at h1
      linarith
    exact le_of_mul_le_mul_left h10 hε
  have h1 : 2 * a - 2 * b ≤ 0 := by
    have hE0 : 0 ≤ E := integral_nonneg fun q => (Real.exp_pos _).le
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h2 := key (min (min δ (1 / 2)) (η / (4 * E + 1))) (by positivity) (min_le_left _ _)
    have h3 : min (min δ (1 / 2)) (η / (4 * E + 1)) * (4 * E) ≤ η / (4 * E + 1) * (4 * E + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h3
    linarith
  have hb' : b = ∫ x in Set.Icc (0 : ℝ) 1, φ x * (Real.exp (u x) * rowInt u v x) :=
    integral_exp_potential_mul hu hv hM hN hφ hφ1
  have i3 : IntegrableOn (fun x => φ x * (Real.exp (u x) * rowInt u v x)) (Set.Icc 0 1) := by
    have h := i1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    refine h.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
    simp only [hP]
    rw [rowInt, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← Real.exp_add]
    rw [add_assoc]
    ring
  have h2 : ∫ x in Set.Icc (0 : ℝ) 1, φ x * (1 - Real.exp (u x) * rowInt u v x) = a - b := by
    rw [hb', ha, ← integral_sub kφ i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [h2]
  linarith

theorem measurable_rowInt (hu : Measurable u) (hv : Measurable v) : Measurable (rowInt u v) := by
  have h : Measurable (Function.uncurry fun x y => Real.exp (u y + v (x + y))) :=
    Real.measurable_exp.comp ((hu.comp measurable_snd).add (hv.comp (measurable_fst.add measurable_snd)))
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).measurable

theorem rowInt_le (hu : Measurable u) (hv : Measurable v) (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M)
    {K : ℝ} (hv0 : ∀ s, v s ≤ 0) (hK : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), u x ≤ K) (x : ℝ) :
    rowInt u v x ≤ Real.exp K := by
  have h1 : rowInt u v x ≤ ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp K := by
    refine integral_mono_ae (integrableOn_row hu hv hM hN x) (integrableOn_const (by simp)) ?_
    filter_upwards [hK] with y hy
    exact Real.exp_le_exp.2 (by linarith [hv0 (x + y)])
  simpa using h1

/-- Step 3 of Lemma 2.2, the lower bound for `q` by Jensen's inequality. -/
theorem le_rowInt (hu : Measurable u) (hv : Measurable v) (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ M)
    (h0 : 0 ≤ dualJ u v) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Real.exp (-72) ≤ rowInt u v x := by
  have h1 := integral_abs_u_le hu hv hM hN h0
  have h2 := integral_abs_potential_le hu hv hM hN h0
  have h3 := integral_abs_shift_le hv hN hx
  have h4 : 0 ≤ ∫ q in square, |u q.1 + u q.2 + v (q.1 + q.2)| := integral_nonneg fun _ => abs_nonneg _
  have mv : Measurable fun y => v (x + y) := hv.comp (measurable_const.add measurable_id)
  have i1 : IntegrableOn u (Set.Icc 0 1) := integrableOn_of_bdd (by simp) hu hM
  have i2 : IntegrableOn (fun y => v (x + y)) (Set.Icc 0 1) := integrableOn_of_bdd (by simp) mv fun y => hN _
  set c := ∫ y in Set.Icc (0 : ℝ) 1, (u y + v (x + y)) with hc
  have h5 : -72 ≤ c := by
    rw [hc, integral_add i1 i2]
    have h6 := (abs_le.1 (abs_integral_le_integral_abs (f := u) (μ := volume.restrict (Set.Icc (0 : ℝ) 1)))).1
    have h7 := (abs_le.1 (abs_integral_le_integral_abs (f := fun y => v (x + y))
      (μ := volume.restrict (Set.Icc (0 : ℝ) 1)))).1
    linarith
  have h6 : ∫ y in Set.Icc (0 : ℝ) 1, (Real.exp c * (u y + v (x + y)) + Real.exp c * (1 - c)) ≤ rowInt u v x := by
    refine integral_mono (iadd (Integrable.const_mul (iadd i1 i2) _) (integrableOn_const (by simp)))
      (integrableOn_row hu hv hM hN x) fun y => ?_
    have h7 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u y + v (x + y) - c)) (Real.exp_pos c).le
    rw [← Real.exp_add, add_sub_cancel] at h7
    simp only
    linarith
  rw [integral_add (Integrable.const_mul (iadd i1 i2) _) (integrableOn_const (by simp)), integral_const_mul,
    ← hc] at h6
  have h8 : ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp c * (1 - c) = Real.exp c * (1 - c) := by simp
  rw [h8] at h6
  calc Real.exp (-72) ≤ Real.exp c := Real.exp_le_exp.2 h5
    _ = Real.exp c * c + Real.exp c * (1 - c) := by ring
    _ ≤ _ := h6

theorem ae_notMem_of_integral_nonpos {A : Set ℝ} (hA : MeasurableSet A) (hAs : A ⊆ Set.Icc 0 1) {g : ℝ → ℝ}
    (hg : Measurable g) {K : ℝ} (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ K) (hpos : ∀ x ∈ A, 0 < g x)
    (h : ∫ x in A, g x ≤ 0) : ∀ᵐ x, x ∉ A := by
  have hi : IntegrableOn g A := Measure.integrableOn_of_bounded (M := K)
    (measure_ne_top_of_subset hAs (by simp)) hg.aestronglyMeasurable
    ((ae_restrict_iff' hA).2 (Eventually.of_forall fun x hx => hK x (hAs hx)))
  have h0 : 0 ≤ᵐ[volume.restrict A] g := (ae_restrict_iff' hA).2 (Eventually.of_forall fun x hx => (hpos x hx).le)
  have h1 : ∫ x in A, g x = 0 := le_antisymm h (integral_nonneg_of_ae h0)
  have h2 := (ae_restrict_iff' hA).1 ((integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h1)
  filter_upwards [h2] with x hx hxA
  exact (hpos x hxA).ne' (hx hxA)

/-- Steps 1 to 3 of Lemma 2.2: a bounded function with `e^u q = 1` almost everywhere on `[0, 1]`. -/
theorem exists_critical : ∃ u : ℝ → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 73) ∧
    ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) 1 → Real.exp (u x) * rowInt u (optV u) x = 1 := by
  obtain ⟨u, hu, huM, hmax⟩ := exists_box_maximizer (M := 73) (by norm_num)
  set K := Real.exp 73 * Real.exp 73 with hK
  have hMK : (73 : ℝ) ≤ K := by
    have h1 := Real.add_one_le_exp (73 : ℝ)
    nlinarith
  have hv := (continuous_optV hu huM).measurable
  have hvK := abs_optV_le hu huM
  have huK : ∀ x, |u x| ≤ K := fun x => (huM x).trans hMK
  have hmax' : ∀ w : ℝ → ℝ, Measurable w → (∀ x, |w x| ≤ 73) → dualJ w (optV u) ≤ dualJ u (optV u) :=
    fun w hw hwM => (dualJ_le_optV hw hwM hv hvK).trans (hmax w hw hwM)
  have h0 : 0 ≤ dualJ u (optV u) := by
    refine le_trans ?_ (hmax (fun _ => 0) measurable_const fun x => by norm_num)
    refine le_trans ?_ (dualJ_le_optV (v := fun _ => 0) (N := 0) (M := 0) measurable_const (fun x => by simp)
      measurable_const fun x => by simp)
    simp only [dualJ, integral_zero, add_zero, Real.exp_zero]
    rw [setIntegral_const, setIntegral_const, volume_real_square]
    norm_num
  set w : ℝ → ℝ := fun x => Real.exp (u x) * rowInt u (optV u) x with hw
  have mw : Measurable w := (Real.measurable_exp.comp hu).mul (measurable_rowInt hu hv)
  have hrow_nonneg : ∀ x, 0 ≤ rowInt u (optV u) x := fun x => integral_nonneg fun y => (Real.exp_pos _).le
  have hrow_le : ∀ x, rowInt u (optV u) x ≤ Real.exp 73 := fun x =>
    rowInt_le hu hv huK hvK (optV_nonpos u) (Eventually.of_forall fun y => (abs_le.1 (huM y)).2) x
  have bw : ∀ x, 0 ≤ w x ∧ w x ≤ K := fun x =>
    ⟨mul_nonneg (Real.exp_pos _).le (hrow_nonneg x), mul_le_mul (Real.exp_le_exp.2 (abs_le.1 (huM x)).2)
      (hrow_le x) (hrow_nonneg x) (Real.exp_pos _).le⟩
  have hK1 : 1 ≤ K := by linarith
  -- the lower constraint
  have s1 : ∀ᵐ x, x ∉ {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ -72 ≤ u x ∧ 1 < w x} := by
    set A := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ -72 ≤ u x ∧ 1 < w x} with hA
    have mA : MeasurableSet A :=
      measurableSet_Icc.inter ((measurableSet_le measurable_const hu).inter (measurableSet_lt measurable_const mw))
    refine ae_notMem_of_integral_nonpos mA (fun x hx => hx.1) (g := fun x => w x - 1) (mw.sub_const 1) (K := K)
      (fun x _ => abs_le.2 ⟨by linarith [(bw x).1], by linarith [(bw x).2]⟩) (fun x hx => sub_pos.2 hx.2.2) ?_
    have h1 := first_order hu hv huK hvK (φ := A.indicator fun _ => -1) (measurable_const.indicator mA)
      (fun x => by by_cases hx : x ∈ A <;> simp [hx]) zero_lt_one (fun ε hε hε1 => hmax' _
        (hu.add ((measurable_const.indicator mA).const_mul ε)) fun x => by
          have h2 := abs_le.1 (huM x)
          by_cases hx : x ∈ A
          · rw [Set.indicator_of_mem hx]
            exact abs_le.2 ⟨by linarith [hx.2.1], by linarith [h2.2]⟩
          · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
            exact huM x)
    refine le_trans (le_of_eq ?_) h1
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator mA]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1]
      simp only [hw]
      ring
    · by_cases hx' : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hx']
  have s2 : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) 1 → u x ≤ 72 := by
    filter_upwards [s1] with x hx hxI
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w x ≤ 1 := by
      by_contra h2
      exact hx ⟨hxI, by linarith, not_le.1 h2⟩
    have h2 := le_rowInt hu hv huK hvK h0 hxI
    have h3 : Real.exp (u x) * Real.exp (-72) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1
    rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp] at h3
    linarith
  -- the upper constraint
  have s3 : ∀ᵐ x, x ∉ {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ u x ≤ 72 ∧ w x < 1} := by
    set A := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ u x ≤ 72 ∧ w x < 1} with hA
    have mA : MeasurableSet A :=
      measurableSet_Icc.inter ((measurableSet_le hu measurable_const).inter (measurableSet_lt mw measurable_const))
    refine ae_notMem_of_integral_nonpos mA (fun x hx => hx.1) (g := fun x => 1 - w x) (mw.const_sub 1) (K := K)
      (fun x _ => abs_le.2 ⟨by linarith [(bw x).2], by linarith [(bw x).1]⟩) (fun x hx => sub_pos.2 hx.2.2) ?_
    have h1 := first_order hu hv huK hvK (φ := A.indicator fun _ => 1) (measurable_const.indicator mA)
      (fun x => by by_cases hx : x ∈ A <;> simp [hx]) zero_lt_one (fun ε hε hε1 => hmax' _
        (hu.add ((measurable_const.indicator mA).const_mul ε)) fun x => by
          have h2 := abs_le.1 (huM x)
          by_cases hx : x ∈ A
          · rw [Set.indicator_of_mem hx]
            exact abs_le.2 ⟨by linarith [h2.1], by linarith [hx.2.1]⟩
          · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
            exact huM x)
    refine le_trans (le_of_eq ?_) h1
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator mA]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1]
      simp only [hw]
      ring
    · by_cases hx' : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hx']
  refine ⟨u, hu, huM, ?_⟩
  filter_upwards [s1, s2, s3] with x h1 h2 h3 hxI
  have h4 : 1 ≤ w x := by
    by_contra h5
    exact h3 ⟨hxI, h2 hxI, not_le.1 h5⟩
  refine le_antisymm ?_ h4
  by_contra h5
  refine h1 ⟨hxI, ?_, not_le.1 h5⟩
  have h6 := rowInt_le hu hv huK hvK (optV_nonpos u) ((ae_restrict_iff' measurableSet_Icc).2 s2) x
  have h7 : 1 ≤ Real.exp (u x) * Real.exp 72 := h4.trans (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp] at h7
  linarith

theorem selfConv_congr {u' : ℝ → ℝ} (h : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) 1 → u x = u' x) (s : ℝ) :
    selfConv u s = selfConv u' s := by
  have h1 : ∀ᵐ x, expInd u x = expInd u' x := by
    filter_upwards [h] with x hx
    by_cases hx' : x ∈ Set.Icc (0 : ℝ) 1
    · rw [expInd_of_mem hx', expInd_of_mem hx', hx hx']
    · rw [expInd_of_notMem hx', expInd_of_notMem hx']
  have h2 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae h1
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x a1 a2
  rw [a1, a2]

/-- **Lemma 2.2**, the solution of the system `a q = 1`, `h = 1 / (1 + C)` with a continuous `u = log a`. -/
theorem exists_potential : ∃ u : ℝ → ℝ, Continuous u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧
    ∀ x, Real.exp (u x) * rowInt u (optV u) x = 1 := by
  obtain ⟨u, hu, huM, h1⟩ := exists_critical
  have hv := continuous_optV hu huM
  set K := Real.exp 73 * Real.exp 73 with hK
  have hMK : (73 : ℝ) ≤ K := by
    have h1 := Real.add_one_le_exp (73 : ℝ)
    nlinarith
  have hvK := abs_optV_le hu huM
  have huK : ∀ x, |u x| ≤ K := fun x => (huM x).trans hMK
  have hrc : Continuous (rowInt u (optV u)) := by
    refine continuous_of_dominated (bound := fun _ => Real.exp (2 * K))
      (fun x => (integrableOn_row hu hv.measurable huK hvK x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => abs_exp_le ((abs_add_le _ _).trans
        (by linarith [huK y, hvK (x + y)]))) (integrableOn_const (by simp))
      (Eventually.of_forall fun y => by fun_prop)
  have hrow : ∀ x, Real.exp (-(2 * K)) ≤ rowInt u (optV u) x ∧ rowInt u (optV u) x ≤ Real.exp (2 * K) := by
    intro x
    have h2 : ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (-(2 * K)) ≤ rowInt u (optV u) x :=
      integral_mono (integrableOn_const (by simp)) (integrableOn_row hu hv.measurable huK hvK x) fun y =>
        Real.exp_le_exp.2 (by linarith [(abs_le.1 (huK y)).1, (abs_le.1 (hvK (x + y))).1])
    have h3 : rowInt u (optV u) x ≤ ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (2 * K) :=
      integral_mono (integrableOn_row hu hv.measurable huK hvK x) (integrableOn_const (by simp)) fun y =>
        Real.exp_le_exp.2 (by linarith [(abs_le.1 (huK y)).2, (abs_le.1 (hvK (x + y))).2])
    constructor
    · simpa using h2
    · simpa using h3
  have hpos : ∀ x, 0 < rowInt u (optV u) x := fun x => (Real.exp_pos _).trans_le (hrow x).1
  let u' : ℝ → ℝ := fun x => -Real.log (rowInt u (optV u) x)
  have hu' : ∀ᵐ x, x ∈ Set.Icc (0 : ℝ) 1 → u x = u' x := by
    filter_upwards [h1] with x hx hxI
    have h2 := congrArg Real.log (hx hxI)
    rw [Real.log_mul (Real.exp_pos _).ne' (hpos x).ne', Real.log_exp, Real.log_one] at h2
    simp only [u']
    linarith
  have hv' : optV u' = optV u := by
    funext s
    rw [optV, optV, selfConv_congr hu' s]
  have hr' : ∀ x, rowInt u' (optV u) x = rowInt u (optV u) x := by
    intro x
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).2 ?_)
    filter_upwards [hu'] with y hy hyI
    rw [hy hyI]
  refine ⟨u', (hrc.log fun x => (hpos x).ne').neg, ⟨2 * K, fun x => ?_⟩, fun x => ?_⟩
  · simp only [u']
    rw [abs_neg, abs_le]
    exact ⟨(Real.le_log_iff_exp_le (hpos x)).2 (hrow x).1, (Real.log_le_iff_le_exp (hpos x)).2 (hrow x).2⟩
  · rw [hv', hr']
    simp only [u']
    rw [Real.exp_neg, Real.exp_log (hpos x), inv_mul_cancel₀ (hpos x).ne']

end AntimagicTrees
