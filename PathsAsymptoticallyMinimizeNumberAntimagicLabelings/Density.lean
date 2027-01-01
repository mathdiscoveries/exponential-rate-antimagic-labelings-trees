/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Elementary facts about the variational problem

The function `D`, integrals of a function of two variables along the lines `x = s`, `y = s` and `x + y = s`,
and the mass, the entropy and the sum density of an admissible density.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open MeasureTheory Filter Topology

/-! ## The function `D` -/

theorem D_eq (u : ℝ) : D u = u + (1 - u) * Real.log (1 - u) := rfl

theorem D_zero : D 0 = 0 := by simp [D]

theorem D_one : D 1 = 1 := by simp [D]

theorem continuous_D : Continuous D :=
  continuous_id.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

/-- The tangent line of `r log r` at `r = 1`. -/
theorem sub_one_le_mul_log {r : ℝ} (hr : 0 ≤ r) : r - 1 ≤ r * Real.log r := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  · have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) hr
    have h2 : r * (1 - r⁻¹) = r - 1 := by field_simp
    linarith

theorem D_nonneg {u : ℝ} (hu : u ≤ 1) : 0 ≤ D u := by
  have h := sub_one_le_mul_log (r := 1 - u) (by linarith)
  rw [D]
  linarith

theorem D_le_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : D u ≤ 1 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (Real.log_nonpos (sub_nonneg.2 h1) (by linarith))
  rw [D]
  linarith

theorem D_midpoint {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : 2 * D ((a + b) / 2) ≤ D a + D b := by
  have h := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (sub_nonneg.2 ha)) (Set.mem_Ici.2 (sub_nonneg.2 hb))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have h1 : 1 / 2 * (1 - a) + 1 / 2 * (1 - b) = 1 - (a + b) / 2 := by ring
  rw [h1] at h
  simp only [D]
  linarith

/-! ## Integrals along lines -/

/-- The parametrization of the lines `x + y = s` preserves area. -/
theorem measurePreserving_line :
    MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_prod_sub_swap volume volume

theorem measurePreserving_id' : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2)) volume volume :=
  MeasurePreserving.id _

theorem measurePreserving_swap' : MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

section Line

variable {e : ℝ × ℝ → ℝ × ℝ} {K : ℝ × ℝ → ℝ}

theorem ae_integrable_line (he : MeasurePreserving e volume volume) (hK : Integrable K) :
    ∀ᵐ s : ℝ, Integrable fun t : ℝ => K (e (s, t)) := by
  have h := he.integrable_comp_of_integrable hK
  rw [Measure.volume_eq_prod] at h
  exact h.prod_right_ae

theorem integrable_line (he : MeasurePreserving e volume volume) (hK : Integrable K) :
    Integrable fun s : ℝ => ∫ t : ℝ, K (e (s, t)) := by
  have h := he.integrable_comp_of_integrable hK
  rw [Measure.volume_eq_prod] at h
  exact h.integral_prod_left

theorem integral_abs_line_le (he : MeasurePreserving e volume volume) (hem : MeasurableEmbedding e)
    (hK : Integrable K) : ∫ s : ℝ, |∫ t : ℝ, K (e (s, t))| ≤ ∫ q, |K q| := by
  have h := he.integrable_comp_of_integrable hK
  have h1 : ∫ q, |K q| = ∫ p, |K (e p)| := (he.integral_comp hem fun q => |K q|).symm
  have h2 : ∫ p, |K (e p)| = ∫ s : ℝ, ∫ t : ℝ, |K (e (s, t))| := by
    rw [Measure.volume_eq_prod]
    exact integral_prod (fun p => |K (e p)|) (by rw [← Measure.volume_eq_prod]; exact h.abs)
  have h3 : Integrable fun s : ℝ => ∫ t : ℝ, |K (e (s, t))| := by
    have h4 := h.abs
    rw [Measure.volume_eq_prod] at h4
    exact h4.integral_prod_left
  rw [h1, h2]
  exact integral_mono (integrable_line he hK).abs h3 fun s => abs_integral_le_integral_abs

end Line

theorem measurableEmbedding_line : MeasurableEmbedding fun p : ℝ × ℝ => (p.2, p.1 - p.2) := by
  refine MeasurableEquiv.measurableEmbedding
    { toFun := fun p : ℝ × ℝ => (p.2, p.1 - p.2)
      invFun := fun p : ℝ × ℝ => (p.1 + p.2, p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp
      measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst }

theorem measurableEmbedding_swap' : MeasurableEmbedding fun p : ℝ × ℝ => (p.2, p.1) :=
  MeasurableEquiv.prodComm.measurableEmbedding

/-! ## Admissible densities -/

/-- The unit square. -/
abbrev square : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem measurableSet_square : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc

theorem volume_square : volume square = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

theorem volume_real_square : volume.real square = 1 := by
  rw [Measure.real, volume_square, ENNReal.toReal_one]

theorem integrableOn_const_square (c : ℝ) : IntegrableOn (fun _ : ℝ × ℝ => c) square :=
  integrableOn_const (by rw [volume_square]; exact ENNReal.one_ne_top)

namespace Admissible

variable {f : ℝ → ℝ → ℝ}

theorem eq_zero_of_notMem (hf : Admissible f) {q : ℝ × ℝ} (hq : q ∉ square) : f q.1 q.2 = 0 :=
  hf.eq_zero _ _ fun h => hq ⟨h.1, h.2⟩

theorem ae_integral_fst (hf : Admissible f) :
    ∀ᵐ x, ∫ y, f x y = Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) x := by
  filter_upwards [hf.fst_uniform] with x hx
  by_cases h : x ∈ Set.Icc (0 : ℝ) 1
  · rw [hx h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    simp [hf.eq_zero x _ fun h' => h h'.1]

theorem integrable_indicator_one : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) fun _ => (1 : ℝ)) :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

theorem integral_indicator_one : ∫ x, Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x = 1 := by
  rw [integral_indicator measurableSet_Icc]
  simp

theorem integrable (hf : Admissible f) : Integrable fun q : ℝ × ℝ => f q.1 q.2 := by
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1 q.2) (volume.prod volume) :=
    hf.measurable.aestronglyMeasurable
  rw [Measure.volume_eq_prod, integrable_prod_iff hm]
  constructor
  · filter_upwards [hf.fst_uniform] with x hx
    by_cases h : x ∈ Set.Icc (0 : ℝ) 1
    · exact integrable_of_integral_eq_one (hx h)
    · have h0 : (fun y => f x y) = fun _ => 0 := funext fun y => hf.eq_zero x y fun h' => h h'.1
      simp [h0]
  · refine integrable_indicator_one.congr ?_
    filter_upwards [hf.ae_integral_fst] with x hx
    rw [← hx]
    exact integral_congr_ae (Eventually.of_forall fun y => (Real.norm_of_nonneg (hf.nonneg x y)).symm)

theorem integral_eq_one (hf : Admissible f) : ∫ q : ℝ × ℝ, f q.1 q.2 = 1 := by
  have h := hf.integrable
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h, integral_congr_ae hf.ae_integral_fst, integral_indicator_one]

theorem setIntegral_eq_one (hf : Admissible f) : ∫ q in square, f q.1 q.2 = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => hf.eq_zero_of_notMem hq,
    hf.integral_eq_one]

/-- The entropy is nonnegative (Lemma 2.3 (iv)). -/
theorem entropy_nonneg (hf : Admissible f) : 0 ≤ entropy f := by
  have h1 : ∫ q in square, (f q.1 q.2 - 1) = 0 := by
    rw [integral_sub hf.integrable.integrableOn (integrableOn_const_square 1), hf.setIntegral_eq_one]
    rw [setIntegral_const, volume_real_square, one_smul, sub_self]
  refine h1.symm.le.trans ?_
  exact integral_mono (hf.integrable.integrableOn.sub (integrableOn_const_square 1)) hf.entropy_integrable
    fun q => sub_one_le_mul_log (hf.nonneg _ _)

theorem sumDensity_nonneg (hf : Admissible f) (s : ℝ) : 0 ≤ sumDensity f s :=
  integral_nonneg fun _ => hf.nonneg _ _

theorem integrable_sumDensity (hf : Admissible f) : Integrable (sumDensity f) :=
  integrable_line measurePreserving_line hf.integrable

theorem integrableOn_D (hf : Admissible f) :
    IntegrableOn (fun s => D (sumDensity f s)) (Set.Ioc 0 2) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    (continuous_D.comp_aestronglyMeasurable hf.integrable_sumDensity.aestronglyMeasurable)
    (ae_restrict_of_ae ?_)
  filter_upwards [hf.sumDensity_le_one] with s hs
  rw [Real.norm_of_nonneg (D_nonneg hs)]
  exact D_le_one (hf.sumDensity_nonneg s) hs

theorem Phi_eq (f : ℝ → ℝ → ℝ) : Phi f = entropy f + ∫ s in Set.Ioc (0 : ℝ) 2, D (sumDensity f s) := by
  rw [Phi, intervalIntegral.integral_of_le (by norm_num)]

theorem Phi_nonneg (hf : Admissible f) : 0 ≤ Phi f := by
  rw [Phi_eq]
  refine add_nonneg hf.entropy_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae ?_))
  filter_upwards [hf.sumDensity_le_one] with s hs using D_nonneg hs

end Admissible

theorem bddBelow_Phi : BddBelow (Phi '' {f | Admissible f}) :=
  ⟨0, by rintro _ ⟨f, hf, rfl⟩; exact Admissible.Phi_nonneg hf⟩

theorem gamma_le {f : ℝ → ℝ → ℝ} (hf : Admissible f) : gamma ≤ Phi f :=
  csInf_le bddBelow_Phi ⟨f, hf, rfl⟩

/-! ## The uniform density -/

/-- The uniform density on the unit square. -/
def uniformDensity (x y : ℝ) : ℝ := Set.indicator square (fun _ => 1) (x, y)

theorem uniformDensity_of_mem {x y : ℝ} (h : (x, y) ∈ square) : uniformDensity x y = 1 :=
  Set.indicator_of_mem h _

theorem uniformDensity_of_notMem {x y : ℝ} (h : (x, y) ∉ square) : uniformDensity x y = 0 :=
  Set.indicator_of_notMem h _

theorem uniformDensity_eq_mul (x y : ℝ) :
    uniformDensity x y = Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) x *
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1) y := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [uniformDensity_of_mem ⟨hx, hy⟩, Set.indicator_of_mem hx, Set.indicator_of_mem hy, one_mul]
    · rw [uniformDensity_of_notMem fun h => hy h.2, Set.indicator_of_notMem hy, mul_zero]
  · rw [uniformDensity_of_notMem fun h => hx h.1, Set.indicator_of_notMem hx, zero_mul]

/-- For `0 ≤ s ≤ 2` the line `x + y = s` meets the unit square in a segment over an interval of length
`min s (2 - s)`. -/
theorem sumDensity_uniform (s : ℝ) : sumDensity uniformDensity s = max (min s (2 - s)) 0 := by
  have h : (fun x => uniformDensity x (s - x)) =
      Set.indicator (Set.Icc (max 0 (s - 1)) (min 1 s)) fun _ => 1 := by
    funext x
    by_cases hx : x ∈ Set.Icc (max 0 (s - 1)) (min 1 s)
    · rw [Set.indicator_of_mem hx]
      obtain ⟨h1, h2⟩ := hx
      rw [max_le_iff] at h1
      rw [le_min_iff] at h2
      exact uniformDensity_of_mem ⟨⟨h1.1, h2.1⟩, ⟨by linarith [h2.2], by linarith [h1.2]⟩⟩
    · rw [Set.indicator_of_notMem hx]
      refine uniformDensity_of_notMem fun h' => hx ?_
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h'
      simp only at h1 h2 h3 h4
      exact ⟨max_le h1 (by linarith), le_min h2 (by linarith)⟩
  rw [sumDensity, h, integral_indicator measurableSet_Icc]
  simp only [integral_const, smul_eq_mul, mul_one, MeasurableSet.univ, measureReal_restrict_apply,
    Set.univ_inter, Real.volume_real_Icc]
  rcases le_total s 1 with h1 | h1
  · rw [max_eq_left (by linarith : s - 1 ≤ 0), min_eq_right h1, min_eq_left (by linarith), sub_zero]
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ s - 1), min_eq_left h1, min_eq_right (by linarith)]
    congr 1
    ring

theorem admissible_uniform : Admissible uniformDensity where
  measurable := measurable_const.indicator measurableSet_square
  nonneg _ _ := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  eq_zero _ _ h := uniformDensity_of_notMem fun h' => h ⟨h'.1, h'.2⟩
  fst_uniform := Eventually.of_forall fun x hx => by
    simp only [uniformDensity_eq_mul, Set.indicator_of_mem hx, one_mul]
    exact Admissible.integral_indicator_one
  snd_uniform := Eventually.of_forall fun y hy => by
    simp only [uniformDensity_eq_mul, Set.indicator_of_mem hy, mul_one]
    exact Admissible.integral_indicator_one
  entropy_integrable := by
    refine (integrableOn_const_square 0).congr_fun (fun q hq => ?_) measurableSet_square
    simp [uniformDensity_of_mem hq]
  sumDensity_le_one := Eventually.of_forall fun s => by
    rw [sumDensity_uniform]
    refine max_le ?_ zero_le_one
    rcases le_total s 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

theorem entropy_uniform : entropy uniformDensity = 0 := by
  rw [entropy, setIntegral_congr_fun (g := fun _ => 0) measurableSet_square
    (fun q hq => by simp [uniformDensity_of_mem hq])]
  simp

end AntimagicTrees
