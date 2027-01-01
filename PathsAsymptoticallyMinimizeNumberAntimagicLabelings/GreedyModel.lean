/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings.GreedyDrift
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

/-!
# The random greedy process

The setting of Section 3 of the written proof, in a form that needs no auxiliary rows: every vertex `v` has a
target degree `d v` in `[0, 1]`, which is one for the rows. The number `av i v = 1 - d v * i / R` is the
availability that is used to reweight the options after `i` steps. It is computed from the target degree alone, and
it is not claimed to be close to the probability that `v` is still free: a vertex with `d v = 1` may lie in no
option, and then it is always free. For the degrees the proof controls only the sum of the squared deviations from
the targets, over all live vertices together.

A state of the process is the set `H` of the chosen options. This file shows that every state with a small sum
of squared deviations satisfies the hypotheses of `GreedyStep.lean`, and identifies the state after one step.
-/

@[expose] public section

noncomputable section

namespace AntimagicTrees

open scoped Classical

/-- Options with their vertices, weights `b`, base weights `β` for the count, target degrees and rows. -/
structure GreedyModel (V E : Type*) where
  /-- The vertices of an option. -/
  vs : E → Finset V
  /-- The weight of an option. -/
  b : E → ℝ
  /-- The base weight of an option in the count. -/
  β : E → ℝ
  /-- The target degree of a vertex. -/
  d : V → ℝ
  /-- The rows. -/
  rows : Finset V

namespace GreedyModel

variable {V E : Type*} [Fintype V] [Fintype E] (G : GreedyModel V E)

/-- The number of rows. -/
def R : ℝ := G.rows.card

/-- The hypotheses (H1) and (H2) of Section 3, except the one on the deviations of the degrees. -/
structure Ok (C : ℝ) (r : ℕ) : Prop where
  one_le_C : 1 ≤ C
  one_le_r : 1 ≤ r
  rows_pos : 0 < G.rows.card
  b_pos : ∀ e, 0 < G.b e
  β_pos : ∀ e, 0 < G.β e
  log_le : ∀ e, |Real.log (G.β e / G.b e)| ≤ C
  d_nonneg : ∀ v, 0 ≤ G.d v
  d_le : ∀ v, G.d v ≤ 1
  d_row : ∀ v ∈ G.rows, G.d v = 1
  row : ∀ e, (G.vs e ∩ G.rows).card = 1
  card_vs : ∀ e, (G.vs e).card ≤ r
  degree : ∀ v, ∑ e, (if v ∈ G.vs e then G.b e else 0) ≤ C
  pair : ∀ u v, u ≠ v → ∑ e, (if u ∈ G.vs e ∧ v ∈ G.vs e then G.b e else 0) ≤ C / G.R
  card_V : (Fintype.card V : ℝ) ≤ C * G.R

/-- The availability `1 - d v * i / R` of a vertex after `i` steps, a number used to reweight the options. -/
def av (i : ℕ) (v : V) : ℝ := 1 - G.d v * i / G.R

/-- The weight of an option after `i` steps. -/
def w (i : ℕ) (e : E) : ℝ := G.b e * ∏ u ∈ G.vs e, (G.av i u)⁻¹

/-- The options that are disjoint from the chosen ones. -/
def live (H : Finset E) : Finset E := Finset.univ.filter fun e => ∀ h ∈ H, Disjoint (G.vs e) (G.vs h)

/-- The vertices that are not used by the chosen options. -/
def liveV (H : Finset E) : Finset V := Finset.univ.filter fun v => ∀ h ∈ H, v ∉ G.vs h

/-- The chosen options are pairwise disjoint. -/
def IsMatching (H : Finset E) : Prop := ∀ e ∈ H, ∀ h ∈ H, e ≠ h → Disjoint (G.vs e) (G.vs h)

/-- The data of the next step in the state `H`. -/
def step (C T : ℝ) (r : ℕ) (H : Finset E) : StepData V E where
  opts := G.live H
  supp := G.vs
  wt := G.w H.card
  av := G.av H.card
  tgt := G.d
  U := G.liveV H
  R := G.R
  K := 2 * C * T ^ r
  r := r

variable {G}

namespace Ok

variable {C T : ℝ} {r L : ℕ} (hG : G.Ok C r)
include hG

theorem R_pos : 0 < G.R := by
  have := hG.rows_pos
  rw [R]
  exact_mod_cast this

theorem av_ge (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {i : ℕ} (hi : i ≤ L) (v : V) : T⁻¹ ≤ G.av i v := by
  have hR := hG.R_pos
  have h1 : G.d v * i ≤ L := by
    have h2 : (i : ℝ) ≤ L := by exact_mod_cast hi
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [hG.d_nonneg v, hG.d_le v]
  have h2 : G.d v * i / G.R ≤ L / G.R := div_le_div_of_nonneg_right h1 hR.le
  have h3 : T⁻¹ ≤ 1 - L / G.R := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have h4 : T * (1 - L / G.R) = T * (G.R - L) / G.R := by field_simp
    rw [mul_comm, h4, le_div_iff₀ hR]
    linarith
  rw [av]
  linarith

theorem av_le (i : ℕ) (v : V) : G.av i v ≤ 1 := by
  have h1 : 0 ≤ G.d v * i / G.R := div_nonneg (mul_nonneg (hG.d_nonneg v) (Nat.cast_nonneg i)) hG.R_pos.le
  rw [av]
  linarith

theorem w_nonneg (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {i : ℕ} (hi : i ≤ L) (e : E) : 0 ≤ G.w i e :=
  mul_nonneg (hG.b_pos e).le (Finset.prod_nonneg fun u _ => inv_nonneg.2
    ((inv_nonneg.2 (by linarith)).trans (hG.av_ge hT hL hi u)))

theorem w_pos (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {i : ℕ} (hi : i ≤ L) (e : E) : 0 < G.w i e :=
  mul_pos (hG.b_pos e) (Finset.prod_pos fun u _ => inv_pos.2
    ((inv_pos.2 (by linarith)).trans_le (hG.av_ge hT hL hi u)))

theorem w_le (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {i : ℕ} (hi : i ≤ L) (e : E) : G.w i e ≤ G.b e * T ^ r := by
  refine mul_le_mul_of_nonneg_left ?_ (hG.b_pos e).le
  have h1 : ∀ u ∈ G.vs e, (G.av i u)⁻¹ ≤ T := fun u _ => by
    have h2 := hG.av_ge hT hL hi u
    have h3 : 0 < T⁻¹ := inv_pos.2 (by linarith)
    exact inv_le_of_inv_le₀ (by linarith) h2
  calc ∏ u ∈ G.vs e, (G.av i u)⁻¹ ≤ ∏ _u ∈ G.vs e, T := Finset.prod_le_prod₀ (fun u _ => inv_nonneg.2
        ((inv_nonneg.2 (by linarith)).trans (hG.av_ge hT hL hi u))) h1
    _ = T ^ (G.vs e).card := Finset.prod_const _
    _ ≤ T ^ r := pow_le_pow_right₀ hT (hG.card_vs e)

/-- A weighted sum over live options is at most `T ^ r` times the sum of the original weights. -/
theorem sum_live_le (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {i : ℕ} (hi : i ≤ L) (H : Finset E) (p : E → Prop)
    [DecidablePred p] {B : ℝ} (hB : ∑ e, (if p e then G.b e else 0) ≤ B) :
    ∑ e ∈ G.live H, (if p e then G.w i e else 0) ≤ T ^ r * B := by
  have hT0 : 0 ≤ T ^ r := pow_nonneg (by linarith) r
  calc ∑ e ∈ G.live H, (if p e then G.w i e else 0) ≤ ∑ e, (if p e then G.w i e else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun e => by split_ifs; exacts [hG.w_nonneg hT hL hi e, le_rfl]
    _ ≤ ∑ e, T ^ r * (if p e then G.b e else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs
        · rw [mul_comm]; exact hG.w_le hT hL hi e
        · rw [mul_zero]
    _ ≤ T ^ r * B := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hB hT0

theorem T_le_K (hT : 1 ≤ T) : 2 * T ≤ 2 * C * T ^ r := by
  have h1 : T ≤ T ^ r := le_self_pow₀ hT (by have := hG.one_le_r; omega)
  have h2 := hG.one_le_C
  have h3 : T ^ r ≤ C * T ^ r := le_mul_of_one_le_left (pow_nonneg (by linarith) r) h2
  linarith

/-- The rows of the live options. -/
theorem exists_row (e : E) : ∃ ρ, G.vs e ∩ G.rows = {ρ} := Finset.card_eq_one.1 (hG.row e)

theorem vs_nonempty (e : E) : (G.vs e).Nonempty := by
  obtain ⟨ρ, hρ⟩ := hG.exists_row e
  exact ⟨ρ, (Finset.mem_inter.1 (hρ ▸ Finset.mem_singleton_self ρ : ρ ∈ G.vs e ∩ G.rows)).1⟩

theorem notMem_of_live {H : Finset E} {x : E} (hx : x ∈ G.live H) : x ∉ H := fun h => by
  have h1 := (Finset.mem_filter.1 hx).2 x h
  exact (hG.vs_nonempty x).ne_empty (disjoint_self.1 h1)

/-- Every chosen option uses one row. -/
theorem card_live_rows {H : Finset E} (hH : G.IsMatching H) :
    ((G.rows.filter fun ρ => ρ ∈ G.liveV H).card : ℝ) = G.R - H.card := by
  choose ρ hρ using hG.exists_row
  have h1 : ∀ e, ρ e ∈ G.vs e ∧ ρ e ∈ G.rows := fun e =>
    Finset.mem_inter.1 (hρ e ▸ Finset.mem_singleton_self (ρ e) : ρ e ∈ G.vs e ∩ G.rows)
  have h2 : (G.rows.filter fun x => x ∉ G.liveV H) = H.image ρ := by
    ext x
    simp only [Finset.mem_filter, liveV, Finset.mem_univ, true_and, Finset.mem_image, not_forall, not_not]
    constructor
    · rintro ⟨hx, e, he, hxe⟩
      refine ⟨e, he, ?_⟩
      have : x ∈ G.vs e ∩ G.rows := Finset.mem_inter.2 ⟨hxe, hx⟩
      rw [hρ e, Finset.mem_singleton] at this
      exact this.symm
    · rintro ⟨e, he, rfl⟩
      exact ⟨(h1 e).2, e, he, (h1 e).1⟩
  have h3 : (H.image ρ).card = H.card := by
    refine Finset.card_image_of_injOn fun e he f hf hef => ?_
    by_contra hne
    have hef' : ρ e = ρ f := hef
    exact Finset.disjoint_left.1 (hH e he f hf hne) (h1 e).1 (hef' ▸ (h1 f).1)
  have h4 := Finset.card_filter_add_card_filter_not (s := G.rows) (fun x => x ∈ G.liveV H)
  rw [h2, h3] at h4
  rw [R]
  have h5 : ((G.rows.filter fun x => x ∈ G.liveV H).card : ℝ) + H.card = G.rows.card := by exact_mod_cast h4
  linarith

/-- The total weight differs from the number `R` of rows by at most `T √(R Y)`. -/
theorem abs_W_sub_le (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {H : Finset E} (hH : G.IsMatching H)
    (hi : H.card ≤ L) : |(G.step C T r H).W - G.R| ≤ T * √(G.R * (G.step C T r H).Y) := by
  have hR := hG.R_pos
  set S := G.step C T r H with hS
  set P := G.rows.filter fun ρ => ρ ∈ G.liveV H with hP
  have hrow : ∀ ρ ∈ P, G.av H.card ρ = 1 - H.card / G.R := fun ρ hρ => by
    rw [av, hG.d_row ρ (Finset.mem_filter.1 hρ).1, one_mul]
  have hW : S.W = ∑ ρ ∈ P, S.load ρ := by
    have h1 : ∀ e ∈ G.live H, G.w H.card e = ∑ ρ ∈ P, if ρ ∈ G.vs e then G.w H.card e else 0 := by
      intro e he
      obtain ⟨ρ, hρ⟩ := hG.exists_row e
      rw [← Finset.sum_filter]
      have h2 : (P.filter fun x => x ∈ G.vs e) = {ρ} := by
        ext x
        rw [← hρ, Finset.mem_inter, Finset.mem_filter, hP, Finset.mem_filter]
        refine ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun g hg => ?_⟩⟩, h.1⟩⟩
        exact Finset.disjoint_left.1 ((Finset.mem_filter.1 he).2 g hg) h.1
      rw [h2, Finset.sum_singleton]
    change ∑ e ∈ G.live H, G.w H.card e = _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rfl
  have hav : T⁻¹ ≤ 1 - H.card / G.R := by
    obtain ⟨ρ, hρ⟩ := Finset.card_pos.1 hG.rows_pos
    have h1 := hG.av_ge hT hL hi ρ
    rwa [av, hG.d_row ρ hρ, one_mul] at h1
  have hav0 : 0 < 1 - (H.card : ℝ) / G.R := (inv_pos.2 (by linarith)).trans_le hav
  have hdeg : ∀ ρ ∈ P, S.load ρ - (1 - H.card / G.R)⁻¹ = (1 - H.card / G.R)⁻¹ * (S.deg ρ - S.tgt ρ) := by
    intro ρ hρ
    have h1 : S.deg ρ = (1 - H.card / G.R) * S.load ρ := by
      rw [← hrow ρ hρ]; rfl
    have h2 : S.tgt ρ = 1 := hG.d_row ρ (Finset.mem_filter.1 hρ).1
    rw [h1, h2, mul_sub, inv_mul_cancel_left₀ hav0.ne', mul_one]
  have hRsum : G.R = ∑ _ρ ∈ P, (1 - H.card / G.R)⁻¹ := by
    rw [Finset.sum_const, nsmul_eq_mul, hG.card_live_rows hH, ← div_eq_mul_inv, eq_div_iff hav0.ne']
    field_simp
  have h3 : S.W - G.R = (1 - H.card / G.R)⁻¹ * ∑ ρ ∈ P, (S.deg ρ - S.tgt ρ) := by
    rw [hW]
    conv_lhs => rw [hRsum]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl hdeg
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 hav0)]
  refine mul_le_mul (inv_le_of_inv_le₀ (by linarith) hav) ?_ (abs_nonneg _) (by linarith)
  refine Real.abs_le_sqrt ?_
  refine (sq_sum_le_card_mul_sum_sq (s := P)).trans ?_
  refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR.le
  · rw [R]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => (Finset.mem_filter.1 hρ).2) fun _ _ _ => sq_nonneg _

theorem wdev_sq_le (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {H : Finset E} (hH : G.IsMatching H)
    (hi : H.card ≤ L) : (G.step C T r H).wdev ^ 2 ≤
      (G.step C T r H).K ^ 2 * (G.step C T r H).Y / (G.step C T r H).R := by
  have hR := hG.R_pos
  have hY := StepData.Valid.Y_nonneg (S := G.step C T r H)
  have h1 := hG.abs_W_sub_le hT hL hH hi
  have h2 := hG.T_le_K hT
  change (|(G.step C T r H).W - G.R| / G.R) ^ 2 ≤ (2 * C * T ^ r) ^ 2 * (G.step C T r H).Y / G.R
  rw [div_pow, div_le_div_iff₀ (by positivity) hR]
  have h3 : |(G.step C T r H).W - G.R| ^ 2 ≤ (T * √(G.R * (G.step C T r H).Y)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
  have h4 : T ^ 2 ≤ (2 * C * T ^ r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc _ ≤ T ^ 2 * (G.R * (G.step C T r H).Y) * G.R := mul_le_mul_of_nonneg_right h3 hR.le
    _ = T ^ 2 * ((G.step C T r H).Y * G.R ^ 2) := by ring
    _ ≤ (2 * C * T ^ r) ^ 2 * ((G.step C T r H).Y * G.R ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

/-- The state `H` satisfies the hypotheses of `GreedyStep.lean` if its deviations are small. -/
theorem valid (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) (hR1 : 4 * r * (2 * C * T ^ r) ≤ G.R) {H : Finset E}
    (hH : G.IsMatching H) (hi : H.card ≤ L)
    (hY : 4 * (2 * C * T ^ r) ^ 2 * (G.step C T r H).Y ≤ G.R) : (G.step C T r H).Valid := by
  have hR := hG.R_pos
  have hC := hG.one_le_C
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hG.one_le_r
  have hK := hG.T_le_K hT
  have hTr : 1 ≤ T ^ r := one_le_pow₀ hT
  have hCT : 1 ≤ C * T ^ r := by nlinarith
  have hwd : (G.step C T r H).wdev ≤ 1 / 2 := by
    refine abs_le_of_sq_le_sq' ((hG.wdev_sq_le hT hL hH hi).trans ?_) (by norm_num) |>.2
    change (2 * C * T ^ r) ^ 2 * (G.step C T r H).Y / G.R ≤ _
    rw [div_le_iff₀ hR]
    linarith
  have hW : |(G.step C T r H).W - G.R| ≤ 1 / 2 * G.R := (div_le_iff₀ hR).1 hwd
  have hinv : ∀ u, (G.av H.card u)⁻¹ ≤ T := fun u => by
    have h2 := hG.av_ge hT hL hi u
    exact inv_le_of_inv_le₀ (by linarith) h2
  refine
    { wt_nonneg := fun e => hG.w_nonneg hT hL hi e
      one_le_R := by change 1 ≤ G.R; nlinarith
      two_le_K := by change 2 ≤ 2 * C * T ^ r; linarith
      one_le_r := hr
      av_pos := fun u => (inv_pos.2 (by linarith)).trans_le (hG.av_ge hT hL hi u)
      av_le := fun u => hG.av_le _ u
      inv_av_le := fun u => (hinv u).trans (by change T ≤ 2 * C * T ^ r; linarith)
      tgt_nonneg := hG.d_nonneg
      tgt_le := hG.d_le
      supp_sub := fun e he u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h hh =>
        Finset.disjoint_left.1 ((Finset.mem_filter.1 he).2 h hh) hu⟩
      card_supp := fun e => by
        change ((G.vs e).card : ℝ) ≤ r
        exact_mod_cast hG.card_vs e
      load_le := fun u => ?_
      pair_le := fun u v huv => ?_
      card_U := ?_
      W_ge := by change G.R ≤ _; linarith [(abs_le.1 hW).1]
      W_le := by change _ ≤ 2 * G.R; linarith [(abs_le.1 hW).2]
      a_le := ?_ }
  · have h1 := hG.sum_live_le hT hL hi H (fun e => u ∈ G.vs e) (hG.degree u)
    change 2 * ∑ e ∈ G.live H, (if u ∈ G.vs e then G.w H.card e else 0) ≤ 2 * C * T ^ r
    linarith
  · have h1 := hG.sum_live_le hT hL hi H (fun e => u ∈ G.vs e ∧ v ∈ G.vs e) (hG.pair u v huv)
    change 2 * ∑ e ∈ G.live H, (if u ∈ G.vs e ∧ v ∈ G.vs e then G.w H.card e else 0) ≤ 2 * C * T ^ r / G.R
    have h2 : 2 * C * T ^ r / G.R = 2 * (T ^ r * (C / G.R)) := by ring
    rw [h2]
    linarith
  · change ((G.liveV H).card : ℝ) ≤ 2 * C * T ^ r * G.R
    have h1 : ((G.liveV H).card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    refine (h1.trans hG.card_V).trans (mul_le_mul_of_nonneg_right ?_ hR.le)
    nlinarith
  · change (r : ℝ) * (2 * C * T ^ r) / G.R ≤ 1 / 4
    rw [div_le_iff₀ hR]
    linarith

/-! ### The next state -/

omit [Fintype V] hG in
theorem mem_live_insert {H : Finset E} {x e : E} :
    e ∈ G.live (insert x H) ↔ e ∈ G.live H ∧ Disjoint (G.vs e) (G.vs x) := by
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
  exact and_comm

omit hG in
theorem mem_liveV_insert {H : Finset E} {x : E} {v : V} :
    v ∈ G.liveV (insert x H) ↔ v ∈ G.liveV H ∧ v ∉ G.vs x := by
  simp only [liveV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
  exact and_comm

omit [Fintype V] hG in
theorem isMatching_insert {H : Finset E} (hH : G.IsMatching H) {x : E} (hx : x ∈ G.live H) :
    G.IsMatching (insert x H) := by
  have h1 := (Finset.mem_filter.1 hx).2
  intro e he0 f hf0 hne
  rcases Finset.mem_insert.1 he0 with rfl | he <;> rcases Finset.mem_insert.1 hf0 with rfl | hf
  · exact absurd rfl hne
  · exact h1 f hf
  · exact (h1 e he).symm
  · exact hH e he f hf hne

theorem card_insert_live {H : Finset E} {x : E} (hx : x ∈ G.live H) : (insert x H).card = H.card + 1 :=
  Finset.card_insert_of_notMem (hG.notMem_of_live hx)

theorem av_succ (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {H : Finset E} (hi : H.card ≤ L) (v : V) :
    G.av (H.card + 1) v = G.av H.card v * (1 - (G.step C T r H).drop v) := by
  have hR := hG.R_pos.ne'
  have h1 : G.av H.card v ≠ 0 := ((inv_pos.2 (by linarith)).trans_le (hG.av_ge hT hL hi v)).ne'
  change _ = G.av H.card v * (1 - G.d v / (G.R * G.av H.card v))
  rw [mul_sub, mul_one]
  have h2 : G.av H.card v * (G.d v / (G.R * G.av H.card v)) = G.d v / G.R := by field_simp
  rw [h2, av, av]
  push_cast
  ring

theorem w_succ (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {H : Finset E} (hi : H.card ≤ L) (e : E) :
    G.w (H.card + 1) e = G.w H.card e * (G.step C T r H).growth (G.vs e) := by
  rw [w, w, StepData.growth, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [hG.av_succ hT hL hi, mul_inv]

/-- A weighted sum over the live options after the choice of `x`. -/
theorem sum_live_insert (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {H : Finset E} (hi : H.card ≤ L) {x : E}
    (hx : x ∈ G.live H) (g : E → ℝ) :
    ∑ e ∈ G.live (insert x H), G.w (insert x H).card e * g e =
      (G.step C T r H).next (fun e => G.w H.card e * g e) G.vs x := by
  rw [hG.card_insert_live hx, StepData.next]
  have h1 : G.live (insert x H) = (G.live H).filter fun e => Disjoint (G.vs e) (G.vs x) := by
    ext e
    rw [mem_live_insert, Finset.mem_filter]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hG.w_succ hT hL hi]
  change _ = G.w H.card e * g e * (_ * if Disjoint (G.vs e) (G.vs x) then 1 else 0)
  split_ifs <;> ring

/-- The degree of a live vertex after the choice of `x`. -/
theorem deg_insert (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {H : Finset E} (hi : H.card + 1 ≤ L) {x : E}
    (hx : x ∈ G.live H) {v : V} (hv : v ∈ G.liveV (insert x H)) :
    (G.step C T r (insert x H)).deg v = (G.step C T r H).nextDeg v x := by
  have hi' : H.card ≤ L := by omega
  have hvx := (mem_liveV_insert.1 hv).2
  have hne : 1 - (G.step C T r H).drop v ≠ 0 := fun h => by
    have h1 := hG.av_succ hT hL hi' v
    rw [h, mul_zero] at h1
    have h2 := hG.av_ge hT hL hi v
    rw [h1] at h2
    exact absurd h2 (not_le.2 (inv_pos.2 (by linarith)))
  have h1 : (G.step C T r (insert x H)).deg v = ∑ e ∈ G.live (insert x H), G.w (insert x H).card e *
      (if v ∈ G.vs e then G.av (insert x H).card v else 0) := by
    change G.av (insert x H).card v * ∑ e ∈ G.live (insert x H),
      (if v ∈ G.vs e then G.w (insert x H).card e else 0) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [h1, hG.sum_live_insert hT hL hi' hx, StepData.nextDeg, StepData.next, StepData.next]
  refine Finset.sum_congr rfl fun e _ => ?_
  change G.w H.card e * (if v ∈ G.vs e then G.av (insert x H).card v else 0) *
    ((G.step C T r H).growth (G.vs e) * if Disjoint (G.vs e) (G.vs x) then 1 else 0) =
    (if v ∈ G.vs e then G.av H.card v * G.w H.card e else 0) *
    ((G.step C T r H).growth ((G.vs e).erase v) * if Disjoint ((G.vs e).erase v) (G.vs x) then 1 else 0)
  by_cases hve : v ∈ G.vs e
  · have h2 : (G.step C T r H).growth (G.vs e) =
        (1 - (G.step C T r H).drop v)⁻¹ * (G.step C T r H).growth ((G.vs e).erase v) :=
      (Finset.mul_prod_erase _ _ hve).symm
    have h3 : Disjoint ((G.vs e).erase v) (G.vs x) ↔ Disjoint (G.vs e) (G.vs x) := by
      rw [Finset.disjoint_left, Finset.disjoint_left]
      refine ⟨fun h u hu hux => ?_, fun h u hu => h (Finset.mem_of_mem_erase hu)⟩
      refine h (Finset.mem_erase.2 ⟨fun h' => ?_, hu⟩) hux
      exact hvx (h' ▸ hux)
    rw [ite_eq_left hve, ite_eq_left hve, h2, hG.card_insert_live hx, hG.av_succ hT hL hi']
    simp only [h3]
    field_simp
  · rw [ite_eq_right hve, ite_eq_right hve, mul_zero, zero_mul, zero_mul]

theorem Y_insert_le (hT : 1 ≤ T) (hL : G.R ≤ T * (G.R - L)) {H : Finset E} (hi : H.card + 1 ≤ L) {x : E}
    (hx : x ∈ G.live H) : (G.step C T r (insert x H)).Y ≤
      ∑ v ∈ (G.step C T r H).U, ((G.step C T r H).nextDeg v x - (G.step C T r H).tgt v) ^ 2 := by
  have h1 : (G.step C T r (insert x H)).Y = ∑ v ∈ G.liveV (insert x H),
      ((G.step C T r H).nextDeg v x - G.d v) ^ 2 :=
    Finset.sum_congr rfl fun v hv => by
      rw [hG.deg_insert hT hL hi hx hv]
      rfl
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_liveV_insert.1 hv).1) fun _ _ _ => sq_nonneg _

end Ok

end GreedyModel

end AntimagicTrees
