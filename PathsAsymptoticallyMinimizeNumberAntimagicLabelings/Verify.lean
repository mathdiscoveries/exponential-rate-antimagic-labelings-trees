/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PathsAsymptoticallyMinimizeNumberAntimagicLabelings

/-! Axiom queries for each declaration explicitly listed below. -/

-- The 13 compared theorems
#print axioms AntimagicTrees.antimagic_tree_rate
#print axioms AntimagicTrees.constants_bounds
#print axioms AntimagicTrees.minimizer_exists_unique
#print axioms AntimagicTrees.uniform_lower_bound
#print axioms AntimagicTrees.tree_count_bounds
#print axioms AntimagicTrees.path_rate
#print axioms AntimagicTrees.paths_minimize
#print axioms AntimagicTrees.rate_iff_leaves
#print axioms AntimagicTrees.spider_count
#print axioms AntimagicTrees.no_degree_bound
#print axioms AntimagicTrees.sparsity_needed
#print axioms AntimagicTrees.uniformSum_law
#print axioms AntimagicTrees.spider_spec

-- Density.lean
#print axioms AntimagicTrees.Admissible.Phi_eq
#print axioms AntimagicTrees.Admissible.Phi_nonneg
#print axioms AntimagicTrees.Admissible.ae_integral_fst
#print axioms AntimagicTrees.Admissible.entropy_nonneg
#print axioms AntimagicTrees.Admissible.eq_zero_of_notMem
#print axioms AntimagicTrees.Admissible.integrable
#print axioms AntimagicTrees.Admissible.integrableOn_D
#print axioms AntimagicTrees.Admissible.integrable_indicator_one
#print axioms AntimagicTrees.Admissible.integrable_sumDensity
#print axioms AntimagicTrees.Admissible.integral_eq_one
#print axioms AntimagicTrees.Admissible.integral_indicator_one
#print axioms AntimagicTrees.Admissible.setIntegral_eq_one
#print axioms AntimagicTrees.Admissible.sumDensity_nonneg
#print axioms AntimagicTrees.D_eq
#print axioms AntimagicTrees.D_le_one
#print axioms AntimagicTrees.D_midpoint
#print axioms AntimagicTrees.D_nonneg
#print axioms AntimagicTrees.D_one
#print axioms AntimagicTrees.D_zero
#print axioms AntimagicTrees.admissible_uniform
#print axioms AntimagicTrees.ae_integrable_line
#print axioms AntimagicTrees.bddBelow_Phi
#print axioms AntimagicTrees.continuous_D
#print axioms AntimagicTrees.entropy_uniform
#print axioms AntimagicTrees.gamma_le
#print axioms AntimagicTrees.integrableOn_const_square
#print axioms AntimagicTrees.integrable_line
#print axioms AntimagicTrees.integral_abs_line_le
#print axioms AntimagicTrees.measurableEmbedding_line
#print axioms AntimagicTrees.measurableEmbedding_swap'
#print axioms AntimagicTrees.measurableSet_square
#print axioms AntimagicTrees.measurePreserving_id'
#print axioms AntimagicTrees.measurePreserving_line
#print axioms AntimagicTrees.measurePreserving_swap'
#print axioms AntimagicTrees.sub_one_le_mul_log
#print axioms AntimagicTrees.sumDensity_uniform
#print axioms AntimagicTrees.uniformDensity_eq_mul
#print axioms AntimagicTrees.uniformDensity_of_mem
#print axioms AntimagicTrees.uniformDensity_of_notMem
#print axioms AntimagicTrees.volume_real_square
#print axioms AntimagicTrees.volume_square

-- Attainment.lean
#print axioms AntimagicTrees.Phi_reflect
#print axioms AntimagicTrees.Phi_swap
#print axioms AntimagicTrees.abs_sub_le
#print axioms AntimagicTrees.admissible_mid
#print axioms AntimagicTrees.admissible_reflect
#print axioms AntimagicTrees.admissible_swap
#print axioms AntimagicTrees.ae_eq_zero_of_le
#print axioms AntimagicTrees.ae_sumDensity_mid
#print axioms AntimagicTrees.entropy_reflect
#print axioms AntimagicTrees.entropy_swap
#print axioms AntimagicTrees.exists_admissible_Phi_eq
#print axioms AntimagicTrees.exists_limit
#print axioms AntimagicTrees.exists_minimizing_sequence
#print axioms AntimagicTrees.gap_nonneg
#print axioms AntimagicTrees.integrableOn_gap
#print axioms AntimagicTrees.integral_abs_sub_le
#print axioms AntimagicTrees.integral_gap_le
#print axioms AntimagicTrees.isSymmetricMinimizer_of_eq
#print axioms AntimagicTrees.log_gap
#print axioms AntimagicTrees.measurableEmbedding_reflect
#print axioms AntimagicTrees.measurePreserving_reflect
#print axioms AntimagicTrees.minimizer_unique
#print axioms AntimagicTrees.reflect_preimage
#print axioms AntimagicTrees.sub_mem_Icc
#print axioms AntimagicTrees.sumDensity_reflect
#print axioms AntimagicTrees.sumDensity_swap
#print axioms AntimagicTrees.swap_preimage

-- ProductForm.lean
#print axioms AntimagicTrees.IsPotential.M_nonneg
#print axioms AntimagicTrees.IsPotential.ae_eq
#print axioms AntimagicTrees.IsPotential.continuous_sumDensity
#print axioms AntimagicTrees.IsPotential.density_le
#print axioms AntimagicTrees.IsPotential.entropy_congr
#print axioms AntimagicTrees.IsPotential.integral_sumDensity_half
#print axioms AntimagicTrees.IsPotential.le_density
#print axioms AntimagicTrees.IsPotential.rate_congr
#print axioms AntimagicTrees.IsPotential.sumDensity_congr
#print axioms AntimagicTrees.IsPotential.sumDensity_le
#print axioms AntimagicTrees.IsPotential.sumDensity_nonneg
#print axioms AntimagicTrees.IsPotential.sumDensity_symm
#print axioms AntimagicTrees.exists_isPotential
#print axioms AntimagicTrees.prodDensity_of_mem
#print axioms AntimagicTrees.prodDensity_of_notMem

-- UniformSums.lean
#print axioms AntimagicTrees.D_div_sq_mono
#print axioms AntimagicTrees.D_le_of_le_three_quarters
#print axioms AntimagicTrees.D_three_quarters
#print axioms AntimagicTrees.continuous_uniformSum
#print axioms AntimagicTrees.continuous_uniformSum'
#print axioms AntimagicTrees.convexOn_D
#print axioms AntimagicTrees.integrable_D_uniformSum
#print axioms AntimagicTrees.integrable_smear
#print axioms AntimagicTrees.integrable_smear_integrand
#print axioms AntimagicTrees.integrable_window
#print axioms AntimagicTrees.integral_D_uniformSum_le
#print axioms AntimagicTrees.integral_smear
#print axioms AntimagicTrees.integral_tent_left
#print axioms AntimagicTrees.integral_tent_right
#print axioms AntimagicTrees.integral_uniformSum_three_sq
#print axioms AntimagicTrees.integral_uniformSum_unit_le
#print axioms AntimagicTrees.intervalIntegrable_shift
#print axioms AntimagicTrees.kappa_eq
#print axioms AntimagicTrees.kappa_lt
#print axioms AntimagicTrees.lintegral_uniformSum
#print axioms AntimagicTrees.measurable_uniformSum
#print axioms AntimagicTrees.smear_eq
#print axioms AntimagicTrees.tent_integrable
#print axioms AntimagicTrees.two_mul_le_neg_log
#print axioms AntimagicTrees.uniformSum_basic
#print axioms AntimagicTrees.uniformSum_basic'
#print axioms AntimagicTrees.uniformSum_le
#print axioms AntimagicTrees.uniformSum_le_sq
#print axioms AntimagicTrees.uniformSum_smear
#print axioms AntimagicTrees.uniformSum_three_le
#print axioms AntimagicTrees.uniformSum_three_left
#print axioms AntimagicTrees.uniformSum_three_mid
#print axioms AntimagicTrees.uniformSum_three_right
#print axioms AntimagicTrees.uniformSum_three_window

-- WeakDuality.lean
#print axioms AntimagicTrees.Admissible.integrable_mul
#print axioms AntimagicTrees.Admissible.integral_mul_fst
#print axioms AntimagicTrees.Admissible.integral_mul_potential
#print axioms AntimagicTrees.Admissible.integral_mul_snd
#print axioms AntimagicTrees.Admissible.integral_mul_sum
#print axioms AntimagicTrees.Admissible.setIntegral_square
#print axioms AntimagicTrees.Admissible.sumDensity_eq_zero
#print axioms AntimagicTrees.Phi_eq_of_potential
#print axioms AntimagicTrees.abs_exp_le
#print axioms AntimagicTrees.abs_potential_le
#print axioms AntimagicTrees.dualJ_le_Phi
#print axioms AntimagicTrees.iadd
#print axioms AntimagicTrees.integrableOn_exp_potential
#print axioms AntimagicTrees.integrableOn_of_bdd
#print axioms AntimagicTrees.isub
#print axioms AntimagicTrees.measurable_potential
#print axioms AntimagicTrees.volume_Ioc_ne_top
#print axioms AntimagicTrees.volume_square_ne_top
#print axioms AntimagicTrees.young_exp

-- DualConcave.lean
#print axioms AntimagicTrees.abs_expInd_le
#print axioms AntimagicTrees.abs_optV_le
#print axioms AntimagicTrees.continuous_optV
#print axioms AntimagicTrees.continuous_selfConv
#print axioms AntimagicTrees.dualJ_eq
#print axioms AntimagicTrees.dualJ_gap
#print axioms AntimagicTrees.dualJ_le_optV
#print axioms AntimagicTrees.dualJ_optV
#print axioms AntimagicTrees.expInd_le
#print axioms AntimagicTrees.expInd_nonneg
#print axioms AntimagicTrees.expInd_of_mem
#print axioms AntimagicTrees.expInd_of_notMem
#print axioms AntimagicTrees.exp_optV
#print axioms AntimagicTrees.integrableOn_dual_term
#print axioms AntimagicTrees.integrable_conv
#print axioms AntimagicTrees.integrable_expInd
#print axioms AntimagicTrees.integral_exp_mul_sum
#print axioms AntimagicTrees.integral_sq_add_ge
#print axioms AntimagicTrees.integral_sum_le
#print axioms AntimagicTrees.le_optV
#print axioms AntimagicTrees.measurable_expInd
#print axioms AntimagicTrees.one_add_selfConv_pos
#print axioms AntimagicTrees.optV_nonpos
#print axioms AntimagicTrees.selfConv_eq_zero
#print axioms AntimagicTrees.selfConv_le
#print axioms AntimagicTrees.selfConv_nonneg
#print axioms AntimagicTrees.sq_le_exp_gap

-- DualMax.lean
#print axioms AntimagicTrees.ae_expInd
#print axioms AntimagicTrees.exists_ae_limit
#print axioms AntimagicTrees.exists_box_maximizer
#print axioms AntimagicTrees.integral_abs_le_of_sq
#print axioms AntimagicTrees.tendsto_dualJ

-- DualBound.lean
#print axioms AntimagicTrees.admissible_tilt
#print axioms AntimagicTrees.integral_abs_potential_le
#print axioms AntimagicTrees.integral_abs_shift_le
#print axioms AntimagicTrees.integral_abs_u_le
#print axioms AntimagicTrees.integral_tilt
#print axioms AntimagicTrees.linear_sub_exp_le
#print axioms AntimagicTrees.measurable_tilt
#print axioms AntimagicTrees.sumDensity_tilt_le
#print axioms AntimagicTrees.sumDensity_tilt_le_of_le_one
#print axioms AntimagicTrees.tilt_comm
#print axioms AntimagicTrees.tilt_mem
#print axioms AntimagicTrees.tilt_of_mem
#print axioms AntimagicTrees.tilt_of_notMem
#print axioms AntimagicTrees.tilt_reflect

-- DualFinal.lean
#print axioms AntimagicTrees.ae_notMem_of_integral_nonpos
#print axioms AntimagicTrees.exists_critical
#print axioms AntimagicTrees.exists_potential
#print axioms AntimagicTrees.first_order
#print axioms AntimagicTrees.integrableOn_row
#print axioms AntimagicTrees.integral_exp_potential_mul
#print axioms AntimagicTrees.integral_exp_potential_swap
#print axioms AntimagicTrees.le_rowInt
#print axioms AntimagicTrees.measurable_rowInt
#print axioms AntimagicTrees.rowInt_le
#print axioms AntimagicTrees.selfConv_congr

-- Constants.lean
#print axioms AntimagicTrees.gamma_gt
#print axioms AntimagicTrees.integral_log_one_add
#print axioms AntimagicTrees.kappa_lt_gamma
#print axioms AntimagicTrees.selfConv_const

-- TreeDegrees.lean
#print axioms AntimagicTrees.degree_le
#print axioms AntimagicTrees.degree_pos_of_isTree
#print axioms AntimagicTrees.numBranch_add_two_le
#print axioms AntimagicTrees.numDegree_add
#print axioms AntimagicTrees.numDegree_one_le
#print axioms AntimagicTrees.sum_degree
#print axioms AntimagicTrees.sum_numDegree_eq

-- RateBound.lean
#print axioms AntimagicTrees.D_le_self
#print axioms AntimagicTrees.D_mono
#print axioms AntimagicTrees.D_mul_le
#print axioms AntimagicTrees.D_shift
#print axioms AntimagicTrees.IsPotential.D_half_le
#print axioms AntimagicTrees.IsPotential.linearBound_le
#print axioms AntimagicTrees.IsPotential.mix_facts
#print axioms AntimagicTrees.section_ten_constant
#print axioms AntimagicTrees.sq_le_D

-- Rooted.lean
#print axioms AntimagicTrees.Rooting.adj_par
#print axioms AntimagicTrees.Rooting.antimagicCount_eq
#print axioms AntimagicTrees.Rooting.card_coord
#print axioms AntimagicTrees.Rooting.degree_eq_card_star
#print axioms AntimagicTrees.Rooting.ext_coe
#print axioms AntimagicTrees.Rooting.ext_root
#print axioms AntimagicTrees.Rooting.goodCount_eq
#print axioms AntimagicTrees.Rooting.isTree
#print axioms AntimagicTrees.Rooting.mem_children
#print axioms AntimagicTrees.Rooting.mem_edge_iff
#print axioms AntimagicTrees.Rooting.mem_star
#print axioms AntimagicTrees.Rooting.par_ne
#print axioms AntimagicTrees.Rooting.self_notMem_children
#print axioms AntimagicTrees.Rooting.star_eq
#print axioms AntimagicTrees.Rooting.star_root
#print axioms AntimagicTrees.Rooting.vertexSum_eq_vsum
#print axioms AntimagicTrees.Rooting.vsum_coe
#print axioms AntimagicTrees.Rooting.vsum_root
#print axioms AntimagicTrees.exists_rooting

-- CountEquiv.lean
#print axioms AntimagicTrees.card_fiber
#print axioms AntimagicTrees.card_restrict
#print axioms AntimagicTrees.exists_equiv_extend
#print axioms AntimagicTrees.mul_card_le_of_snoc

-- PathSpider.lean
#print axioms AntimagicTrees.card_fin_Ioc
#print axioms AntimagicTrees.isTree_path
#print axioms AntimagicTrees.pathRooting_star_card
#print axioms AntimagicTrees.spider_degree
#print axioms AntimagicTrees.spider_degree_hub
#print axioms AntimagicTrees.spider_degree_inner
#print axioms AntimagicTrees.spider_degree_leaf
#print axioms AntimagicTrees.spider_mem_star

-- SpiderCount.lean
#print axioms AntimagicTrees.antimagic_of_legs
#print axioms AntimagicTrees.exists_leg
#print axioms AntimagicTrees.hub_large
#print axioms AntimagicTrees.legChoices_step
#print axioms AntimagicTrees.leg_condition
#print axioms AntimagicTrees.spider_lower
#print axioms AntimagicTrees.spider_upper
#print axioms AntimagicTrees.sum_range_le_sum_of_monotone
#print axioms AntimagicTrees.two_mul_sum_range
#print axioms AntimagicTrees.vsum_leaf
#print axioms AntimagicTrees.vsum_leg

-- SpiderRate.lean
#print axioms AntimagicTrees.log_legChoices
#print axioms AntimagicTrees.numBranch_spider
#print axioms AntimagicTrees.numDegree_spider_two

-- Entropy.lean
#print axioms AntimagicTrees.card_mul_log_add_le
#print axioms AntimagicTrees.card_mul_log_le
#print axioms AntimagicTrees.card_times
#print axioms AntimagicTrees.entropy_bound
#print axioms AntimagicTrees.sum_log_avail_le
#print axioms AntimagicTrees.sum_prod_avail_le_one
#print axioms AntimagicTrees.sum_prod_le_one
#print axioms AntimagicTrees.sum_prod_le_one_fin
#print axioms AntimagicTrees.sum_prod_le_one_rank

-- RiemannSums.lean
#print axioms AntimagicTrees.exists_mean_log
#print axioms AntimagicTrees.log_choose_le
#print axioms AntimagicTrees.log_factorial_ge
#print axioms AntimagicTrees.log_factorial_le
#print axioms AntimagicTrees.riemann_one
#print axioms AntimagicTrees.riemann_uniform

-- ArrayBound.lean
#print axioms AntimagicTrees.card_arrays
#print axioms AntimagicTrees.entropy_bound_unordered
#print axioms AntimagicTrees.exists_col
#print axioms AntimagicTrees.exists_conf
#print axioms AntimagicTrees.mean_log_le
#print axioms AntimagicTrees.mem_rowSym
#print axioms AntimagicTrees.not_rowConf
#print axioms AntimagicTrees.rowConf_of_eq
#print axioms AntimagicTrees.sum_log_weight_ge
#print axioms AntimagicTrees.sum_rowSym_le
#print axioms AntimagicTrees.sum_subset_ge

-- SuccBound.lean
#print axioms AntimagicTrees.log_card_succMaps_le

-- UpperBound.lean
#print axioms AntimagicTrees.Rooting.antimagicCount_le
#print axioms AntimagicTrees.Rooting.card_twos
#print axioms AntimagicTrees.Rooting.exists_child
#print axioms AntimagicTrees.exists_upper_bound
#print axioms AntimagicTrees.mul_log_le

-- Clean.lean
#print axioms AntimagicTrees.Rooting.Cut.CleanSum.card_ne
#print axioms AntimagicTrees.Rooting.Cut.CleanSum.nonempty
#print axioms AntimagicTrees.Rooting.Cut.card_of_rest
#print axioms AntimagicTrees.Rooting.Cut.exists_src
#print axioms AntimagicTrees.Rooting.Cut.form_label
#print axioms AntimagicTrees.Rooting.Cut.form_rest
#print axioms AntimagicTrees.Rooting.Cut.form_sum
#print axioms AntimagicTrees.Rooting.Cut.passes_of_pass
#print axioms AntimagicTrees.Rooting.Cut.sep_donors
#print axioms AntimagicTrees.Rooting.Cut.sm_inj
#print axioms AntimagicTrees.Rooting.Cut.ty_leaf
#print axioms AntimagicTrees.Rooting.Cut.ty_sum
#print axioms AntimagicTrees.Rooting.eq_of_two
#print axioms AntimagicTrees.Rooting.lab_add_eq_pv
#print axioms AntimagicTrees.Rooting.lab_eq_pv
#print axioms AntimagicTrees.Rooting.rst_add_eq_pv
#print axioms AntimagicTrees.Rooting.sm_eq_pv
#print axioms AntimagicTrees.Rooting.star_injective
#print axioms AntimagicTrees.exists_list
#print axioms AntimagicTrees.mem_coe_union

-- CleanCount.lean
#print axioms AntimagicTrees.Rooting.Cut.card_V₁_le
#print axioms AntimagicTrees.Rooting.Cut.card_V₂_le
#print axioms AntimagicTrees.Rooting.Cut.card_inits_le
#print axioms AntimagicTrees.card_smallSets_le

-- Core.lean
#print axioms AntimagicTrees.card_tests_le
#print axioms AntimagicTrees.core
#print axioms AntimagicTrees.donors_arith
#print axioms AntimagicTrees.err_total

-- CoreStep.lean
#print axioms AntimagicTrees.Rooting.CoreNum.pos
#print axioms AntimagicTrees.Rooting.CutData.al_cases
#print axioms AntimagicTrees.Rooting.CutData.al_mem
#print axioms AntimagicTrees.Rooting.CutData.cost
#print axioms AntimagicTrees.Rooting.CutData.gap
#print axioms AntimagicTrees.Rooting.CutData.greedy
#print axioms AntimagicTrees.Rooting.CutData.leaves_le
#print axioms AntimagicTrees.Rooting.CutData.model_ok
#print axioms AntimagicTrees.Rooting.CutData.num
#print axioms AntimagicTrees.Rooting.CutData.theta_mem
#print axioms AntimagicTrees.Rooting.core_step
#print axioms AntimagicTrees.card_filter_inst
#print axioms AntimagicTrees.gap_arith
#print axioms AntimagicTrees.repair_log

-- CostIneq.lean
#print axioms AntimagicTrees.continuous_load
#print axioms AntimagicTrees.costFn_eq
#print axioms AntimagicTrees.costFn_one_sub
#print axioms AntimagicTrees.costFn_shift
#print axioms AntimagicTrees.costFn_step
#print axioms AntimagicTrees.integrable_D_load
#print axioms AntimagicTrees.load_eq_zero
#print axioms AntimagicTrees.load_le
#print axioms AntimagicTrees.load_nonneg
#print axioms AntimagicTrees.sum_Ico_le_integral

-- CutOf.lean
#print axioms AntimagicTrees.IsPotential.exists_laws
#print axioms AntimagicTrees.Rooting.CutData.card_bad_le
#print axioms AntimagicTrees.Rooting.CutData.ok
#print axioms AntimagicTrees.Rooting.card_leaves
#print axioms AntimagicTrees.Rooting.par_low

-- Donors.lean
#print axioms AntimagicTrees.Rooting.card_notRet_le
#print axioms AntimagicTrees.Rooting.cutData_inner
#print axioms AntimagicTrees.Rooting.cutData_leaf
#print axioms AntimagicTrees.Rooting.exists_donors
#print axioms AntimagicTrees.card_filter_le_of

-- Forms.lean
#print axioms AntimagicTrees.avg_indicator_le
#print axioms AntimagicTrees.isProb_unif
#print axioms AntimagicTrees.uE_add
#print axioms AntimagicTrees.uE_const
#print axioms AntimagicTrees.uE_exists_le
#print axioms AntimagicTrees.uE_mono
#print axioms AntimagicTrees.uE_mul_left
#print axioms AntimagicTrees.uE_nonneg
#print axioms AntimagicTrees.uE_pair_le
#print axioms AntimagicTrees.uE_shift_eq_le
#print axioms AntimagicTrees.uE_sub
#print axioms AntimagicTrees.uE_sum
#print axioms AntimagicTrees.uE_val_le
#print axioms AntimagicTrees.val_update_of_mem
#print axioms AntimagicTrees.val_update_of_notMem

-- GreedyCount.lean
#print axioms AntimagicTrees.GreedyModel.Ok.exp_le_ways
#print axioms AntimagicTrees.GreedyModel.Ok.main_le
#print axioms AntimagicTrees.GreedyModel.Ok.sum_β_le
#print axioms AntimagicTrees.GreedyModel.Ok.ways_le
#print axioms AntimagicTrees.GreedyModel.Ok.ways_nonneg

-- GreedyDrift.lean
#print axioms AntimagicTrees.StepData.Valid.Y_nonneg
#print axioms AntimagicTrees.StepData.Valid.abs_change
#print axioms AntimagicTrees.StepData.Valid.abs_change_bounded
#print axioms AntimagicTrees.StepData.Valid.abs_nextDeg_sub_le
#print axioms AntimagicTrees.StepData.Valid.card_erase_le
#print axioms AntimagicTrees.StepData.Valid.deg_eq
#print axioms AntimagicTrees.StepData.Valid.deg_le
#print axioms AntimagicTrees.StepData.Valid.deg_nonneg
#print axioms AntimagicTrees.StepData.Valid.dev_nonneg
#print axioms AntimagicTrees.StepData.Valid.drift_arith
#print axioms AntimagicTrees.StepData.Valid.drift_le
#print axioms AntimagicTrees.StepData.Valid.drop_sub_hit_le
#print axioms AntimagicTrees.StepData.Valid.mean_Y_le
#print axioms AntimagicTrees.StepData.Valid.mean_change
#print axioms AntimagicTrees.StepData.Valid.mean_change_bounded
#print axioms AntimagicTrees.StepData.Valid.mean_sq_le
#print axioms AntimagicTrees.StepData.Valid.sum_dev_le
#print axioms AntimagicTrees.StepData.Valid.sum_dev_mul_drift_le
#print axioms AntimagicTrees.StepData.Valid.sum_drop_sub_hit_le
#print axioms AntimagicTrees.StepData.Valid.sum_sq_le
#print axioms AntimagicTrees.StepData.Valid.sum_wt_mul_sum
#print axioms AntimagicTrees.StepData.Valid.wdev_nonneg

-- GreedyJensen.lean
#print axioms AntimagicTrees.GreedyModel.Ok.exp_main_le
#print axioms AntimagicTrees.GreedyModel.Ok.kap_eq
#print axioms AntimagicTrees.GreedyModel.Ok.kap_mem
#print axioms AntimagicTrees.GreedyModel.Ok.log_W_ge
#print axioms AntimagicTrees.GreedyModel.Ok.log_av_mem
#print axioms AntimagicTrees.GreedyModel.Ok.log_ratio_prob
#print axioms AntimagicTrees.GreedyModel.Ok.mean_kap_ge
#print axioms AntimagicTrees.GreedyModel.Ok.mean_pot_le
#print axioms AntimagicTrees.step_arith

-- GreedyMain.lean
#print axioms AntimagicTrees.D_sub_ge
#print axioms AntimagicTrees.GreedyModel.Y_empty
#print axioms AntimagicTrees.GreedyModel.liveV_empty
#print axioms AntimagicTrees.GreedyModel.live_empty
#print axioms AntimagicTrees.GreedyModel.main_empty_ge
#print axioms AntimagicTrees.GreedyModel.main_empty_ge'
#print axioms AntimagicTrees.GreedyModel.pot_empty_le
#print axioms AntimagicTrees.GreedyModel.test_of_pot_le
#print axioms AntimagicTrees.GreedyModel.track_empty
#print axioms AntimagicTrees.GreedyModel.w_zero
#print axioms AntimagicTrees.eps_mul_le
#print axioms AntimagicTrees.exists_log_small
#print axioms AntimagicTrees.greedy_arith
#print axioms AntimagicTrees.greedy_core
#print axioms AntimagicTrees.greedy_count
#print axioms AntimagicTrees.pow_le_exp
#print axioms AntimagicTrees.sum_log_ge

-- GreedyModel.lean
#print axioms AntimagicTrees.GreedyModel.Ok.R_pos
#print axioms AntimagicTrees.GreedyModel.Ok.T_le_K
#print axioms AntimagicTrees.GreedyModel.Ok.Y_insert_le
#print axioms AntimagicTrees.GreedyModel.Ok.abs_W_sub_le
#print axioms AntimagicTrees.GreedyModel.Ok.av_ge
#print axioms AntimagicTrees.GreedyModel.Ok.av_le
#print axioms AntimagicTrees.GreedyModel.Ok.av_succ
#print axioms AntimagicTrees.GreedyModel.Ok.card_insert_live
#print axioms AntimagicTrees.GreedyModel.Ok.card_live_rows
#print axioms AntimagicTrees.GreedyModel.Ok.deg_insert
#print axioms AntimagicTrees.GreedyModel.Ok.exists_row
#print axioms AntimagicTrees.GreedyModel.Ok.isMatching_insert
#print axioms AntimagicTrees.GreedyModel.Ok.mem_liveV_insert
#print axioms AntimagicTrees.GreedyModel.Ok.mem_live_insert
#print axioms AntimagicTrees.GreedyModel.Ok.notMem_of_live
#print axioms AntimagicTrees.GreedyModel.Ok.sum_live_insert
#print axioms AntimagicTrees.GreedyModel.Ok.sum_live_le
#print axioms AntimagicTrees.GreedyModel.Ok.valid
#print axioms AntimagicTrees.GreedyModel.Ok.vs_nonempty
#print axioms AntimagicTrees.GreedyModel.Ok.w_le
#print axioms AntimagicTrees.GreedyModel.Ok.w_nonneg
#print axioms AntimagicTrees.GreedyModel.Ok.w_pos
#print axioms AntimagicTrees.GreedyModel.Ok.w_succ
#print axioms AntimagicTrees.GreedyModel.Ok.wdev_sq_le

-- GreedyStep.lean
#print axioms AntimagicTrees.StepData.Valid.K_pos
#print axioms AntimagicTrees.StepData.Valid.R_pos
#print axioms AntimagicTrees.StepData.Valid.W_pos
#print axioms AntimagicTrees.StepData.Valid.a_nonneg
#print axioms AntimagicTrees.StepData.Valid.change_term
#print axioms AntimagicTrees.StepData.Valid.drift_term
#print axioms AntimagicTrees.StepData.Valid.drop_le
#print axioms AntimagicTrees.StepData.Valid.drop_nonneg
#print axioms AntimagicTrees.StepData.Valid.growth_bounds
#print axioms AntimagicTrees.StepData.Valid.growth_le
#print axioms AntimagicTrees.StepData.Valid.hit_eq
#print axioms AntimagicTrees.StepData.Valid.hit_le
#print axioms AntimagicTrees.StepData.Valid.hit_nonneg
#print axioms AntimagicTrees.StepData.Valid.load_nonneg
#print axioms AntimagicTrees.StepData.Valid.one_le_growth
#print axioms AntimagicTrees.StepData.Valid.prob_nonneg
#print axioms AntimagicTrees.StepData.Valid.r_pos
#print axioms AntimagicTrees.StepData.Valid.sum_le_a
#print axioms AntimagicTrees.StepData.Valid.sum_prob
#print axioms AntimagicTrees.StepData.Valid.survive_bounds
#print axioms AntimagicTrees.one_add_sum_le_prod
#print axioms AntimagicTrees.prod_inv_bounds

-- GreedyValue.lean
#print axioms AntimagicTrees.GreedyModel.Ok.L_le
#print axioms AntimagicTrees.GreedyModel.Ok.abs_liveSum_le
#print axioms AntimagicTrees.GreedyModel.Ok.abs_track_insert_le
#print axioms AntimagicTrees.GreedyModel.Ok.mean_exp_le
#print axioms AntimagicTrees.GreedyModel.Ok.mean_track_le
#print axioms AntimagicTrees.GreedyModel.Ok.ratio_mem
#print axioms AntimagicTrees.GreedyModel.Ok.track_insert
#print axioms AntimagicTrees.GreedyModel.Ok.wdev_le

-- GridDensity.lean
#print axioms AntimagicTrees.IsPotential.cellMean_symm
#print axioms AntimagicTrees.IsPotential.cell_le
#print axioms AntimagicTrees.IsPotential.cell_length
#print axioms AntimagicTrees.IsPotential.cell_mean_le
#print axioms AntimagicTrees.IsPotential.cell_subset
#print axioms AntimagicTrees.IsPotential.col_sum
#print axioms AntimagicTrees.IsPotential.continuous_inner
#print axioms AntimagicTrees.IsPotential.continuous_smooth
#print axioms AntimagicTrees.IsPotential.entropy_eq
#print axioms AntimagicTrees.IsPotential.grid_close
#print axioms AntimagicTrees.IsPotential.grid_col
#print axioms AntimagicTrees.IsPotential.grid_entropy
#print axioms AntimagicTrees.IsPotential.grid_mem
#print axioms AntimagicTrees.IsPotential.grid_row
#print axioms AntimagicTrees.IsPotential.integrable_smooth
#print axioms AntimagicTrees.IsPotential.integral_smooth
#print axioms AntimagicTrees.IsPotential.le_cell_mean
#print axioms AntimagicTrees.IsPotential.row_sum
#print axioms AntimagicTrees.IsPotential.smooth_mem
#print axioms AntimagicTrees.IsPotential.sum_cells
#print axioms AntimagicTrees.smoothDensity_symm

-- LowerBound.lean
#print axioms AntimagicTrees.Rooting.card_inn
#print axioms AntimagicTrees.Rooting.card_inn_le
#print axioms AntimagicTrees.floor_half
#print axioms AntimagicTrees.main_case
#print axioms AntimagicTrees.notRet_arith

-- NearStar.lean
#print axioms AntimagicTrees.Rooting.card_big_ge
#print axioms AntimagicTrees.Rooting.card_big_labelings
#print axioms AntimagicTrees.Rooting.leaf_unique
#print axioms AntimagicTrees.Rooting.settled_all
#print axioms AntimagicTrees.Rooting.settled_good
#print axioms AntimagicTrees.Rooting.settled_step_le
#print axioms AntimagicTrees.Rooting.sm_leaf
#print axioms AntimagicTrees.Rooting.star_card_pos
#print axioms AntimagicTrees.Rooting.star_par_ne_one
#print axioms AntimagicTrees.card_mul_card_le_sum

-- NearStarMain.lean
#print axioms AntimagicTrees.exists_next
#print axioms AntimagicTrees.near_star
#print axioms AntimagicTrees.near_star_count

-- Peel.lean
#print axioms AntimagicTrees.Free.mul
#print axioms AntimagicTrees.Free.prod
#print axioms AntimagicTrees.Rooting.Anc.depth_lt
#print axioms AntimagicTrees.Rooting.Anc.par
#print axioms AntimagicTrees.Rooting.anc_self
#print axioms AntimagicTrees.Rooting.depth_ch
#print axioms AntimagicTrees.Rooting.free_fac
#print axioms AntimagicTrees.Rooting.peel_down
#print axioms AntimagicTrees.Rooting.peel_label
#print axioms AntimagicTrees.Rooting.peel_star
#print axioms AntimagicTrees.Rooting.peel_up
#print axioms AntimagicTrees.uE_peel

-- Pieces.lean
#print axioms AntimagicTrees.Rooting.card_high_le
#print axioms AntimagicTrees.Rooting.card_pc_le
#print axioms AntimagicTrees.Rooting.exists_residue
#print axioms AntimagicTrees.Rooting.pc_star
#print axioms AntimagicTrees.Rooting.pc_up
#print axioms AntimagicTrees.Rooting.up_of_mem
#print axioms AntimagicTrees.Rooting.up_of_notMem
#print axioms AntimagicTrees.Rooting.up_pc

-- ProdExp.lean
#print axioms AntimagicTrees.BddDiff.avg
#print axioms AntimagicTrees.BddDiff.two
#print axioms AntimagicTrees.abs_avg_sub_avg_le
#print axioms AntimagicTrees.abs_pE_le
#print axioms AntimagicTrees.avg_exp_le
#print axioms AntimagicTrees.exists_tail
#print axioms AntimagicTrees.pE_add
#print axioms AntimagicTrees.pE_avg
#print axioms AntimagicTrees.pE_const
#print axioms AntimagicTrees.pE_exp_le
#print axioms AntimagicTrees.pE_le_of_avg
#print axioms AntimagicTrees.pE_mono
#print axioms AntimagicTrees.pE_mul_left
#print axioms AntimagicTrees.pE_mul_right
#print axioms AntimagicTrees.pE_nonneg
#print axioms AntimagicTrees.pE_prod
#print axioms AntimagicTrees.pE_sub
#print axioms AntimagicTrees.pE_sum

-- SmallTrees.lean
#print axioms AntimagicTrees.antimagicCount_path1
#print axioms AntimagicTrees.antimagicCount_path2
#print axioms AntimagicTrees.card_equiv
#print axioms AntimagicTrees.degree_eq
#print axioms AntimagicTrees.edgeLabel_comm
#print axioms AntimagicTrees.edgeLabel_le
#print axioms AntimagicTrees.edgeLabel_ne
#print axioms AntimagicTrees.edgeLabel_pos
#print axioms AntimagicTrees.goodCount_trivial
#print axioms AntimagicTrees.injective_path2
#print axioms AntimagicTrees.isGood_trivial_iff
#print axioms AntimagicTrees.not_injective_path1
#print axioms AntimagicTrees.numBranch_eq
#print axioms AntimagicTrees.numDegree_eq
#print axioms AntimagicTrees.numDegree_path2
#print axioms AntimagicTrees.numDegree_star3
#print axioms AntimagicTrees.path2_adj
#print axioms AntimagicTrees.path2_isTree
#print axioms AntimagicTrees.path2_sums
#print axioms AntimagicTrees.spider_adj
#print axioms AntimagicTrees.vertexSum_eq

-- StarPairs.lean
#print axioms AntimagicTrees.Rooting.badG_arith
#print axioms AntimagicTrees.Rooting.badH_arith
#print axioms AntimagicTrees.Rooting.card_badG_le
#print axioms AntimagicTrees.Rooting.card_badH_le
#print axioms AntimagicTrees.Rooting.lab_inj_int
#print axioms AntimagicTrees.Rooting.settled_step
#print axioms AntimagicTrees.card_act_le
#print axioms AntimagicTrees.card_bad_le
#print axioms AntimagicTrees.card_or_four_le

-- StarStep.lean
#print axioms AntimagicTrees.Rooting.card_oldVals_le
#print axioms AntimagicTrees.Rooting.mem_star_leaf
#print axioms AntimagicTrees.Rooting.not_bad
#print axioms AntimagicTrees.Rooting.sm_swp2
#print axioms AntimagicTrees.Rooting.sm_swp_int
#print axioms AntimagicTrees.Rooting.swp2_mem
#print axioms AntimagicTrees.card_ex_le
#print axioms AntimagicTrees.card_ex_two_le

-- SumLaws.lean
#print axioms AntimagicTrees.IsPotential.grid_sum_le
#print axioms AntimagicTrees.IsPotential.integrable_slice
#print axioms AntimagicTrees.IsPotential.sumDensity_eq_integral
#print axioms AntimagicTrees.IsPotential.sumDensity_eq_zero
#print axioms AntimagicTrees.abs_sub_cell_le
#print axioms AntimagicTrees.mem_cell_sub
#print axioms AntimagicTrees.sum_le_integral_cells
#print axioms AntimagicTrees.uE_two
#print axioms AntimagicTrees.uE_val_succ
#print axioms AntimagicTrees.uniform_of_support
#print axioms AntimagicTrees.uniform_sum_le

-- Switch.lean
#print axioms AntimagicTrees.Rooting.Stl.good
#print axioms AntimagicTrees.Rooting.Stl.mono
#print axioms AntimagicTrees.Rooting.Stl.step
#print axioms AntimagicTrees.Rooting.lab_inj
#print axioms AntimagicTrees.Rooting.lab_le
#print axioms AntimagicTrees.Rooting.lab_pos
#print axioms AntimagicTrees.Rooting.lab_swp_left
#print axioms AntimagicTrees.Rooting.lab_swp_of_ne
#print axioms AntimagicTrees.Rooting.lab_swp_right
#print axioms AntimagicTrees.Rooting.mem_star_iff
#print axioms AntimagicTrees.Rooting.rst_congr
#print axioms AntimagicTrees.Rooting.rst_of_card
#print axioms AntimagicTrees.Rooting.rst_pos
#print axioms AntimagicTrees.Rooting.sm_eq
#print axioms AntimagicTrees.Rooting.sm_swp_left
#print axioms AntimagicTrees.Rooting.sm_swp_of_notMem
#print axioms AntimagicTrees.Rooting.sm_swp_right
#print axioms AntimagicTrees.Rooting.star_eq_of_card
#print axioms AntimagicTrees.Rooting.swp_comm
#print axioms AntimagicTrees.Rooting.swp_of_ne
#print axioms AntimagicTrees.Rooting.swp_swp
#print axioms AntimagicTrees.Rooting.vsum_eq_star
#print axioms AntimagicTrees.Rooting.vsum_lab
#print axioms AntimagicTrees.card_switch_le

-- SwitchCount.lean
#print axioms AntimagicTrees.Rooting.exists_helper
#print axioms AntimagicTrees.Rooting.exists_marks
#print axioms AntimagicTrees.Rooting.mem_star_par
#print axioms AntimagicTrees.Rooting.mem_star_self
#print axioms AntimagicTrees.Rooting.reach_iterate
#print axioms AntimagicTrees.Rooting.reach_leaf
#print axioms AntimagicTrees.Rooting.reach_pair
#print axioms AntimagicTrees.Rooting.repair_card

-- SwitchState.lean
#print axioms AntimagicTrees.Rooting.Src.card_rst_le
#print axioms AntimagicTrees.Rooting.Src.card_touch_le
#print axioms AntimagicTrees.Rooting.State.mono
#print axioms AntimagicTrees.Rooting.State.step
#print axioms AntimagicTrees.Rooting.card_lab_mem_le
#print axioms AntimagicTrees.Rooting.card_offs_le
#print axioms AntimagicTrees.Rooting.count_arith'
#print axioms AntimagicTrees.Rooting.mem_offs

-- TreeCost.lean
#print axioms AntimagicTrees.Rooting.Cut.costE_eq
#print axioms AntimagicTrees.Rooting.Cut.costE_sub_logU
#print axioms AntimagicTrees.Rooting.Cut.cost_le_rate
#print axioms AntimagicTrees.Rooting.Cut.ent_le
#print axioms AntimagicTrees.Rooting.Cut.loadAt_nonneg
#print axioms AntimagicTrees.Rooting.Cut.logU_eq
#print axioms AntimagicTrees.Rooting.Cut.prAt_U
#print axioms AntimagicTrees.Rooting.Cut.sum_cost_le
#print axioms AntimagicTrees.Rooting.Cut.term_le

-- TreeLoad.lean
#print axioms AntimagicTrees.Rooting.Cut.donorLoad_le
#print axioms AntimagicTrees.Rooting.Cut.donorLoad_nonneg
#print axioms AntimagicTrees.Rooting.Cut.fac_pos
#print axioms AntimagicTrees.Rooting.Cut.free_val
#print axioms AntimagicTrees.Rooting.Cut.loadAt_le
#print axioms AntimagicTrees.Rooting.Cut.mainLoad_le
#print axioms AntimagicTrees.Rooting.Cut.mu_eq
#print axioms AntimagicTrees.Rooting.Cut.mu_nonneg
#print axioms AntimagicTrees.Rooting.Cut.mu_rest_le
#print axioms AntimagicTrees.Rooting.Cut.mu_star_le
#print axioms AntimagicTrees.Rooting.Cut.sum_donorLoad_le
#print axioms AntimagicTrees.Rooting.Cut.sum_mainLoad_le
#print axioms AntimagicTrees.Rooting.Cut.sum_mu_le
#print axioms AntimagicTrees.Rooting.Cut.uE_prod_one
#print axioms AntimagicTrees.sum_le_of_cover

-- TreeModel.lean
#print axioms AntimagicTrees.Rooting.Cut.Ok.card_set_le
#print axioms AntimagicTrees.Rooting.Cut.Ok.card_sets_le
#print axioms AntimagicTrees.Rooting.Cut.Ok.pc_end
#print axioms AntimagicTrees.Rooting.Cut.Ok.sets_nonempty
#print axioms AntimagicTrees.Rooting.Cut.Ok.sets_sub
#print axioms AntimagicTrees.Rooting.Cut.card_rests
#print axioms AntimagicTrees.Rooting.Cut.mem_inner
#print axioms AntimagicTrees.Rooting.Cut.mem_rests
#print axioms AntimagicTrees.Rooting.Cut.mem_sets
#print axioms AntimagicTrees.Rooting.Cut.notMem_rests
#print axioms AntimagicTrees.Rooting.Cut.rests_nonempty

-- TreeOk.lean
#print axioms AntimagicTrees.Rooting.Cut.Num.one_le_C
#print axioms AntimagicTrees.Rooting.Cut.Num.α_nonneg
#print axioms AntimagicTrees.Rooting.Cut.acc_factor_ge
#print axioms AntimagicTrees.Rooting.Cut.mem_forms
#print axioms AntimagicTrees.Rooting.Cut.mem_twosAt
#print axioms AntimagicTrees.Rooting.Cut.model_ok
#print axioms AntimagicTrees.Rooting.Cut.model_Φ
#print axioms AntimagicTrees.Rooting.Cut.pA_mem
#print axioms AntimagicTrees.Rooting.Cut.pi_eq
#print axioms AntimagicTrees.Rooting.Cut.pi_form_ge
#print axioms AntimagicTrees.Rooting.Cut.prAt_H_ge
#print axioms AntimagicTrees.Rooting.Cut.prob_nonneg
#print axioms AntimagicTrees.Rooting.Cut.prob_sum
#print axioms AntimagicTrees.Rooting.Cut.pv_form_lt
#print axioms AntimagicTrees.Rooting.Cut.target_label_le
#print axioms AntimagicTrees.Rooting.Cut.target_sum
#print axioms AntimagicTrees.Rooting.Cut.uE_label
#print axioms AntimagicTrees.Rooting.Cut.uE_label_le
#print axioms AntimagicTrees.of_mem_filter

-- TypedConc.lean
#print axioms AntimagicTrees.BddDiff.div
#print axioms AntimagicTrees.BddDiff.mono
#print axioms AntimagicTrees.BddDiff.sum
#print axioms AntimagicTrees.TModel.Ok.rows_mean_bddDiff
#print axioms AntimagicTrees.TModel.Ok.stat_bddDiff
#print axioms AntimagicTrees.TModel.exists_good
#print axioms AntimagicTrees.exists_pow_exp_small
#print axioms AntimagicTrees.half_le_pE_good

-- TypedCount.lean
#print axioms AntimagicTrees.TModel.Ok.card_fam_ext_le
#print axioms AntimagicTrees.TModel.Ok.card_fam_le
#print axioms AntimagicTrees.TModel.Ok.card_fixed
#print axioms AntimagicTrees.TModel.Ok.eq_of_row
#print axioms AntimagicTrees.TModel.Ok.init_of_ext
#print axioms AntimagicTrees.TModel.Ok.le_card_ext
#print axioms AntimagicTrees.TModel.Ok.pE_card_init_le
#print axioms AntimagicTrees.TModel.Ok.pass_congr
#print axioms AntimagicTrees.TModel.Ok.pv_ne
#print axioms AntimagicTrees.TModel.Ok.vld_congr
#print axioms AntimagicTrees.TModel.mem_fam
#print axioms AntimagicTrees.TModel.pv_congr
#print axioms AntimagicTrees.double_count
#print axioms AntimagicTrees.sum_card_comm

-- TypedDegree.lean
#print axioms AntimagicTrees.TModel.Ok.abs_pE_dgt_sub_le
#print axioms AntimagicTrees.TModel.Ok.dg_eq_dgt
#print axioms AntimagicTrees.TModel.Ok.dg_le
#print axioms AntimagicTrees.TModel.Ok.dgt_bddDiff
#print axioms AntimagicTrees.TModel.Ok.lost_le
#print axioms AntimagicTrees.TModel.Ok.lost_nonneg
#print axioms AntimagicTrees.TModel.Ok.pE_Wt_update
#print axioms AntimagicTrees.TModel.Ok.pi_inv_le_of_lt
#print axioms AntimagicTrees.TModel.Ok.sum_forms_le
#print axioms AntimagicTrees.TModel.Ok.sum_lost_le
#print axioms AntimagicTrees.TModel.Ok.sum_sq_dev_le

-- TypedFam.lean
#print axioms AntimagicTrees.TModel.Ok.exponent_ge
#print axioms AntimagicTrees.TModel.Ok.test_ge
#print axioms AntimagicTrees.TModel.exists_fam
#print axioms AntimagicTrees.TModel.exists_mul_ge
#print axioms AntimagicTrees.TModel.fam_core
#print axioms AntimagicTrees.TModel.fam_params

-- TypedGood.lean
#print axioms AntimagicTrees.TModel.Ok.abs_obj_le
#print axioms AntimagicTrees.TModel.Ok.abs_psi_le
#print axioms AntimagicTrees.TModel.Ok.obj_ge
#print axioms AntimagicTrees.TModel.Ok.pE_cost
#print axioms AntimagicTrees.TModel.Ok.sum_D_le
#print axioms AntimagicTrees.TModel.Ok.sum_D_target_true_le
#print axioms AntimagicTrees.TModel.Ok.sum_log_eq
#print axioms AntimagicTrees.TModel.Ok.sum_psi_eq
#print axioms AntimagicTrees.TModel.Ok.sum_sq_le
#print axioms AntimagicTrees.TModel.Ok.target_true_eq_zero
#print axioms AntimagicTrees.TModel.Ok.ts_mem
#print axioms AntimagicTrees.TModel.Ok.tst_ge
#print axioms AntimagicTrees.TModel.Ok.tst_mem
#print axioms AntimagicTrees.TModel.sum_Vx
#print axioms AntimagicTrees.pE_coord

-- TypedGreedy.lean
#print axioms AntimagicTrees.TModel.Ok.R_pos'
#print axioms AntimagicTrees.TModel.Ok.abs_log_le
#print axioms AntimagicTrees.TModel.Ok.deg_inl
#print axioms AntimagicTrees.TModel.Ok.deg_inr
#print axioms AntimagicTrees.TModel.Ok.gm_ok
#print axioms AntimagicTrees.TModel.Ok.one_le_wv
#print axioms AntimagicTrees.TModel.Ok.pair_inl_le
#print axioms AntimagicTrees.TModel.Ok.pair_inr_le
#print axioms AntimagicTrees.TModel.Ok.pi_le_one
#print axioms AntimagicTrees.TModel.Ok.sum_opt
#print axioms AntimagicTrees.TModel.Ok.target_nonneg
#print axioms AntimagicTrees.TModel.Ok.uE_Wt_form_le
#print axioms AntimagicTrees.TModel.Ok.Φ_Wt_mem
#print axioms AntimagicTrees.TModel.card_Vx
#print axioms AntimagicTrees.TModel.gm_R
#print axioms AntimagicTrees.TModel.mem_vs
#print axioms AntimagicTrees.TModel.vi_inj
#print axioms AntimagicTrees.TModel.vr_inj

-- TypedMain.lean
#print axioms AntimagicTrees.TModel.Init.mono
#print axioms AntimagicTrees.TModel.Ok.count_false
#print axioms AntimagicTrees.TModel.Ok.pE_fam_le
#print axioms AntimagicTrees.TModel.Ok.places_compl_le
#print axioms AntimagicTrees.TModel.Ok.set_bound
#print axioms AntimagicTrees.TModel.Ok.sum_g0_eq
#print axioms AntimagicTrees.TModel.count_arith
#print axioms AntimagicTrees.TModel.typed_main
#print axioms AntimagicTrees.exists_log_factorial_sub

-- TypedMean.lean
#print axioms AntimagicTrees.TModel.Ok.abs_pE_rs_sub_le
#print axioms AntimagicTrees.TModel.Ok.abs_Φ_mul_le
#print axioms AntimagicTrees.TModel.Ok.ext_card_le
#print axioms AntimagicTrees.TModel.Ok.hT_mem
#print axioms AntimagicTrees.TModel.Ok.indicator_eq
#print axioms AntimagicTrees.TModel.Ok.le_pE_ts
#print axioms AntimagicTrees.TModel.Ok.rs_bddDiff
#print axioms AntimagicTrees.TModel.Ok.rs_eq
#print axioms AntimagicTrees.TModel.Ok.ts_bddDiff
#print axioms AntimagicTrees.TModel.Ok.ts_eq
#print axioms AntimagicTrees.TModel.Ok.uE_not_inj_le
#print axioms AntimagicTrees.abs_uE_le
#print axioms AntimagicTrees.gs_bddDiff
#print axioms AntimagicTrees.pE_gs
#print axioms AntimagicTrees.pE_uE_comm

-- TypedModel.lean
#print axioms AntimagicTrees.TModel.Ok.C_pos
#print axioms AntimagicTrees.TModel.Ok.Wt_mem
#print axioms AntimagicTrees.TModel.Ok.abs_Wt_update_le
#print axioms AntimagicTrees.TModel.Ok.ac_mem
#print axioms AntimagicTrees.TModel.Ok.card_Q
#print axioms AntimagicTrees.TModel.Ok.hW_mem
#print axioms AntimagicTrees.TModel.Ok.isProb
#print axioms AntimagicTrees.TModel.Ok.m_pos
#print axioms AntimagicTrees.TModel.Ok.pE_Wt
#print axioms AntimagicTrees.TModel.Ok.pi_inv_mem
#print axioms AntimagicTrees.TModel.Ok.sum_card_forms
#print axioms AntimagicTrees.TModel.Ok.uE_forms_pair_le
#print axioms AntimagicTrees.TModel.Ok.wv_le
#print axioms AntimagicTrees.TModel.Ok.wv_pos
#print axioms AntimagicTrees.TModel.Ok.Φ_pos
#print axioms AntimagicTrees.TModel.Wt_eq

-- TypedProd.lean
#print axioms AntimagicTrees.abs_pW_update_le
#print axioms AntimagicTrees.pE_pW
#print axioms AntimagicTrees.pW_le
#print axioms AntimagicTrees.pW_nonneg
#print axioms AntimagicTrees.sum_ty
#print axioms AntimagicTrees.tyAt_update_of_ne
#print axioms AntimagicTrees.tyAt_update_self
#print axioms AntimagicTrees.uE_not_injOn_le
#print axioms AntimagicTrees.uE_pv_le

-- Uniform.lean
#print axioms AntimagicTrees.IsPotential.rate_nonneg
#print axioms AntimagicTrees.eq_of_degree_one
#print axioms AntimagicTrees.linearBound_ge
#print axioms AntimagicTrees.log_term_le
#print axioms AntimagicTrees.numDegree_path_le
#print axioms AntimagicTrees.tree_count_bounds_nonneg

-- Examples.lean
#print axioms AntimagicTrees.D_half_pos
#print axioms AntimagicTrees.Phi_uniform
#print axioms AntimagicTrees.continuous_primitiveD
#print axioms AntimagicTrees.continuous_tent
#print axioms AntimagicTrees.continuous_uniformSum_three
#print axioms AntimagicTrees.gamma_le_half
#print axioms AntimagicTrees.gamma_nonneg
#print axioms AntimagicTrees.hasDerivAt_primitiveD
#print axioms AntimagicTrees.integral_D
#print axioms AntimagicTrees.integral_D_zero_one
#print axioms AntimagicTrees.kappa_le_three
#print axioms AntimagicTrees.kappa_pos
#print axioms AntimagicTrees.load_path2
#print axioms AntimagicTrees.rate_path2
#print axioms AntimagicTrees.uniformSum_one
#print axioms AntimagicTrees.uniformSum_succ
#print axioms AntimagicTrees.uniformSum_three
#print axioms AntimagicTrees.uniformSum_three_mem
#print axioms AntimagicTrees.uniformSum_three_one
#print axioms AntimagicTrees.uniformSum_two

-- Sanity.lean
#print axioms AntimagicTrees.Sanity.D_example
#print axioms AntimagicTrees.Sanity.D_example_ne
#print axioms AntimagicTrees.Sanity.Phi_example
#print axioms AntimagicTrees.Sanity.Phi_example_ne
#print axioms AntimagicTrees.Sanity.admissible_example
#print axioms AntimagicTrees.Sanity.admissible_example_not
#print axioms AntimagicTrees.Sanity.antimagicCount_example
#print axioms AntimagicTrees.Sanity.antimagicCount_example_ne
#print axioms AntimagicTrees.Sanity.entropy_example
#print axioms AntimagicTrees.Sanity.entropy_example_ne
#print axioms AntimagicTrees.Sanity.gamma_example
#print axioms AntimagicTrees.Sanity.gamma_example_ne
#print axioms AntimagicTrees.Sanity.goodCount_example
#print axioms AntimagicTrees.Sanity.goodCount_example_ne
#print axioms AntimagicTrees.Sanity.isGood_example
#print axioms AntimagicTrees.Sanity.isGood_example_not
#print axioms AntimagicTrees.Sanity.isSparseData_example
#print axioms AntimagicTrees.Sanity.isSparseData_example_not
#print axioms AntimagicTrees.Sanity.isSymmetricMinimizer_example
#print axioms AntimagicTrees.Sanity.isSymmetricMinimizer_example_not
#print axioms AntimagicTrees.Sanity.kappa_example
#print axioms AntimagicTrees.Sanity.kappa_example_ne
#print axioms AntimagicTrees.Sanity.linearBound_example
#print axioms AntimagicTrees.Sanity.linearBound_example_ne
#print axioms AntimagicTrees.Sanity.load_example
#print axioms AntimagicTrees.Sanity.load_example_ne
#print axioms AntimagicTrees.Sanity.numBranch_example
#print axioms AntimagicTrees.Sanity.numBranch_example_ne
#print axioms AntimagicTrees.Sanity.numDegree_example
#print axioms AntimagicTrees.Sanity.numDegree_example_ne
#print axioms AntimagicTrees.Sanity.path_rate_nonvacuous
#print axioms AntimagicTrees.Sanity.paths_minimize_nonvacuous
#print axioms AntimagicTrees.Sanity.rate_example
#print axioms AntimagicTrees.Sanity.rate_example_ne
#print axioms AntimagicTrees.Sanity.rate_iff_leaves_nonvacuous
#print axioms AntimagicTrees.Sanity.sparseData_example_all
#print axioms AntimagicTrees.Sanity.sparsity_needed_nonvacuous
#print axioms AntimagicTrees.Sanity.spider_count_nonvacuous
#print axioms AntimagicTrees.Sanity.spider_example
#print axioms AntimagicTrees.Sanity.spider_example_not
#print axioms AntimagicTrees.Sanity.spider_spec_nonvacuous
#print axioms AntimagicTrees.Sanity.sumDensity_example
#print axioms AntimagicTrees.Sanity.sumDensity_example_ne
#print axioms AntimagicTrees.Sanity.uniformSum_example
#print axioms AntimagicTrees.Sanity.uniformSum_example_ne
#print axioms AntimagicTrees.Sanity.uniformSum_law_nonvacuous
#print axioms AntimagicTrees.Sanity.uniform_lower_bound_nonvacuous
#print axioms AntimagicTrees.Sanity.vertexSum_example
#print axioms AntimagicTrees.Sanity.vertexSum_example_ne
