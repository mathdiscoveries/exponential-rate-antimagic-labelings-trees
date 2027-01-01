# Proof guide

This file compares the Lean proof with the written proof in `proof.md`, section by section. All thirteen compared theorems are proved, and none of them assumes a cited result. The names are in the namespace `AntimagicTrees`, and the files are in the folder `PathsAsymptoticallyMinimizeNumberAntimagicLabelings`. **Replaced** marks a step where Lean takes another route or proves less than the written step, and the row says what Lean proves.

Conventions. A tree with `m` edges has the vertices `Fin (m + 1)`. `R : Rooting T` is the tree with a root. The edge from a vertex `v` to its parent is the coordinate `v`, a term of `R.Coord`, and `R.star v` is the set of the edges at `v`. A labeling is `L : R.Coord ≃ Fin m`. `R.lab L c` is the label of `c` in `1, ..., m`, `R.sm L v` is the vertex sum, and `R.rst L v e` is the sum at `v` without the edge `e`. `IsPotential u v M` says that `f(x,y) = e^(u(x) + u(y) + v(x+y))` is the minimizer in the form of Lemma 2.2, with `|u|, |v| <= M`. `uE` is the mean over independent uniform labels, and `pE` is the mean over independent types. In the Lean column `K`, `B`, `delta` and similar letters are the variables of the theorem named there.

## Table of the arguments

| Section | Argument | Lean |
|---|---|---|
| 0 | Series (0.1) for `D` | **Replaced.** The facts that are drawn from it are proved directly: `D_div_sq_mono` (`D(u)/u^2` increases on `(0,1)`), `D_mul_le` (`D(Sp) <= S^2 D(p)` for `0 <= S <= 1`, `0 <= p < 1`), `sq_le_D`. `D_mono` and `convexOn_D` give monotonicity and convexity. |
| 0 | Bounds for `n!` and binomial coefficients | `log_factorial_ge`, `log_factorial_le`, `log_choose_le`. |
| 0 | Azuma-Hoeffding | **Replaced.** The greedy process is controlled by the mean of a sum of squares and by an exponential moment (`mean_Y_le`, `mean_exp_le`), see Section 3. |
| 0 | McDiarmid's inequality | `exists_tail`, for a fixed deviation `t`, at most `K m` independent variables with finitely many values, and differences at most `C/m`. The bound is `2 exp(-c_0 m)` with some `c_0 > 0` that depends on `K`, `C`, `t`. |
| 0 | Reduction to subsequences | **Replaced** by constants that are chosen in a fixed order (`core`, `main_case`, `uniform_lower_bound`). No limit of `ell/m` is taken. |
| 1 | When a labeling of `B_{m,k}` is antimagic | `hub_large`, `leg_condition` (each leg sum exceeds `m` or is an inner label), `antimagic_of_legs` (for `m >= 100` and `10 k <= m` it is enough that the leg sums are distinct and exceed `m`). |
| 1 | Upper bound | `spider_upper`: `2^k A(B_{m,k}) <= (m(m+1+2k))^k (m-2k)!`. |
| 1 | Lower bound | `legChoices_step` for one more leg, `log_legChoices` for the product, `spider_lower`. |
| 1 | The estimate with `C_1 = 40`, `m_0 = 100` | `spider_count`. |
| 1 | The consequence | `no_degree_bound`, with `k` the integer part of `m/500`, and `gamma_le_half`. |
| 2 | Lemma 2.1 | `young_exp`, `dualJ_le_Phi`. For the equality case Lean states the value: `Phi_eq_of_potential` gives `Phi(f) = 1 + 2 int u + int v` if `f = e^(u+u+v)` on the square and `1 - Tf = e^v` on `(0,2]`. |
| 2 | Lemma 2.2, attainment and uniqueness | **Replaced** the weak compactness. By quantitative strict convexity of `r log r` a minimizing sequence is a Cauchy sequence in `L^1`: `log_gap`, `integral_abs_sub_le`, `exists_minimizing_sequence`, `exists_limit`, `exists_admissible_Phi_eq`. Uniqueness is `minimizer_unique`, and the symmetries follow in `isSymmetricMinimizer_of_eq`. |
| 2 | Lemma 2.2, Step 1 | `dualJ_le_optV` is (2.3), with `exp_optV`. **Replaced** the weak compactness in the box: `dualJ_gap` is a strong concavity bound, and `exists_box_maximizer` gives a maximizer under `\|u\| <= M`. |
| 2 | Lemma 2.2, Step 2 | `admissible_tilt`, `sumDensity_tilt_le` (`TF_0 <= 5/6`), `linear_sub_exp_le`, `integral_abs_potential_le` (the bound 18) and `integral_abs_u_le` (the bound 54), whenever the dual functional is nonnegative at `(u,v)`. |
| 2 | Lemma 2.2, Step 3 | `first_order`, `le_rowInt`, `rowInt_le`, and `exists_critical` for the bound `M = 73`: `a q = 1` almost everywhere. |
| 2 | Lemma 2.2, Step 4, (2.1), (2.2) | `exists_potential` (a continuous version), `exists_isPotential`, and the fields and lemmas of `IsPotential`: `le_density`, `density_le`, `sumDensity_le` (`max t < 1`), `sumDensity_symm`, `gamma_eq`. `rate_congr` shows that `G(T)` is the same for every symmetric minimizer. |
| 2 | Lemma 2.3 (i) | `gamma_gt`, `gamma_le_half`, `constants_bounds`. |
| 2 | Lemma 2.3 (ii), (iii) | `uniformSum_basic'`, `uniformSum_le`, `integral_D_uniformSum_le`, `integral_uniformSum_three_sq` (the value `11/20`), `D_le_of_le_three_quarters`, `kappa_lt`. |
| 2 | Lemma 2.3 (iv) | `Admissible.entropy_nonneg` for every admissible density, `kappa_lt_gamma`. |
| 3 | Setting, (H1), (H2) | `GreedyModel` and `GreedyModel.Ok`; (H2) is the field `pair`. **Replaced** (H1): every vertex has a target degree `d(v)` in `[0,1]`, equal to `1` for rows, and `greedy_count` assumes that the sum of the squares of the deviations is at most `eps R`. |
| 3 | The process, (3.1), (3.3) | **Replaced** the largest deviation of the degrees by the sum `Y` of the squares of the deviations. `drift_term` and `change_term` are the calculation for one step, `mean_Y_le` bounds the mean growth of `Y`, and `abs_W_sub_le` bounds the difference between the total weight and `R` in terms of `Y`. No stopping time is used. Only sums over all live vertices are controlled. For a single vertex `v` the number `av i v = 1 - d(v) i/R` only serves to reweight the options, and it is not claimed to be close to the probability that `v` is still free. |
| 3 | Tests, (3.2) | **Replaced** by `mean_track_le` and `mean_exp_le`. In `greedy_count` the matchings that are counted have test sums at least `(L/R) sum b psi - e_2 R`. Only this lower bound is needed. |
| 3 | (b), the probability of one or two options | **Replaced.** It serves only (P4), which is not needed here, see "Donors" below. |
| 4 | Grid density | **Replaced** the grid with a fixed number `J` of cells by a grid of `m` by `m` cells: `grid` is the mean of the minimizer over a cell. `grid_row`, `grid_col` (all row and column means are `1`), `grid_mem`, `grid_close`, `grid_entropy` (for large `m` the entropy of the grid is at most the entropy of the minimizer up to a small error). |
| 4 | (4.1) | `IsPotential.le_density`, `IsPotential.density_le`, `IsPotential.sumDensity_le`, `uniformSum_le`. |
| 4 | Pieces | **Replaced.** The tree is cut at the vertices of degree above `K` and at the vertices whose depth lies in one residue class: `Rooting.Ret`, `Rooting.pc`, `pc_star` (all edges at a retained vertex are in one piece), `card_pc_le` (a piece has at most `(K+1)^Delta` edges), `card_high_le`, `exists_residue`, `card_notRet_le` (few vertices are omitted). |
| 4 | (4.2), the load `w'` | **Replaced.** The load of the retained vertices is compared at once with the full load `w`: `mainLoad_le`. |
| 4 | Piece densities | `Rooting.fac` is the factor at a vertex of degree two. `peel_label` (a label is uniform) and `peel_star` (the labels at one vertex have the density of the factor at this vertex alone) replace the chains by removing the factors one after the other. `uE_prod_one`: the total mass is `1`. |
| 4 | The densities `t_F` and `g_d` of the sums | `grid_sum_le`, `uniform_sum_le`, `mu_star_le`, as upper bounds up to a small error, for large `m`. The other direction is not needed. |
| 4 | Marginal bound | **Replaced.** It serves only Lemma 5.3. Lean uses `mu_rest_le`: the sum at an end of a donor that is not a leaf, without the label of the donor, has a given value with probability at most `E/m`. |
| 4 | Label types and reserved sums | `Ty` with the types `A`, `H`, `U`, and `Rooting.Cut.prob`. **Replaced** the random `ell`-subset `A`: the types of the integers are independent, and an integer from `1` to `m` has the type `A` with probability `ell/m` (two types) or `0` (one type). There are two types if `ell >= eta_1 m` for a small constant `eta_1`, or if the donors are edges at leaves. |
| 4 | (4.3) | `CutData.gap`, `gap_arith`, for the full load, the donor forms and the errors together. |
| 5 | Options and weights (5.1) | `TModel`, `TModel.Wt`, `TModel.Vld`, and `Rooting.Cut.model` for a tree. **Replaced** the resources: an option also uses, for each donor `d` in the piece, the sums at the ends of `d` that are not leaves, without the label of `d`. |
| 5 | Linear forms, (5.2) | `uE_val_le`, `uE_pair_le`, `uE_shift_eq_le`, `uE_not_inj_le`. For a given value of one form Lean bounds the loss by coincidences only in total over the values (`sum_lost_le`), which is enough for the sum of squares. |
| 5 | Pair bound (H2) | `pair_inr_le`, `pair_inl_le`, `gm_ok`. |
| 5 | Lemma 5.1, (E1) and (E2) | `abs_pE_rs_sub_le`, `abs_pE_dgt_sub_le`, `sum_sq_dev_le`, `sum_sq_le`. **Replaced** the bound `O(m^(-1/5))` for each degree by a small sum of squares. For labels the target is at most `1` (`target_label_le`), and for sums it is the load divided by the probability of the type (`target_sum`). |
| 5 | Lemma 5.1, (E3) and (E4) | `sum_log_eq`, `obj_ge`, `sum_g0_eq` for (E3), `pE_cost` and `sum_D_le` for (E4). Only the bounds in the needed direction are proved. |
| 5 | Lemma 5.1, concentration | `rs_bddDiff`, `dgt_bddDiff`, `stat_bddDiff`, `exists_good`: for large `m` and at most `m^(n_0)` tests, with probability at least `1/2` all statistics are close to their means at once. |
| 5 | The claim on donor candidates | **Replaced** by the distinction in `main_case` whether many vertices of degree at least two have no leaf among their children. If so, `cutData_inner` takes donors that join two retained vertices. If not, `cutData_leaf` takes donors at leaves. Different donors have different parents (`exists_donors`). Interference is excluded when a donor is used, see Section 7. |
| 5 | The test and Lemma 5.2 | `TModel.Pass`, `acc_factor_ge`, `model_ok` (field `pass_mean`), `le_pE_ts`, `tst_ge`. |
| 5 | Lemma 5.3 | **Replaced**, see "Donors" below. |
| 6 | (6.1) | `TModel.ent`, `TModel.logU`, `TModel.costE`, with `costE_eq` and `costE_sub_logU`. |
| 6 | Proposition 6.1, (6.2) | `typed_main`: for every `delta > 0`, all large `m` and at most `m^(n_0)` tests there is a set `Qs` of rows that contains all but at most `delta m` edges, such that at least `m! exp(-costE - ent + logU - delta m)` bijections are valid in these rows for some types and pass every test with at least `theta \|Dn\| - delta m` donors. Here `theta <= 1`, and the probability that an integer from `1` to `m` has a type accepted by the label at an edge may depend on the edge but not on the integer. |
| 6 | (P1), (P2), (P3) | `TModel.Init`, with `vld`, `sep`, `many`. `ty_leaf`, `ty_sum` and `sm_inj` are the consequences for labels at the leaves in `CleanLeaf` and for sums. |
| 6 | (P4) | **Replaced** by `sep_donors`, see "Donors" below. |
| 6 | Auxiliary rows | **Replaced** by the target degrees `d(v) <= 1` in `GreedyModel`. The terms `D(d(v))` in `greedy_count` take the place of the sums over auxiliary rows. |
| 6 | Counting histories | **Replaced** the probability of a history by a recursion for the number of ways to finish, with Jensen's inequality in every step. `kap` and `main` are predictions from the target degrees and the weights, and only the sum of `kap` over the live vertices is compared with the process: `mean_kap_ge`, `mean_pot_le`, `exp_main_le`, `exp_le_ways`, `ways_le`, `greedy_core`, `greedy_count`. |
| 6 | From histories to labelings | `card_fam_ext_le`, `le_card_ext`, `card_fam_le`, `exists_fam`. **Replaced** the choice of `A`: `pE_card_init_le` and `pE_fam_le` average over the types, and `count_false` finds one good set of rows. |
| 7 | Marking | For `m >= 2`, `exists_marks` gives for every vertex an edge at this vertex and another edge that meets it in exactly one end. `Cut.bad`, `V₁`, `V₂` are the vertices that need a repair, with `card_V₁_le` and `card_V₂_le`. `V₂` is item 6 of the written list. |
| 7 | (7.1) | The field `mark` of `Rooting.Stl`: for donors at leaves, the settled sums are not labels of marked edges, except the label at a leaf itself. |
| 7 | Untouched vertices | `exists_src`: the vertices outside `V₁` and `V₂` are settled in an initial labeling. |
| 7 | Donors | `Rooting.Src`, `Rooting.Passes`, `passes_of_pass`, `card_touch_le`. |
| 7 | The procedure, (R1), (R2), (R3) | **Replaced** the order by components. The vertices are settled one after the other. A vertex of `V₂` takes one exchange at a leaf next to it (`reach_leaf`). A vertex of `V₁` takes two exchanges, at two edges that meet (`reach_pair`): the first makes the lists at the two ends of the other edge disjoint, which is (R1), and the second settles both ends. |
| 7 | The result is valid | `Stl.step` for one exchange, `Stl.good` at the end. |
| 7 | Number of choices | `State.step`: at least `p - 64 B^2 K` donors can be used, where `p` donors pass each test and `K` bounds the number of exchanges, marked edges, elements of `Z` and vertices with a nontrivial list, plus one. |
| 7 | Multiplicity | `card_switch_le`, `reach_iterate`, `repair_card`, `card_inits_le`, `card_smallSets_le`, `repair_log`. |
| 7 | Proposition 7.1 | `core_step`, with explicit errors. |
| 8 | The function `L(c,w)` | `costFn`, with `costFn_eq`, `costFn_one_sub` (`L(1-a,w) = D(a+w) - D(a)`), `costFn_step` and `costFn_shift` in place of the two derivatives. |
| 8 | Comparison with `G(T)` | `term_le`, `sum_cost_le`, `ent_le`, `cost_le_rate`: the exponent is at most `m G(T)` up to a small multiple of `m`. Lean needs only this direction. `load_le` is the bound for the full load. |
| 8 | The limits in `K`, `xi`, `J` | **Replaced** by the choice of constants in `err_total` and `core`. `main_case` is the result for large `m` and trees with at least `2 eta_0 m` vertices other than leaves, if every list has at most `B` elements, the forbidden values are larger than `m`, and the number of forbidden values plus the number of vertices with a nontrivial list is at most `eps_0 m`. |
| 9 | `G(T) >= 0` | `IsPotential.rate_nonneg`. |
| 9 | The case that `ell/m` tends to `1` | **Replaced** by `near_star`, see "Trees close to a star" below. |
| 10 | (10.1) | `linearBound_le`, with `mix_facts` for the density `p`, `D_shift` for the first integral and `D_mul_le` for the second. |
| 10 | The three estimates | `mix_facts` for `int D(p)` and `P_1 <= 1/6 + q/3`, with `integral_uniformSum_unit_le` and `integral_sumDensity_half`; `sq_le_D`; `D_half_le` for `int_1^2 D(qt) >= D(q/2)`. |
| 10 | `E(lambda,q) >= 1/20` | `section_ten_constant`. |
| 11 | Chains | **Replaced** the chains by a root at a leaf: `Rooting.twos` are the vertices of degree two, with `card_twos`, and `exists_child` gives the next edge. `numDegree_add` counts the vertices, and `numBranch_add_two_le` gives `n_{>=3} + 2 <= ell`. |
| 11 | Records | `antimagicCount_le`. The record is the labels of the edges that are not the lower edge at a vertex of degree two, and the set of the labels that have a successor. |
| 11 | Arrays | `succMaps`, `arrays`, `card_arrays`. |
| 11 | (11.1) | `sum_log_weight_ge` with `riemann_one`, as a lower bound for `log W`. |
| 11 | (11.2) | **Replaced** the chain rule for entropies by a counting inequality for each order of the rows: `sum_prod_avail_le_one`, `card_mul_log_add_le`. The random times are uniform on finitely many values, and ties are broken by a fixed order of the rows. |
| 11 | Real and auxiliary rows | `exists_conf` (two different rows, or one row, block an alternative choice), `card_times`, `sum_log_avail_le`, `entropy_bound`, `riemann_uniform`. `exists_mean_log` and `mean_log_le` give upper bounds for the two means, `-2` and `-1` up to a small error. |
| 11 | The bound for `n(rec)` and the upper bound | `log_card_succMaps_le`, `mul_log_le`, `exists_upper_bound`. |
| 11 | The lower bound, the path, all trees | `tree_count_bounds`, `paths_minimize`, `path_rate`, with `numDegree_path_le`. |
| 11 | The equivalence, (11.3) | `rate_iff_leaves`. The limit of `x log(e/x)` is replaced by the bound `ell log(e m/ell) <= 2 sqrt(t) m` for `ell <= t m` (`log_term_le`). |
| 12 | The sparsity hypothesis | `sparsity_needed`, for every `m`. |
| 13 | The program | Lean does not use it. The numerical inequalities are proved in `spider_count`, `no_degree_bound`, `gamma_gt`, `kappa_lt` and `section_ten_constant`. The controls on small cases are not part of the proof. |

The whole theorem `antimagic_tree_rate` collects the parts in `Main.lean`. `minimizer_exists_unique` is in `Attainment.lean`. Two compared theorems concern the definitions: `uniformSum_law` shows that `g_d` is the density of a sum of `d >= 1` independent uniform variables and is zero outside `[0, d]`, and `spider_spec` describes the shape of `B_{m,k}` for `2k <= m`.

## Donors

The written proof bounds the number of donors `g` whose sum `y_a` has a given value by a second moment, (P4), which needs Lemma 3.1(b), the marginal bound and Lemma 5.3. In Lean the sums at the ends of a donor without its label are themselves resources of an option. There are two kinds of resources: a sum over a single edge counts as a label, and a sum over two or more edges counts as a sum. Options of the greedy family are disjoint, so for donors in different pieces two of these partial sums are different if they are of the same kind (the field `sep` of `TModel.Init`). For two partial sums of different kinds in different pieces Lean does not claim this. Inside a piece they are different by the definition of an option, whatever their kinds, unless they are sums over the same set of edges. Only ends that are not leaves count here, because the set of other edges of a pendant edge at its leaf is empty. At most two edges have the same nonempty set of other edges at an end, because an edge of this set has only two endpoints (`card_of_rest`). So a value occurs for at most eight donors (`sep_donors`), and the exclusions of (R3) are counted without the inequality of Cauchy and Schwarz (`Src.card_rst_le`).

The price is a larger load, because the additional sums also occupy integers. The number of donors is at most `tau m` with a small constant `tau`, so the additional load is small (`donorLoad_le`, `sum_donorLoad_le`). The number of donors is at least `tau m / 2`, and a fixed proportion of them passes each test. The number of exchanges is small compared with this, since the constant `beta` in `core` is chosen after `tau`.

## Trees close to a star

`near_star` treats the trees in which at most `eta m` vertices are not leaves, for large `m` and lists `F` and sets `Z` that satisfy `IsSparseData B C eta F Z`. Here `eta` and the bound for `m` depend on `B`, `C` and `delta`. The written proof labels the edges outside a large set of leaf edges first, and then completes the labeling in two cases. Lean starts from all bijections in which two chosen edges at each vertex other than a leaf have labels above `m/2` (`card_big_labelings`). Then the sums at these vertices exceed `m` and differ from the labels at leaves.

The vertices that are not leaves or have a nontrivial list are settled in the order of decreasing depth. One step makes two exchanges. The edge from `v` to its parent takes the label of a leaf edge `g`, and a second leaf edge at the same vertex as `g` exchanges its label with a leaf edge `h`. The parent of `h` is not `v`, but it may be the parent of `g`. A pair `(g, h)` can fail for a reason in `BadG` or for a reason in `BadH`. For a fixed `g` few `h` satisfy `BadG`, and for a fixed `h` few `g` satisfy `BadH` (`card_badG_le`, `card_badH_le`). Added over all pairs, this leaves a fixed proportion of the pairs that can be used (`not_bad`), and a step loses at most the factor `128` (`settled_step_le`, `settled_all`). The number of steps is at most the number of these vertices, so the loss is `e^(-delta m)`.

At most one vertex cannot be settled in this way, a vertex with at least `7m/8` of the leaves. Its sum is larger than all values at the other vertices and all forbidden values (`settled_good`, `near_star_count`). This includes the case `r = 1` of the written proof.
