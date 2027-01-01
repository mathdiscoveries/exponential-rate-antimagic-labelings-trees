# Exponential rate of antimagic labelings of trees

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Give the `m` edges of a tree the labels `1, ..., m`, each label once. The labeling is antimagic if the sums of the labels at the vertices are pairwise distinct. This Lean 4 library proves bounds for the number of antimagic labelings among the `m!` labelings, on the exponential scale: the path has asymptotically the smallest number among all trees with `m` edges, and its exponential rate is the value of a variational problem. The [companion paper](https://mathdiscoveries.org/results/exponential-rate-antimagic-labelings-trees) presents the result. The [statement](sources/target.md) and the [written proof](sources/proof.md) are in this package.

## The result

Let `A(T)` be the number of antimagic labelings of a tree `T`, let `n_d` be the number of vertices of degree `d`, `ℓ = n_1` the number of leaves and `b` the number of vertices of degree at least `3`. Put `D(u) = u + (1 - u) log(1 - u)`. The constant `γ` is the infimum of `∫ f log f + ∫ D(Tf)` over the probability densities `f` on the unit square with uniform marginals for which the density `Tf` of `x + y` is at most `1` almost everywhere. The constant `κ` is `∫ D(g_3)`, where `g_d` is the density of the sum of `d` independent uniform variables on `[0,1]`. An error `o(m)` is uniform over all trees with `m` edges.

* **The whole theorem** (`antimagic_tree_rate`) collects the constants, a symmetric minimizer and parts (A), (B) and (C) of the statement.
* **The constants** (`constants_bounds`). `0.4018 < γ ≤ 1/2` and `κ < 0.395`.
* **The minimizer** (`minimizer_exists_unique`). The infimum `γ` is attained. The minimizer is unique up to a null set, and it is symmetric under the exchange of `x` and `y` and under `(x, y) ↦ (1 - x, 1 - y)`.
* **Paths are asymptotically minimal** (`path_rate`, `paths_minimize`). The path with `m` edges has `log(A/m!) = -γm + o(m)`. Every tree with `m` edges has `log(A(T)/m!) ≥ -γm - o(m)`, so `log A(T)` is at least the value for the path up to `o(m)`.
* **All trees** (`tree_count_bounds`). There is an absolute constant `C₀` such that `-γm + ℓ/20 + (γ - κ)b - o(m) ≤ log(A(T)/m!) ≤ -γm + C₀ ℓ log(em/ℓ) + o(m)`.
* **The equality case** (`rate_iff_leaves`). For every sequence of trees, `log(A(T)/m!) = -γm + o(m)` holds if and only if `ℓ = o(m)`.
* **A stronger lower bound** (`uniform_lower_bound`). Fix an integer `B ≥ 1`, a real `C > 1` and a sequence `ε_m → 0`. Every vertex `v` has a list `F_v` of at most `B` integers that contains `0` and has its other elements in `[m+1, Cm]`, and `Z` is a set of integers in `[m+1, Cm]`. The number of elements of `Z` plus the number of vertices with `F_v ≠ {0}` is at most `ε_m m`. Let `N` be the number of labelings for which all values `s(v) + a`, `a ∈ F_v`, are distinct and outside `Z`, where `s(v)` is the sum at `v`. Then `log(N/m!) ≥ -m G(T) - o(m)`, uniformly also over the lists and `Z`. The rate `G(T)` depends only on the minimizer and the numbers `n_d/m`. The theorem also states `log(N/m!) ≥ -γm + ℓ/20 + (γ - κ)b - o(m)`. This follows from the first bound, because `-m G(T) ≥ -γm + ℓ/20 + (γ - κ)b - o(m)` (`linearBound_le` in `RateBound`).
* **The sparsity condition** (`sparsity_needed`). Without the bound `ε_m m` the last result fails: for the path with `F_v = {0, m+1}` at every vertex and `Z = {m+1}` no labeling is counted.
* **Stars with subdivided edges** (`spider_count`, `no_degree_bound`). Let `B_(m,k)` be the tree with a hub, `m - 2k` leaves at the hub and `k` legs of length two. For `m ≥ 100` and `1 ≤ k ≤ m/10`, `|log(A(B_(m,k))/m!) + k log 2| ≤ 40 k²/m`. Since `γ ≤ 1/2 < log 2`, a vertex of degree two can cost more than `γ`, and the bound `log(A(T)/m!) ≥ -γ n_2 - κ b - o(m)` fails.
* **Two definitions** (`uniformSum_law`, `spider_spec`). The function `uniformSum d` is the density `g_d` for `d ≥ 1`, with the value zero outside `[0, d]`, and `spider m k` is the tree `B_(m,k)` for `2k ≤ m`.

The errors `o(m)` are not explicit. The library does not say that the path has the fewest antimagic labelings among the trees of a given size.

Two points about these statements are easy to misread.

* **Small sizes.** The tree with one edge has no antimagic labeling. So the threshold `M` in `tree_count_bounds` and `paths_minimize`, where the count is positive for every tree with `m ≥ M` edges, is at least `2`. In `uniform_lower_bound` the threshold can always be enlarged to at least `2`, but the positive count alone does not force this: where `ε_m` is negative, there are no lists and sets to consider. In `spider_count`, `m ≥ 100`, and in the same part of `antimagic_tree_rate`, `1 ≤ k ≤ m/10` gives `m ≥ 10`.
* **The integrals in `G(T)`.** For every symmetric minimizer the integrands are integrable and bounded almost everywhere. A minimizer is determined only up to a null set, so single values can be arbitrary.

## Building and reading the proofs

Use Lean and Mathlib v4.35.0. Run `lake build` at the package root, then `lake env lean PathsAsymptoticallyMinimizeNumberAntimagicLabelings/Verify.lean` for the axiom queries. All thirteen theorems listed in `comparator.json` are proved, and none assumes an external hypothesis. The proved library contains no `sorry` and no `native_decide`, and it uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Only `Challenge.lean`, which states the theorems, has intentional placeholders. `Solution.lean` imports the library.

The [proof guide](sources/lean-proof.md) matches each step of the written proof to the library and explains the steps that Lean proves in another way. [BARRIERS.md](BARRIERS.md) lists the files of the compared theorems. The files under `PathsAsymptoticallyMinimizeNumberAntimagicLabelings` are:

* `Defs`: the definitions of `Challenge.lean`. `Sanity` tests them, with the examples of `Examples` and `SmallTrees`.
* `Density`, `Attainment`, `WeakDuality`, `DualConcave`, `DualMax`, `DualBound`, `DualFinal`, `ProductForm`, `UniformSums`, `Constants`: the variational problem, its minimizer in product form, and the constants.
* `Rooted`, `TreeDegrees`, `PathSpider`, `CountEquiv`, `SpiderCount`, `SpiderRate`: rooted trees, counts of degrees, and the trees `B_(m,k)`.
* `RateBound`: the linear bound for `G(T)`.
* `Entropy`, `RiemannSums`, `ArrayBound`, `SuccBound`, `UpperBound`: the upper bound.
* `GreedyStep`, `GreedyDrift`, `GreedyModel`, `GreedyValue`, `GreedyJensen`, `GreedyCount`, `GreedyMain`: the lower bound for a weighted number of matchings.
* `ProdExp`, `Forms`, `TypedProd`, `TypedModel`, `TypedMean`, `TypedDegree`, `TypedGreedy`, `TypedCount`, `TypedConc`, `TypedGood`, `TypedFam`, `TypedMain`: options with label types, and the number of initial labelings.
* `Switch`, `SwitchState`, `SwitchCount`: the repair of a labeling by exchanges.
* `StarStep`, `StarPairs`, `NearStar`, `NearStarMain`: trees with few vertices other than leaves.
* `Peel`, `GridDensity`, `SumLaws`, `Pieces`, `TreeModel`, `TreeOk`, `TreeLoad`, `CostIneq`, `TreeCost`: the pieces of a tree, their densities and the cost.
* `Clean`, `CleanCount`, `CutOf`, `CoreStep`, `Core`, `Donors`, `LowerBound`: the lower bound for the other trees.
* `Uniform` combines the bounds, and `Main` proves the whole theorem. `Verify` has the axiom queries.

## Corrections to the search log

Some rows of the search log were not exact when they were first written. The correct statements are these.

* Restatement A, on the path: the pairs of labels at consecutive edges form a directed path through `1, ..., m`. Only with `0` added before the first and after the last label do they form a cycle, on `{0, ..., m}`.
* Restatement A, on general trees: it is not enough that `Z` and the set of vertices with a nontrivial list are sparse. For fixed `B ≥ 1` and `C > 1` every list `F_v` must contain `0` and have at most `B` elements, and the nonzero elements of the lists and the elements of `Z` must lie in `[m+1, Cm]`.
* Restatement B: the sums are not only locally dependent. The labels come from one random permutation, so in general the sums at distant vertices are dependent too. All sums have discrete laws. For a fixed degree `d` the rescaled sum has the density `g_d` only in the limit, and at the hub of a star the sum is deterministic. Mingchang Liu had already proved the order `exp(-Θ(n))` for paths. What the search did not find is the exact exponential rate and the uniform comparison with all trees.
* Row C11, Mora and Tey: by Proposition 2.8 a connected graph with at least three edges is universal antimagic if every vertex of degree at least two has a neighbour of degree one. Theorem 3.1 asks this only of the vertices of degree at least three, and gives the weaker property arithmetic antimagic.
* Row C13, Beck and Zaslavsky: Theorem 7.1 assumes that no two of the linear forms are equal. So the counting function of a graph is a monic quasi-polynomial if no two vertices have the same set of edges. For `K_2` it is zero.

## Prior Work and Antecedents

* Mingchang Liu, [Counting Antimagic Labelings of Large Connected Graphs](https://hexagonmath.org/abs/2612.04283v2): proves `A(P_n)/(n-1)! = exp(-Θ(n))` for the path on `n` vertices, and treats the star and the star with one subdivided edge. It asks for a constant `γ` with the rate `exp(-γn + o(n))` for paths and the matching lower bound for all trees. `path_rate` and `paths_minimize` answer this question.
* Jacob Oakwood, [The exponential growth rate of semi-queens on an ordinary board](https://certxiv.org/pdf/certxiv:2612.00063v1.pdf): the rate for permutations with distinct differences, with the same variational problem. The upper bound for the path would also follow from it. The Lean proof and sources/proof.md derive the rate without this theorem. The companion computation for the paper (https://mathdiscoveries.org/results/exponential-rate-antimagic-labelings-trees) uses Oakwood's enclosure of exp(-γ), which gives γ < 0.4224284, for the example with five edges that shows the need for an error term.
* Jacob Oakwood, [The exponential growth rate of OEIS A322859](https://certxiv.org/pdf/certxiv:2612.00062v1.pdf): a lower bound for a weighted count by a random greedy process. `greedy_count` has the same form for options with a bounded number of resources, with another proof.
* Michael Simkin, [The number of n-queens configurations](https://doi.org/10.1016/j.aim.2023.109127) ([arXiv:2107.13460](https://arxiv.org/abs/2107.13460)): the scheme of an entropy problem for a limit density, with an entropy bound from above and a weighted random process from below.
* Zur Luria, [New bounds on the number of n-queens configurations](https://arxiv.org/abs/1705.05225): the entropy bound with a random order, which the upper bound here uses for weighted arrays.
* Colin McDiarmid, [On the method of bounded differences](https://doi.org/10.1017/CBO9781107359949.008) (1989): the standard inequality for functions with bounded differences, which the written proof uses in Lemma 5.1 (degrees and other statistics) and Lemma 5.2 (tests of the donor edges). This survey was not read, and the inequality is used as quoted in Warnke, Theorem 1. `exists_tail` proves the form that is needed, for a fixed deviation `t > 0`, at most `K m` independent variables with finitely many values, and differences at most `C/m`.
* Lutz Warnke, [On the method of typical bounded differences](https://arxiv.org/abs/1212.5796) ([doi:10.1017/S0963548315000103](https://doi.org/10.1017/S0963548315000103)): Theorem 1 quotes McDiarmid's inequality from that survey, for deviations above the mean. The results of this paper on typical differences are not used.
* Yuping Gao and Songling Shan, [Proof of the Antimagic Labeling Conjecture for Graphs and Digraphs of Large Order](https://arxiv.org/abs/2612.27761): every connected graph with at least `10^795` vertices is antimagic. For trees with sufficiently many edges `paths_minimize` proves this in another way, without an explicit bound.
* Jen-Ling Shang, Spiders are antimagic, Ars Combinatoria 118 (2015), 367-372: all spiders are antimagic, according to the [summary](https://zbmath.org/1349.05303) in zbMATH. The paper itself was not read. `spider_count` proves it for the trees `B_(m,k)` with `m ≥ 100` and `1 ≤ k ≤ m/10`, by counting.
* Fei-Huang Chang, Wei-Tian Li, Daphne Der-Fen Liu and Zhishi Pan, [On k-Shifted Antimagic Spider Forests](https://doi.org/10.1016/j.dam.2024.07.036) ([arXiv:2112.13582](https://arxiv.org/abs/2112.13582)): spiders whose legs have length one or an even length are antimagic, among them the trees `B_(m,k)` with `m - k ≥ 3`.
* Mercè Mora and Joaquín Tey, [Antimagic and product antimagic graphs with pendant edges](https://arxiv.org/abs/2405.05375): connected graphs with at least three edges in which every inner vertex has a leaf neighbor are antimagic. This covers the trees `B_(m,k)` with `m ≥ 3` and `2k < m`.
* Nikolay Ulyanov, [Graph Puzzles VI.1-preview: Edge-graceful and antimagic labellings of large trees](https://hexagonmath.org/abs/2612.03432v3): every tree with at least `10^28 + 1` vertices is antimagic. For trees with sufficiently many edges `paths_minimize` proves this in another way, without an explicit bound.
* Luke Branson and Andrew M. Sutton, [Antimagic Labelings for Trees of Order 3 to 25](https://doi.org/10.13020/pnrb-cm94) (2023): a data set with an antimagic labeling of every tree with 3 to 25 vertices. Only its description was read.
* Matthias Beck and Maryam Farahmand, [Partially Magic Labelings and the Antimagic Graph Conjecture](https://arxiv.org/abs/1511.04154): bipartite graphs without isolated vertices and components `K_2` have labelings with distinct sums if labels may be repeated. For trees with sufficiently many edges this follows from `paths_minimize`.
* Sean Eberhard, Freddie Manners and Rudi Mrazović, [Additive triples of bijections, or the toroidal semiqueens problem](https://arxiv.org/abs/1510.05987), and Candida Bowtell and Peter Keevash, [The n-queens problem](https://arxiv.org/abs/2109.08083): neighbouring counts, of permutations with distinct sums modulo `n` and of placements of queens.
* Matthias Beck and Thomas Zaslavsky, [Inside-out polytopes](https://arxiv.org/abs/math/0309330): for a fixed graph, the number of antimagic labelings with labels from a growing interval is a quasi-polynomial.
* Tyler B. Hughes, [A Deletion Identity for Antimagic Labelings of Regular Graphs, Counts for Small Trees, and a Lean Check of Trees Grafted on S(6k, 2, 2)](https://mathdiscoveries.org/results/hartsfield-ringel-antimagic): our earlier count, in which only the path has the smallest number of antimagic labelings among the trees with `n` vertices, `4 ≤ n ≤ 10`. Nothing from it is used here.
* Nora Hartsfield and Gerhard Ringel, Pearls in Graph Theory, Academic Press (1990): the book poses the conjecture that every connected graph other than `K_2` is antimagic. It was not read; the papers above quote the conjecture.

There is also a [Lean proof](https://github.com/JakeSmithDev/A322859-growth-rate/tree/v1.3.0) by Jacob Oakwood of the two limits for permutations. Nothing from it is used here. [litsearch.md](sources/litsearch.md) records the searches, and [references-checked.md](sources/references-checked.md) has the place where McDiarmid's inequality was read.

## Authorship

The human author Tyler B. Hughes operates the workflow and curates the release. AI systems handled the mathematical discovery, the written proof, the Lean 4 formalization and the documentation. The license is Apache 2.0.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
