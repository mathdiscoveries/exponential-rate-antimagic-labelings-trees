# Formalization status

All thirteen compared theorems are proved, and none has an external hypothesis. The proved library and `Solution.lean` contain no `sorry` and no `native_decide`. The library depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. `PathsAsymptoticallyMinimizeNumberAntimagicLabelings/Verify.lean` asks for the axioms of each declaration it lists. The separate statement file `Challenge.lean` has thirteen intentional placeholders.

| Compared theorem | Proof file under `PathsAsymptoticallyMinimizeNumberAntimagicLabelings` | Status |
|---|---|---|
| `antimagic_tree_rate` | `Main.lean` | Proved |
| `constants_bounds` | `Constants.lean` | Proved |
| `minimizer_exists_unique` | `Attainment.lean` | Proved |
| `uniform_lower_bound` | `Uniform.lean` | Proved |
| `tree_count_bounds` | `Uniform.lean` | Proved |
| `path_rate` | `Uniform.lean` | Proved |
| `paths_minimize` | `Uniform.lean` | Proved |
| `rate_iff_leaves` | `Uniform.lean` | Proved |
| `spider_count` | `SpiderRate.lean` | Proved |
| `no_degree_bound` | `SpiderRate.lean` | Proved |
| `sparsity_needed` | `PathSpider.lean` | Proved |
| `uniformSum_law` | `UniformSums.lean` | Proved |
| `spider_spec` | `PathSpider.lean` | Proved |

There is no open barrier. The written proof uses bounds for factorials, the inequality of Azuma and Hoeffding and McDiarmid's inequality. The library proves the bounds for factorials and the form of McDiarmid's inequality that it needs, and it replaces the inequality of Azuma and Hoeffding by an exponential moment. `sources/lean-proof.md` lists the steps where the Lean proof takes another route than the written proof.

The antecedents are these. Section 10 of Mingchang Liu, *Counting Antimagic Labelings of Large Connected Graphs* (hexagon:2612.04283v2), poses the question about the rate that `path_rate` and `paths_minimize` answer. Theorem 1 of Jacob Oakwood, *The exponential growth rate of semi-queens on an ordinary board* (certxiv:2612.00063v1), has the same variational problem after a reflection of one coordinate, with the value `-γ`, and closing a path with the label `0` would give the upper bound in `path_rate` from it. Antecedents of the method are Lemma 5.1 of Jacob Oakwood, *The exponential growth rate of OEIS A322859* (certxiv:2612.00062v1), for the lower bound of a weighted count by a random greedy process, Michael Simkin, *The number of n-queens configurations* (arXiv:2107.13460), for the scheme of an entropy bound from above and a weighted random process from below, and Zur Luria, *New bounds on the number of n-queens configurations* (arXiv:1705.05225), for the entropy bound with a random order. No theorem of the library takes a result of these works as a hypothesis, and the library proves the bounds that it needs.
