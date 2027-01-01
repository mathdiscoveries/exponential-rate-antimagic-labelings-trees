# Search log

> This package omits the external script described here.

Claim: Paths asymptotically minimize the number of antimagic labelings among trees, on the exponential scale
Role: novelty.
Written with the external script (the literature-search skill).

## Restatements

### Restatement A (Variational combinatorics / doubly stochastic entropy & permutation diagonal-sum avoidance)
For a tree $T$ with $m \ge 2$ edges and degree counts $n_d$ ($\ell = n_1$, $b = \sum_{d\ge 3} n_d$), a uniform bijection $\pi : E(T) \to [m]$ induces vertex sums $s(v) = \sum_{e\ni v} \pi(e)$. On the path $P_{m+1}$, consecutive edge pairs $(\pi(e_i), \pi(e_{i+1}))$ form a directed path through $[m]$. Adjoining $0$ at both ends gives a cycle $\sigma$ on $\{0,\dots,m\}$ avoiding repeated diagonal sums $x + \sigma(x)$ (which include the two leaf sums), with exponential rate $\log(A(P_{m+1})/m!) = -\gamma m + o(m)$ governed by the entropy variational problem $\gamma = \inf_f \bigl(\int_{[0,1]^2} f \log f + \int_0^2 D(Tf(s))\,ds\bigr)$ over doubly stochastic densities $f$ on $[0,1]^2$ with $Tf \le 1$ a.e. (the same variational functional as ordinary-board semi-queens / diagonal-avoiding permutations). For general trees $T$ (with sparse forbidden sets $Z$ and shift sets $F_v$, $|Z| + |\{v: F_v \ne \{0\}\}| = o(m)$, and for fixed $B \ge 1$ and $C > 1$ with $0 \in F_v$, $|F_v| \le B$, and all nonzero shifts and all of $Z$ in $[m+1, Cm]$), $\log(N/m!) \ge -m G(T) - o(m)$ uniformly, where $G(T)$ combines the optimal degree-2 sum-density $t = Tf$ and independent uniform-sum densities $g_d$ ($d \ge 3$), giving $-\gamma m + \ell/20 + (\gamma-\kappa)b - o(m) \le \log(A(T)/m!) \le -\gamma m + C_0 \ell \log(em/\ell) + o(m)$ and equality $\log(A(T)/m!) = -\gamma m + o(m)$ iff $\ell = o(m)$.
*Search lead (uncertain translation):* doubly stochastic entropy variational limit for diagonal-avoiding permutations, semi-queens, rainbow matchings, or tree edge-sum hypergraph packings.
*Search record:* Google Scholar (`scholar`, query `doubly stochastic entropy variational semi-queens permutation diagonal distinct sums`: 0 results; broader query `semi-queens entropy variational growth rate`: 1 result, returning Jacob Oakwood's *The exponential growth rate of semi-queens on an ordinary board*, logged as C2). The searches recorded below found no earlier proof of the variational limit or of path minimality for antimagic labelings of trees.

### Restatement B (Probability theory / large deviations for distinct dependent Irwin–Hall sums on trees)
Let $(X_e)_{e \in E(T)}$ be a uniformly random permutation of $\{1,\dots,m\}$ assigned to the edges of a tree $T$ with $m$ edges. Each vertex $v$ of degree $d_v$ has sum $S_v = \sum_{e \ni v} X_e$, whose law, rescaled by $1/m$, is discrete, since the labels are sampled without replacement. For a fixed degree $d$ it converges, as $m \to \infty$, to the law with the Irwin–Hall density $g_d$. At the hub of a star the sum is deterministic. The probability $A(T)/m!$ that all $S_v$ are pairwise distinct (and more generally $N/m!$ with sparse shift sets $F_v$ and forbidden set $Z$) is a large-deviation non-collision probability for sums on a tree that are dependent through the random permutation, even at distant vertices. The claim asserts a uniform exponential-scale lower bound $\log(N/m!) \ge -m G(T) - o(m)$ with $0.4018 < \gamma \le 1/2$ and $\kappa < 0.395$, path minimality $\log(A(T)/m!) \ge -\gamma m - o(m)$ with equality iff $\ell = o(m)$, and for the subdivided-star family $B_{m,k}$ ($1 \le k \le m/10$) the asymptotic estimate $|\log(A(B_{m,k})/m!) + k \log 2| \le C_1 k^2/m$, showing that a degree-2 vertex can cost $\log 2 > \gamma$ due to leaf collisions.
*Search lead (uncertain translation):* large deviations / exponential non-collision rate for random edge-weight vertex sums on trees, birthday-type distinct-sum events, and Irwin–Hall sum-density functionals.
*Search record:* CORE (`core`, query `random edge labeling distinct vertex sums antimagic probability`: 10 results returned from 7,149,915 total, all concerning deterministic existence or variant antimagic labelings such as list-antimagic, total antimagic, and antimagic orientations). Liu (C1) already proves bounds of exponential order for paths. This search found no earlier determination of the exact exponent for paths together with the uniform comparison with all trees.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-27T19:13:40Z | arxiv |  |  | antimagic labeling trees counting | 0 | 0 | records/20261227T191340Z-arxiv-antimagic-labeling-trees-counting.json |
| 2026-12-27T19:13:44Z | hexagon |  |  | antimagic labeling trees | 0 | 0 | records/20261227T191344Z-hexagon-antimagic-labeling-trees.json |
| 2026-12-27T19:13:47Z | datacite |  |  | antimagic AND (trees OR path OR counting) | 73 | 10 | records/20261227T191347Z-datacite-antimagic-and-trees-or-path-or-counting.json |
| 2026-12-27T19:13:50Z | oeis |  |  | antimagic path | 0 | 0 | records/20261227T191350Z-oeis-antimagic-path.json |
| 2026-12-27T19:13:54Z | scholar |  | novelty | doubly stochastic entropy variational semi-queens permutation diagonal distinct sums |  | 0 | records/20261227T191353Z-scholar-doubly-stochastic-entropy-variational-se.json |
| 2026-12-27T19:13:58Z | core |  | novelty | random edge labeling distinct vertex sums antimagic probability | 7149915 | 10 | records/20261227T191358Z-core-random-edge-labeling-distinct-vertex-sum.json |
| 2026-12-27T19:14:52Z | arxiv |  |  | antimagic trees | 21 | 10 | records/20261227T191452Z-arxiv-antimagic-trees.json |
| 2026-12-27T19:14:54Z | arxiv |  |  | antimagic path | 18 | 10 | records/20261227T191454Z-arxiv-antimagic-path.json |
| 2026-12-27T19:15:00Z | arxiv |  |  | antimagic star | 10 | 10 | records/20261227T191500Z-arxiv-antimagic-star.json |
| 2026-12-27T19:15:07Z | arxiv |  |  | antimagic spider | 7 | 7 | records/20261227T191507Z-arxiv-antimagic-spider.json |
| 2026-12-27T19:15:20Z | hexagon |  |  | antimagic | 6 | 6 | records/20261227T191520Z-hexagon-antimagic.json |
| 2026-12-27T19:15:28Z | oeis |  |  | antimagic | 10+ | 10 | records/20261227T191528Z-oeis-antimagic.json |
| 2026-12-27T19:15:31Z | scholar |  | novelty | semi-queens entropy variational growth rate |  | 1 | records/20261227T191530Z-scholar-semi-queens-entropy-variational-growth-r.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | hexagon | https://hexagonmath.org/pdf/2612.04283v2 | Counting Antimagic Labelings of Large Connected Graphs — hexagon:2612.04283 | relative | Theorem 1 (p. 1): p(G) >= exp(-Cqn/m) and p(P_n) = exp(-Theta(n)); Section 1 (p. 1): star has p(K_{1,m}) = 1 and subdividing one edge gives p(B_{m,1}) ~ 1/2; Section 10 (p. 24) explicitly poses as open whether there is gamma > 0 with p(P_n) = exp(-gamma n + o(n)) and p(T) >= exp(-gamma n - o(n)) uniformly over n-vertex trees. |
| C2 | web | https://certxiv.org/pdf/certxiv:2612.00063v1.pdf | The exponential growth rate of semi-queens on an ordinary board — certxiv:2612.00063 | relative | Theorem 1 (p. 1): for permutations pi of 0..n-1 with distinct differences pi(i)-i (OEIS A099152), lim_{n->infty} n^{-1} log(a(n)/n!) = V where V = sup_g (-int_Q g log g - 1 - int_I (1-Tg) log(1-Tg)) and e^V in (0.6554531858683474091393226091, 0.6554531858683474091393226093); treats semi-queens on a board only, not antimagic labelings of graphs, paths, or trees. |
| C3 | web | https://certxiv.org/pdf/certxiv:2612.00062v1.pdf | The exponential growth rate of OEIS A322859 — certxiv:2612.00062 | relative | Theorem 1.1 (p. 1) and Lemma 5.1 (p. 9): determines lim_{n->infty} n^{-1} log(a(n)/n!) = V for permutations p with distinct 2p(i)-i (OEIS A322859) and proves a weighted-board counting lemma; does not treat antimagic labelings of trees or paths. |
| C4 | arxiv | arXiv:2107.13460 | The number of n-queens configurations — Simkin, arXiv:2107.13460 | relative | Theorem 1.1 (p. 1): lim_{n->infty} Q(n)^{1/n}/n = e^{-alpha} with 1.94 < alpha < 1.9449 via queenon entropy optimization; counts n-queens configurations on an n x n board, not antimagic edge labelings of trees. |
| C5 | arxiv | arXiv:1705.05225 | New bounds on the number of n-queens configurations — Luria, arXiv:1705.05225 | relative | Theorem 1.2 & Theorem 1.4 (p. 2) and Theorem 3.1 (p. 5): entropy upper bounds for toroidal and classical n-queens configurations and regular-hypergraph perfect matchings; does not study antimagic edge labelings of trees. |
| C6 | arxiv | arXiv:1510.05987 | Additive triples of bijections, or the toroidal semiqueens problem — Eberhard, Manners and Mrazovic, arXiv:1510.05987 | relative | Theorem 1.2 (p. 2) & Theorem 1.3 (p. 3): for odd n, s_n = (e^{-1/2} + o(1)) n!^3 / n^{n-1} for additive triples of bijections into Z/nZ (toroidal semi-queens); modular sums on a torus rather than integer vertex sums on trees. |
| C7 | arxiv | arXiv:2109.08083 | The n-queens problem — Bowtell and Keevash, arXiv:2109.08083 | relative | Theorem 1.2 & Theorem 1.3 (p. 3): T(n) = ((1+o(1))n/e^3)^n for n = 1,5 mod 6 and Q(n) >= ((1+o(1))n/e^3)^n for toroidal and classical n-queens; does not address antimagic labelings of trees. |
| C8 | arxiv | arXiv:2612.27761 | Proof of the Antimagic Labeling Conjecture for Graphs and Digraphs of Large Order — Gao and Shan, arXiv:2612.27761 | relative | Theorem 1.4 (p. 3): Every connected graph and every connected digraph of order at least 10^{795} is antimagic; proves deterministic existence only, not counting or exponential asymptotics for A(T). |
| C9 | arxiv | arXiv:2112.13582 | On k-Shifted Antimagic Spider Forests — Chang, Li, Liu and Pan, arXiv:2112.13582 | relative | Theorems 1-3 (p. 3): existence of k-shifted antimagic labelings for spider forests without 1-legs or with leg lengths 1 or even; proves existence only, not enumeration or exponential rates of A(T). |
| C10 | web | https://api.zbmath.org/v1/document/6537750 | Spiders are antimagic — J.-L. Shang, Spiders are antimagic, Ars Combin. 118 (2015), 367–372 | relative | zbMATH author summary (Zbl 1349.05303, https://api.zbmath.org/v1/document/6537750): A spider is a connected graph of which one and only one vertex has degree exceeding 2. This paper shows that all spiders are antimagic. |
| C11 | arxiv | arXiv:2405.05375 | Antimagic and product antimagic graphs with pendant edges — Mora and Tey, arXiv:2405.05375 | relative | Abstract (p. 1) & Theorem 3.1 (p. 6): connected graphs of size m >= 3 where every vertex of degree >= 3 is a support vertex are arithmetic antimagic; Proposition 2.8 (p. 5): connected graphs of size m >= 3 where every nonleaf vertex is a support vertex are universal antimagic (existence constructions only, no enumeration of A(T)). |
| C12 | arxiv | arXiv:1511.04154 | Partially Magic Labelings and the Antimagic Graph Conjecture — Beck and Farahmand, arXiv:1511.04154 | relative | Theorem 2 & Theorem 3 (p. 2): for a fixed graph G, the number A_G(k) of weakly antimagic k-labelings (allowing repeated labels) is a quasi-polynomial in k of period at most 2 (polynomial for bipartite G); does not treat bijective [m]-labelings as m -> infty. |
| C13 | arxiv | arXiv:math/0309330 | Inside-out polytopes — Beck and Zaslavsky, Inside-out polytopes, arXiv:math/0309330 | relative | Theorem 7.1 (p. 17) & Example 7.5 (pp. 17-18): for a fixed graph in which no two vertices have the same set of edges, the strong antimagic enumerator A^{*o}(t) is a monic quasipolynomial in the label bound t satisfying Ehrhart reciprocity; does not give uniform m -> infty asymptotics at t = m+1. |

## Unavailable

## Not searched

- Paywalled print monographs, non-English journals, and unindexed conference proceedings or seminar notes (e.g., full text of *Ars Combinatoria* vol. 118 for Shang 2015, which was audited via its zbMATH author summary at `https://api.zbmath.org/v1/document/6537750`).
- Private or unindexed preprints not yet mirrored on arXiv, Hexagon, certXiv, DataCite/Zenodo, CORE, OEIS, or Google Scholar.
