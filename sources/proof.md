# Proof: the exponential rate of antimagic labelings of trees

## 0. Statement and conventions

**Definitions.** A tree T is finite and simple, with m ≥ 2 edges. For a bijection E(T)→[m]={1,…,m}, s(v) is the sum of the labels at v. The number of bijections with pairwise distinct s(v) is A(T). A leaf has degree 1, a *nonleaf* has degree at least 2, and an edge at a leaf is *pendant*. n_d counts the vertices of degree d, ℓ=n_1, b=Σ_{d≥3}n_d. P_n is the path on n vertices. Logarithms are natural, log 0=−∞ for counts, 0 log 0=0.

D(u)=u+(1−u)log(1−u) on [0,1]. So D(0)=0, D(1)=1, D'(u)=−log(1−u)≥0 for 0≤u<1, with the right derivative at u=0, and D is continuous on [0,1], also at u=1, since (1−u)log(1−u)→0 as u→1. As D' is nonnegative and increasing on [0,1), D is increasing and convex on [0,1], and

    D(u) = Σ_{j≥2} u^j/(j(j−1)).                                       (0.1)

For a density f on [0,1]², extended by zero, Tf(s)=∫f(x,s−x)dx. γ is the infimum of

    Φ(f) = ∫f log f + ∫_0^2 D(Tf(s))ds                                 (0.2)

over densities f with both marginals uniform and Tf≤1 almost everywhere. For a minimizer f invariant under (x,y)→(y,x) and (x,y)→(1−x,1−y), put t=Tf and I=∫f log f. g_d is the density of a sum of d independent uniform [0,1] variables, κ=∫_0^3D(g_3).

**Theorem.** 0.4018<γ≤1/2 and κ<0.395, and:

**(A)** Fix a positive integer B and a real C>1. For every v let F_v be a set of at most B integers with 0∈F_v⊆{0}∪[m+1,Cm], and let Z⊆[m+1,Cm] be a set of integers, with |Z|+|{v:F_v≠{0}}|=o(m). Let N be the number of bijections E(T)→[m] for which all indexed sums s(v)+a (v∈V(T), a∈F_v) are distinct and avoid Z. Then, uniformly, log(N/m!) ≥ −m·G(T)−o(m), where λ=ℓ/m, w=(n_2t+Σ_{d≥3}n_dg_d)/m and

    G(T) = (n_2/m)I + ∫_0^1[D(min(1,λ+w))−D(λ)]ds + ∫_1^∞D(w)ds.

Consequently log(N/m!) ≥ −γm+ℓ/20+(γ−κ)b−o(m).

**(B)** There is an absolute constant C_0 with, uniformly over trees with m edges, −γm+ℓ/20+(γ−κ)b−o(m) ≤ log(A(T)/m!) ≤ −γm+C_0ℓlog(em/ℓ)+o(m). Hence log(A(P_{m+1})/m!)=−γm+o(m), every tree satisfies log(A(T)/m!)≥−γm−o(m), and along a sequence of trees log(A(T)/m!)=−γm+o(m) if and only if ℓ=o(m).

**(C)** Let B_{m,k} be the tree with m edges formed by a hub, m−2k leaves adjacent to the hub, and k legs of length two at the hub. There are absolute m_0, C_1 with |log(A(B_{m,k})/m!)+k log 2| ≤ C_1k²/m for m≥m_0, 1≤k≤m/10. Since γ≤1/2<log 2, no bound log(A(T)/m!)≥−γn_2−κb−o(m) holds uniformly over trees.

**Meaning of o(m).** The symbol is asymptotic for m→∞. A quantity X(T) attached to the members T of a family of trees, possibly with further data, is o(m) if for every ε>0 there is M such that |X(T)|≤εm for all members with m≥M edges. For the family of all trees this is a bound uniform over trees with m edges. For a sequence of trees it is a condition on its members with many edges. The equivalence in (B) is proved in Section 11 for every sequence of trees, whether or not m→∞ along it.

**What "uniformly" means in (A) and how it is proved.** Let B, C and a sequence ε_m→0 be given, and allow all data with |Z|+|{v:F_v≠{0}}|≤ε_m m. If the first bound of (A) failed uniformly, there would be ε>0 and data (T_m,F,Z), for infinitely many m, with log(N/m!)<−mG(T_m)−εm. It therefore suffices to show that every such sequence of data has a subsequence along which log(N/m!)≥−mG(T_m)−o(m). We pass to subsequences freely, and first to one with λ→λ_⋆∈[0,1]. Sections 4–8 treat λ_⋆<1, Section 9 treats λ_⋆=1.

**Elementary facts used throughout.** n log n−n ≤ log n! ≤ n log n−n+O(log(n+1)). binom(n,j)≤(en/j)^j; hence the number of subsets of size at most a=o(m) of a set of size O(m) is exp(o(m)). Azuma–Hoeffding: a martingale with n increments bounded by d satisfies P(|X_n−X_0|≥u)≤2exp(−u²/(2nd²)). Its corollary (McDiarmid): if X depends on n independent inputs and changing one input changes X by at most d, then P(|X−EX|≥u)≤2exp(−u²/(2nd²)).

---

## 1. Spiders: part (C)

Let m≥100, 1≤k≤m/10, and choose the labeling of B_{m,k} uniformly. Let y_i be the inner label (at the hub) and x_i the outer label of leg i. The leaf labels are exactly the labels other than y_1,…,y_k. The hub sum is at least m(m+1)/2−km ≥ 0.4m²>2m, so it differs from every other vertex sum. Hence the labeling is antimagic if and only if the sums x_i+y_i are distinct and each of them exceeds m or belongs to {y_1,…,y_k}.

**Upper bound.** Choose y_1,…,y_k first and then x_1,…,x_k one at a time. If x_i+y_i>m, then x_i is one of y_i values; if x_i+y_i=y_j, there are at most k values. At each step there are at least m−2k available labels. So, with (m)_k=m(m−1)…(m−k+1),

    A/m! ≤ (1/(m)_k) Σ_{y_1,…,y_k distinct} ∏(y_i+k)/(m−2k)
         ≤ [m^k/(m)_k]·[((m+1)/2+k)/(m−2k)]^k,

where the last step drops distinctness. Use −log(1−x)≤x/(1−x) and log(1+x)≤x. The first factor contributes at most Σ_{i<k} i/(m−i) ≤ k(k−1)/(2(m−k)) ≤ (5/9)k²/m to the logarithm. The second, multiplied by 2^k, contributes at most k[(1+2k)/m+2k/(m−2k)] ≤ 3k²/m+(5/2)k²/m. The total is at most 7k²/m.

**Lower bound.** It is enough that all sums x_i+y_i are distinct and exceed m. Choose the pairs (x_i,y_i) successively. Suppose r<k legs have been labeled, so n'=m−2r labels ρ_1<…<ρ_{n'} remain. As ρ_i≥i, the number of ordered pairs (x,y) of remaining labels (x=y allowed) with x+y>m is at least the number of (i,j)∈[n']² with i+j>m, which is Σ_{i=2r+1}^{m−2r}(i−2r)=(m−4r)(m−4r+1)/2. Remove at most m pairs with x=y, and at most rm pairs whose sum equals one of the r earlier sums. There are at most m² ordered pairs in total, so the conditional success probability p_r satisfies

    p_r ≥ (1−4r/m)²/2−(r+1)/m.

Since r/m≤1/10 and m≥100, p_r≥0.18−0.1−0.01=0.07. Also p_r≥1/2−(5r+1)/m. If 2p_r≥1, then log(2p_r)≥0. Otherwise 2p_r∈[0.14,1], and the mean value theorem gives log(2p_r) ≥ −(1−2p_r)/0.14 ≥ −(10r+2)/(0.14m). Multiplying the conditional probabilities and using Σ_{r<k}(10r+2)=5k²−3k,

    log(A/m!)+k log 2 ≥ −(5k²)/(0.14m) ≥ −40k²/m.

This proves the estimate with C_1=40 and m_0=100.

**Consequence.** Section 2 shows γ≤1/2, and log 2>1/2. Fix 0<ε<min(1/10,(log 2−1/2)/80) and k=⌊εm⌋. For large m the hub has degree m−k≥3, so n_2=k and b=1, and

    log(A/m!)+γn_2+κb ≤ −k(log 2−γ−40k/m)+κ ≤ −k(log 2−1/2)/2+κ,

which is at most a negative constant times m for large m. So no bound log(A(T)/m!)≥−γn_2−κb−o(m) holds uniformly. This proves (C). ∎

---

## 2. The variational problem

**Lemma 2.1 (weak duality).** For bounded measurable u on [0,1] and v on [0,2] put

    J(u,v)=3+2∫u+∫v−∫_0^2e^{v}−∬e^{u(x)+u(y)+v(x+y)}dxdy.

Then Φ(F)≥J(u,v) for every F admissible in (0.2). Equality holds if F(x,y)=e^{u(x)+u(y)+v(x+y)} and 1−TF=e^v almost everywhere.

*Proof.* Put H=1−TF≥0 on [0,2]. As ∫TF=1, ∫H=1. Since D(TF)=TF+H log H, Φ(F)=1+∫F log F+∫H log H. For r≥0 and real X, r log r≥rX+r−e^X, with equality at r=e^X. Apply this to F with X=L(x,y)=u(x)+u(y)+v(x+y), and to H with X=v. The linear terms are ∬FL+∫Hv=2∫u+∫(TF+H)v=2∫u+∫v, by the uniform marginals. The masses contribute 1+1. ∎

**Lemma 2.2 (attainment).** The infimum γ is attained, by a density unique up to null sets. It has the form

    f(x,y)=a(x)a(y)h(x+y),   h=1−Tf,                                   (2.1)

with a continuous and positive on [0,1] and h continuous and positive on [0,2]. Consequently f is continuous and bounded between positive constants on [0,1]², max t<1, f is invariant under both symmetries, t(s)=t(2−s), and

    γ = 1+2∫_0^1 log a+∫_0^2 log h.                                    (2.2)

*Proof.* *Step 1: a maximizer under a box constraint.* Let M≥1 and restrict to |u|≤M. For a=e^u, extended by zero, put C_a(s)=∫a(x)a(s−x)dx∈[0,e^{2M}]. For given u, J is maximized pointwise in v by

    e^{v}=1/(1+C_a),                                                    (2.3)

whose v lies in [−log(1+e^{2M}),0]. So we may restrict v to this box. J is concave, because the exponents are linear in (u,v). On the product of the two boxes J is continuous for the L² norm. Its superlevel sets there are convex and norm closed, hence weakly closed, and the product of boxes is convex, bounded and closed, hence weakly compact. So a maximizer (u,v)=(u_M,v_M) exists, and it satisfies (2.3).

*Step 2: bounds independent of M.* Let F_0=1+(2x−1)(2y−1)/2. It has uniform marginals and values in [1/2,3/2]. For 0≤s≤1 direct integration gives TF_0(s)=s+(s−2s²+2s³/3)/2, whose derivative is (s−1)²+1/2>0 and whose value at 1 is 5/6. F_0 is invariant under (x,y)→(1−x,1−y), so TF_0≤5/6 on [0,2], and H_0=1−TF_0∈[1/6,1]. With L as before, 2∫u+∫v=∬F_0L+∫H_0v, so

    0=J(0,0)≤J(u,v)=3+∬(F_0L−e^L)+∫(H_0v−e^v).

There is an absolute constant c with rX−e^X≤c−|X|/6 for all real X and r∈[1/6,3/2] (for X≤0 because r≥1/6; for X≥0 because (5/3)X−e^X is bounded above). Hence ∬|L|+∫|v| is bounded by an absolute constant. As ∬|v(x+y)|=∫|v|g_2≤∫|v|, also ∬|u(x)+u(y)| is bounded. Integrating in y first, ∫_0^1|u(x)+∫u|dx is bounded; and |2∫u| is bounded; so ∫|u| is bounded. Let c_0>0 be an absolute constant with exp(−∫|u|−∫|v|)≥c_0, c_0≤1.

*Step 3: the constraint is inactive.* Put a=e^u, h=e^v≤1 and q(x)=∫_0^1a(y)h(x+y)dy. By Jensen, q≥exp(∫(u(y)+v(x+y))dy)≥c_0. The directional derivative of J in u in direction φ is 2∫φ(x)(1−a(x)q(x))dx. On {u>−M} directions φ≤0 are admissible (test on subsets of {u≥−M+1/j}, then let j→∞), so aq≤1 there and a≤1/c_0. On {u=−M}, a≤1. Hence a≤1/c_0 almost everywhere, and for M>log(1/c_0) the set {u=M} is null. Now directions φ≥0 are admissible on {u<M}, so aq≥1 almost everywhere. As q≤∫a≤1/c_0, a≥c_0. So for M>log(1/c_0) the lower constraint is inactive too, and aq=1 almost everywhere.

*Step 4: conclusion.* Fix such an M and define f by the first formula in (2.1). Then ∫f(x,y)dy=a(x)q(x)=1 for almost every x, f is symmetric, and Tf=hC_a=C_a/(1+C_a)=1−h<1 by (2.3). So f is admissible and gives equality in Lemma 2.1, whence f is a minimizer and γ=J(u,v). Since ∬e^L=1 and ∫e^v=∫(1−Tf)=1, J(u,v)=1+2∫u+∫v, which is (2.2). The admissible set is convex, F↦∫D(TF) is convex, and r log r is strictly convex, so the minimizer is unique up to null sets. Its reflection is also a minimizer, which gives the second symmetry and t(s)=t(2−s).

C_a is the convolution of two bounded compactly supported functions, so it is continuous. Hence h=1/(1+C_a) is continuous and positive on [0,2]. Then q is continuous and positive, and a=1/q almost everywhere; we take this continuous version of a, which changes neither C_a nor h. Finally max t=1−min h<1. ∎

These versions of a, h, f, t are used from now on.

**Lemma 2.3 (constants).** (i) 0.4018<γ≤1/2. (ii) For every d≥3, 0≤g_d≤3/4 and ∫D(g_d)≤κ. (iii) κ<0.395. (iv) I≥0. In particular γ>κ.

*Proof.* (i) The uniform density has Tf=g_2, with g_2(s)=s on [0,1], symmetric about 1. Its value in (0.2) is 2∫_0^1D(u)du=2(1/2−1/4)=1/2. For the lower bound take u=(log 3)/2 and v=−log(1+3g_2) in Lemma 2.1. Then ∫e^v+∬e^L=∫e^v(1+3g_2)=2 and

    J = 1+log 3−2∫_0^1log(1+3s)ds = 3+log 3−(8/3)log 4 > 0.4018.

(ii) and (iii): g_3 equals s²/2 on [0,1], 3/4−(s−3/2)² on [1,2], and is symmetric about 3/2. So max g_3=3/4 and ∫g_3²=11/20. For d≥3, g_{d+1}(s)=∫_0^1g_d(s−x)dx is an average of translates of g_d, so its maximum does not increase, and ∫D(g_{d+1})≤∫D(g_d) by Jensen. By (0.1) D(u)/u² is increasing, so κ≤(11/20)·D(3/4)/(3/4)²<0.395. (iv) is Jensen's inequality for r log r, as ∫f=1. The decimal inequalities are verified with rational enclosures of the logarithms in `verify.py`. ∎

---

## 3. A random greedy matching lemma

**Setting.** There are R *rows*, with c_1m≤R≤c_2m for positive constants, and O(m) further objects called *resources*. Rows and resources together are called *vertices* in this section. An *option* e consists of exactly one row and a set of resources, r_e vertices in total, with r_e bounded. Different options may have the same vertex set. Options have weights b_e>0 such that

* (H1) for each vertex v, Σ_{e∋v}b_e=1+O(m^{−1/5});
* (H2) for any two distinct vertices v,v', Σ_{e∋v,v'}b_e=O(1/m).

Implied constants in this section depend only on the constants in these hypotheses. P denotes a quantity bounded by a constant times a constant power of log m, not always the same.

**Process.** At step i=0,1,…, put p_i=1−i/R. An option is *live* if it is disjoint from all options chosen before. Choose a live option e_i with probability w_i(e)/W_i, where w_i(e)=b_ep_i^{1−r_e} and W_i=Σ_{e live}w_i(e). Let L=R−⌈R/log²m⌉. For i≤L, p_i≥1/log²m, so p_i^{−1} and all p_i^{−r_e} are ≤P.

**Lemma 3.1.** Let 𝒯 be a family of at most m^{O(1)} real functions ψ on options, bounded by a common constant, fixed in advance.

(a) With probability 1−o(1) the process makes L steps, and simultaneously for all i<L, j≤L, ψ∈𝒯

    W_i=(1+O(m^{−1/10}))Rp_i,                                           (3.1)
    Σ_{i<j}ψ(e_i)=(j/R)Σ_eb_eψ(e)+O(m^{1−1/20}).                        (3.2)

Call this event, together with the bound Δ≤m^{−1/10} from the proof, the *good run* event.

(b) For an option e, the probability that the run is good and e is chosen at a step i<R/2 is at most (1+o(1))b_e/2. For two disjoint options e,e' the probability that the run is good and both are chosen at steps i<R/2 is at most (1+o(1))b_eb_{e'}/4. The o(1) is uniform in e,e'.

*Proof.* For a live vertex v let D_v(i)=Σ_{e∋v live}w_i(e). When v is covered, freeze D_v at its last value. Let Δ_i=max_v|D_v(i)−1|. Stop the process at the first i with Δ_i>m^{−1/10}, or at L. All statements below are for steps before stopping. Exactly Rp_i=R−i rows are live and each option has one row, so W_i is the sum of D_v(i) over live rows, and W_i=Rp_i(1+O(Δ_i)). In particular W_i>0.

*Hitting probabilities.* Let S be a set of at most 2max r_e live vertices, |S|=h. The sum of D_v/W_i over v∈S exceeds the probability that e_i meets S by at most W_i^{−1} times the sum over pairs in S of their current common weight, which by (H2) is ≤P/m². So

    P(e_i∩S≠∅ | past)=h/(Rp_i)+O(Δ_i/(Rp_i)+P/m²).                      (3.3)

By (H2) again, the same formula holds for the event that e_i meets S but does not contain a given further live vertex v∉S.

*Drift of D_v.* Let v be live at step i. If v∉e_i, an option e∋v survives if and only if e_i misses e∖{v}, and then its weight is multiplied by (p_{i+1}/p_i)^{1−r_e}=1+(r_e−1)/(Rp_i)+O(P/m²). If v∈e_i, D_v is frozen. Hence

    E[D_v(i+1)−D_v(i) | past]
      = Σ_{e∋v live}w_i(e)[(r_e−1)/(Rp_i)−P(e_i∩(e∖v)≠∅, v∉e_i)+O(P/m²)],

where replacing the multiplier by its value also on the event v∈e_i, of probability O(1/(Rp_i)), is absorbed in O(P/m²). By (3.3) with h=r_e−1 the first order terms cancel, so the drift is at most C'Δ_i/(Rp_i)+P/m² in absolute value, with C' constant. Each change satisfies |D_v(i+1)−D_v(i)|≤P/m, by (H2) and the size of the multiplier.

*Concentration.* Subtract the drift and apply Azuma–Hoeffding with at most R increments bounded by P/m and deviation m^{−1/3}. The failure probability is at most 2exp(−m^{1/3}/P). A union bound over all vertices and times shows that, except with probability o(1), for all j up to and including the stopping time

    Δ_j ≤ O(m^{−1/5})+Σ_{i<j}C'Δ_i/(Rp_i).

Since Σ_{i<j}1/(Rp_i)≤log(1/p_L)+O(1), iteration gives Δ_j≤O(m^{−1/5})∏_{i<L}(1+C'/(Rp_i))≤Pm^{−1/5}<m^{−1/10} for large m. So the process is not stopped before L, and (3.1) holds.

*Tests.* For ψ∈𝒯 let Q_i=(Rp_i)^{−1}Σ_{e live}w_i(e)ψ(e), so Q_0=R^{−1}Σb_eψ(e). It is bounded. A step removes options of total weight O(1), so |Q_{i+1}−Q_i|≤P/m. The factor multiplying b_eψ(e)/R is p_i^{−r_e}, and its change (p_{i+1}/p_i)^{−r_e}=1+r_e/(Rp_i)+O(P/m²) cancels against (3.3) with S=e, h=r_e. So the drift of Q is O(Δ_i/(Rp_i))+P/m², and as before Q_i=Q_0+O(Pm^{−1/10}) for all i≤L and ψ∈𝒯, except with probability o(1). The conditional mean of ψ(e_i) is Q_iRp_i/W_i=Q_0+O(Pm^{−1/10}). Azuma–Hoeffding for the bounded centered variables ψ(e_i), with deviation m^{2/3}, gives (3.2).

*(b).* Follow only runs with Δ≤m^{−1/10}. By (3.3), given any past up to step i in which a bounded set S of h vertices is live, the probability that S is still live at step j≤⌈R/2⌉ and the run has not been discarded is at most

    ∏_{i≤s<j}(1−h/(Rp_s)+O(m^{−11/10}))≤(1+o(1))(p_j/p_i)^h.

A live option e is chosen at step i with conditional probability at most (1+o(1))b_ep_i^{−r_e}/R. So e is chosen at step i with probability at most (1+o(1))p_i^{r_e}·b_ep_i^{−r_e}/R=(1+o(1))b_e/R. For e at step i and e' at step j>i, keep S=e∪e' live up to i, then S=e' from i+1 to j. The product is at most (1+o(1))p_i^{r_e+r_{e'}}·(b_ep_i^{−r_e}/R)·(p_j/p_{i+1})^{r_{e'}}·(b_{e'}p_j^{−r_{e'}}/R)=(1+o(1))b_eb_{e'}/R². Sum over i<R/2, respectively over i<j<R/2 and both orders. ∎

---

## 4. The case λ_⋆<1: pieces and reserved sums

In Sections 4–8 let λ_⋆<1. Throughout, B, C and the subsequence are fixed. The parameters J (grid), ξ (reserve density) and K (piece size) are fixed while m→∞ along the subsequence; afterwards K→∞ with J, ξ fixed; finally ξ→0 and J→∞. Implied constants and o(·) may depend on all of J, ξ, K, unless a constant is said to be *K-free*, which means that it does not depend on K (it may depend on J, ξ, B, C and the subsequence). By a diagonal argument we may assume that n_d/m and, for every d, the proportion of edges joining two nonleaves of degree at most d converge.

**Grid density.** Divide [0,1] into J equal cells ((a−1)/J,a/J], putting 0 in the first one. Let F be the function that on each product cell is constant and equal to the average of f. Then F is symmetric with uniform marginals. Let t_F=TF and I_F=∫F log F. As f is uniformly continuous and bounded below, F→f uniformly, t_F→t uniformly and I_F→I as J→∞. t_F is continuous, and linear between multiples of 1/J. By Lemma 2.2 there are constants 0<L_0≤1≤L_1 and ρ<1 with, for all J≥J_0,

    L_0≤F≤L_1,   max(max t, max t_F, 3/4)≤ρ.                            (4.1)

Fix ξ>0 with ξ<(1−ρ)/2.

**Pieces.** Let K≥3. Root T at a leaf and keep a current tree, at first T. While some vertex of the current tree has at least K edges below it, take a deepest such vertex v, *omit* v, and detach the branches at its children, each together with the edge from v to that child. The edge from v to its parent, if any, stays in the current tree. Each detached branch is a *piece*. It has at most K edges, because a child of v has fewer than K edges below it. When no such vertex is left, the current tree has fewer than K edges; if it has an edge it is the last piece. Every step detaches at least K edges, so at most m/K vertices are omitted. If the root is omitted it is a leaf of T; only omitted nonleaves matter below. A nonleaf that is not omitted is called *retained*. The pieces partition E(T), and all edges at a retained nonleaf are in one piece. So retained nonleaves have degree at most K, and there are at least m/K pieces.

Let n'_d be the number of retained nonleaves of degree d≥2, n'=Σ_{d≥2}n'_d, and

    w'=(n'_2t_F+Σ_{3≤d≤K}n'_dg_d)/m.                                    (4.2)

w' is supported on [0,K], ∫w'=n'/m, and w'≤ρn'/m≤ρ(1−λ+1/m) by (4.1), as there are m+1−ℓ nonleaves.

**Piece densities.** For a piece P with j edges let Φ_P be the function on [0,1]^{E(P)} equal to the product of F(x_e,x_{e'}) over the retained degree-two vertices of P, where e,e' are the two edges at that vertex. Linking e to e' for each such vertex joins the edges of P into disjoint *chains* (there are no cycles, as P is a tree). Integrating from the end of a chain and using that F has uniform marginals shows: Φ_P is a probability density; under it each coordinate is uniform; different chains are independent; two consecutive coordinates of a chain have joint density F. The edges at a retained vertex of degree d≥3 are in different chains, since otherwise P would contain a cycle. So the sum of their coordinates has density g_d, and at a degree-two vertex the sum has density t_F.

*Marginal bound.* Any r coordinates have a joint density at most L_1^r under Φ_P. Indeed the coordinates between two chosen ones on a chain integrate to an iterated kernel, which is at most L_1 because ∫F(x,y)G(y,z)dy≤L_1∫G(y,z)dy=L_1 when G has uniform marginals; coordinates outside integrate to 1.

**Label types and reserved sums.** If λ_⋆>0 (*two types*) let A be a uniformly random ℓ-subset of [m]; the pendant edges will receive exactly the labels in A. Put π_e=λ for pendant edges and π_e=1−λ for the others. If λ_⋆=0 (*one type*) let A=∅ and π_e=1 for all e. Put

    c(s)=1−|A|/m for 0≤s≤1,   c(s)=1 for s>1.

For large m, c≥c_⋆ with a K-free c_⋆>0. Mark each integer in [Km] independently with probability ξ. Let H be the set of marked integers not in A, and U=[Km]∖(A∪H), and u(s)=(1−ξ)c(s). By (4.2), for large m

    w'/u ≤ max{ρ(1−λ+1/m)/((1−ξ)c), ρ(1−λ+1/m)/(1−ξ)} ≤ ρ_1<1          (4.3)

with ρ_1 K-free, because ρ<1−ξ. An integer is *safe* if it lies in H or exceeds Km. Elements of U and of A are not safe.

---

## 5. Options, weights and donor candidates

**Options.** There is one row for each piece. The resources are the labels in [m] and the elements of U; the label k and the sum k are different resources. An option e at the piece P assigns distinct labels x_i to the j edges of P such that pendant edges get labels in A and other edges labels outside A (two types; no condition for one type), and such that the sums S_v at the retained nonleaves v of P are distinct and all lie in U. Its resources are these labels and these sums. Its weight is

    b_e=m^{−j}Φ_P(x/m)∏_{i∈E(P)}π_i^{−1}∏_{v}u(S_v/m)^{−1},             (5.1)

v running over the retained nonleaves of P. As j≤K, b_e lies between positive constants times m^{−j}.

**Linear forms.** The labels x_i (i∈E(P)) and the sums S_v (v a retained nonleaf of P) are nonzero 0/1 linear forms in the coordinates. S_v has at least two terms, and two vertices share at most one edge, so these forms are different, and any two of them are linearly independent. Prescribing the values of h independent forms leaves at most m^{j−h} tuples in [m]^j, since the other coordinates determine those of an invertible h×h minor. A *coincidence* is an equality of the values of two different forms. So

* (5.2) coincidences occur for O(m^{j−1}) tuples; among the tuples where one given form has a given positive value k, they occur for O(m^{j−2}): the difference of two forms is either independent of the given form, or a nonzero multiple of it, which does not vanish.

**Pair bound.** (H2) holds always. Two resources in options at P prescribe two independent forms, or are incompatible. So their common weight is O(m)·O(m^{j−2})·O(m^{−j})=O(1/m), summed over at most m pieces. A row and a resource prescribe one form in one piece, which gives O(m^{j−1}m^{−j}). Two rows are never together.

**Lemma 5.1.** With probability 1−o(1) over (A,H):

* (E1) every row has degree 1+O(m^{−1/5}), and so has every label in [m];
* (E2) for k∈U the total weight d_k of the options using the sum k is w'(k/m)/u(k/m)+O(m^{−1/5});
* (E3) for every piece P, Σ_{e at P}b_e log Φ_P=n_2(P)I_F+O(m^{−1/5}), and Σ_{e at P}b_eΣ_v log u(S_v/m) equals Σ_v∫g_{(v)} log u up to O(m^{−1/5}), where n_2(P) counts retained degree-two vertices of P, and g_{(v)} is t_F or g_{deg v};
* (E4) for φ=1 and φ=(1−w'/u)log(1−w'/u), m^{−1}Σ_{k∈U}φ(k/m)=∫_0^Kφu ds+o(1).

*Proof.* First let A consist of independent bits of mean λ (if there are two types), keeping c, u, π at their stated values. This *independent model* has O(Km) independent inputs, one for each integer: its membership in A (for integers ≤m) and its mark. Conditioned on |A|=ℓ it gives the actual distribution. As ℓ is a mode of the binomial distribution with mean ℓ, P(|A|=ℓ)≥1/(m+1), so probabilities increase by at most a factor m+1.

*Expectations.* In a tuple without coincidences all labels and sums are different integers. So the events "x_i has the right type" and "S_v∈U" are independent, with probabilities π_i and u(S_v/m), which cancel the factors in (5.1). By (5.2) tuples with coincidences contribute O(1/m) to a row statistic. So the expected row degree is m^{−j}Σ_{x∈[m]^j}Φ_P(x/m)+O(1/m)=1+O(1/m), because Φ_P is constant on cells and each cell contains m/J+O(1) points i/m. In the same way the expectations in (E3) are ∫Φ_P log Φ_P=n_2(P)∫F log F and Σ_v∫g_{(v)}log u, up to O(1/m).

For a label k, condition on the inputs at the integer k. The compatible coordinates are the edges of the type of k; there are mπ of them, each in one piece. Each contributes m^{−1}π^{−1}(1+O(1/m)) by its uniform marginal and (5.2). The total is 1+O(1/m).

For k∈U condition on the inputs at k. Each retained nonleaf v contributes the sum over tuples with S_v=k. Solve for one coordinate at v; the j−1 others are free, at least one of them is at v, and Φ_P becomes a function of these that is constant on cells except across finitely many hyperplanes with fixed normals. Such a hyperplane meets O(m^{j−2}) mesh cubes. Hence the contribution is m^{−1}g_{(v)}(k/m)/u(k/m)+O(m^{−2}). Summation gives w'(k/m)/u(k/m)+O(1/m).

(E4): w' is, on each of finitely many intervals fixed for given K and J, a polynomial with uniformly bounded coefficients, and by (4.3) 1−w'/u is bounded below. So φ is Lipschitz with a uniform constant on each interval. As P(k∈U)=u(k/m), Riemann sums give the expectations.

*Concentration.* Changing the input at one integer affects only options in which some form has this value. So it changes a row statistic by O(m^{j−1}m^{−j})=O(1/m). For the degree of a resource, the inputs at its own integer are held fixed, and any other integer prescribes a second form, so the change is O(1/m) after summation over the pieces. The averages in (E4) also change by O(1/m). McDiarmid's inequality with O(m) inputs and deviation m^{−1/5} gives failure probabilities exp(−Ω(m^{3/5})), which beat the factor m+1 and the O(m) statistics. ∎

**Donor candidates.** Call an edge type I for d if it joins two nonleaves of degree at most d.

*Claim.* Either for some fixed d a positive limiting proportion of all edges is of type I for d; or λ_⋆>0, only o(m) nonleaves have no leaf neighbor, and for some fixed d there are Ω(m) nonleaves of degree at most d with a leaf neighbor.

*Proof.* Suppose the first alternative fails. For given d there are at most 2m/d vertices of degree more than d (*high* vertices). A nonleaf of degree at most d without a leaf neighbor either has a neighbor that is a nonleaf of degree at most d, or has at least two high neighbors. There are o(m) of the first kind. The number x of the second kind satisfies x<2m/d, because the 2x or more edges between these x vertices and the at most 2m/d high ones form a forest. So at most 4m/d+o(m) nonleaves have no leaf neighbor, for every d; that is, o(m). As m+1−ℓ nonleaves exist, (1−λ_⋆−o(1))m have a leaf neighbor, and for d large enough at least (1−λ_⋆)m/2 of them have degree at most d. Then also ℓ≥(1−λ_⋆)m/2, so λ_⋆>0. ∎

In the first alternative take all these edges as *type I* candidates. In the second take, for each nonleaf of degree at most d with a leaf neighbor, one pendant edge at it, as *type II* candidates. Fix d; it is K-free. Discard candidates with an omitted end, at most dm/K. Two candidates *interfere* if some edge meets an end of each. Then an end of the second equals or is adjacent to an end of the first. There are at most 2(d+1) such vertices, each an end of at most d candidates, so a candidate interferes with at most 2d(d+1) candidates. Greedy selection gives, for all K≥K_0, a family 𝒞 of pairwise non-interfering candidates, with

    |𝒞|≥δm,   δ>0 K-free.                                              (5.3)

All ends of members of 𝒞 are retained or leaves, so for g∈𝒞 all edges meeting g are in the piece of g. Every vertex is an end of at most one member of 𝒞.

For g∈𝒞 let x be its label, and for each nonleaf end a of g let y_a be the sum of the labels at a of the edges other than g. There are one or two such ends. y_a has between 1 and d−1 terms, and x and the y_a have disjoint supports.

**Test.** Let z∈[m], and let J_0 be a set of at most 2B integers in [0,(1+C)m²]. An option at the piece of g *passes* the test (g,z,J_0) if

* all numbers y_a+z (a a nonleaf end of g) and x+j (j∈J_0) are safe, except that for type II the number x+0 is exempt when 0∈J_0; and
* all these numbers, including an exempt x, are different from each other.

**Lemma 5.2.** There is a K-free η>0 such that with probability 1−o(1) over (A,H), for all g∈𝒞, z, J_0 the total weight of the options that pass (g,z,J_0) is at least η.

*Proof.* Work in the independent model. Consider tuples in which the new numbers (other than x+0) are different from each other and from all labels and sums of the tuple, and in which there are no coincidences. Every excluded equality is a linear equation with a nonzero linear part, or it is impossible: y_a+z=x_i or y_a+z=S_v with identical linear parts contradicts z>0; x+j=x contradicts j>0; x+j=x+j' contradicts j≠j'; and x+j, y_a+z, y_{a'}+z have pairwise different supports. So O(m^{j_P−1}) tuples are excluded, where j_P is the number of edges of the piece. For the others, the inputs at the new integers are independent of the rest. Each new integer in [Km] is safe with probability at least ξc_⋆, and those above Km are safe. In type I the number x+0 is a label outside A (or, for one type, any label), and it is in H with conditional probability ξ. So the expected passing weight is at least (ξc_⋆)^{2B+2}−O(1/m), as ∫Φ_P=1. Put η=(ξc_⋆)^{2B+2}/2.

Changing one input changes the passing weight by O(1/m), since each new number has a nonzero linear part. There are m^{O(1)} tests. McDiarmid's inequality and the factor m+1 finish the proof. ∎

**Lemma 5.3.** There is a K-free C_5 such that the following holds for large m. Let g≠g' be in 𝒞, with nonleaf ends a of g and a' of g', and write y=y_a, y'=y_{a'}.

* If g,g' are in the same piece, the expected total weight, over (A,H), of the options with y=y' is at most C_5/m.
* If they are in different pieces, the expected sum of b_eb_{e'} over pairs of disjoint options e, e' at these pieces with y=y' is at most C_5/m.

*Proof.* Treat both cases together: j is the number of edges in the one or two pieces, Φ is Φ_P or the product Φ_PΦ_{P'}, and the forms are the labels and sums of the one or two pieces. The supports of y and y' are disjoint, by non-interference in the first case. A tuple counts only if its labels are distinct and its sums are distinct. So the only possible coincidences are between a label x_i and a sum S_v.

*Such a coincidence is not forced by y=y'.* Suppose S_v−x_i=α(y−y') as linear forms, α≠0. The right side has positive and negative coefficients. So i is not at v, and the positive part of the left side, S_v, equals y or y'. Say S_v=y_a: the set of edges at v is the set of edges at a other than g. It has at least two elements, all of them at both v and a; two edges with two common ends do not exist in a tree, so v=a. But g is at a and is missing. Contradiction.

Therefore S_v−x_i and y−y' are independent, and the tuples with y=y' and a coincidence number O(m^{j−2}). As the weights are O(m^{−j}), they contribute O(m^{−2}).

For tuples without coincidences, all labels and sums are different integers. In the independent model the type and usability probabilities cancel the factors of (5.1) exactly. Conditioning on |A|=ℓ changes the probability of a given pattern at O(K) different integers by a factor 1+O(1/m), since it equals (ℓ)_p(m−ℓ)_q/(m)_{p+q} with ℓ/m bounded away from 0 and 1 (for one type nothing changes). So these tuples contribute at most (1+o(1))m^{−j}Σ_{y=y'}Φ(x/m).

Let r≤2(d−1) be the number of coordinates in y and y'. Given their values, sum Φ over the other coordinates. The fraction of the points i/m in a cell is at most (1/J)(1+J/m), so m^{−(j−r)} times this sum is at most (1+J/m)^{2K} times the corresponding marginal density, at most 2L_1^{2d} for large m. At most m^{r−1} values of the r coordinates satisfy y=y'. So the total is at most 2L_1^{2d}/m, and C_5=3L_1^{2d} suffices. ∎

---

## 6. Counting initial labelings

Fix K, J, ξ. Set

    Λ_K=(n'_2/m)I_F+∫_0^K[uD(w'/u)−w'log u]ds.                          (6.1)

**Proposition 6.1.** Let K≥K_1, with K_1 depending on J, ξ and the subsequence. Then there is a set 𝓛 of bijections σ:E(T)→[m] with

    log(|𝓛|/m!) ≥ −mΛ_K−o(m),                                           (6.2)

and for each σ∈𝓛 there are data (A,H), a set of *finished* pieces and a set 𝒞_σ⊆𝒞 of *early* candidates in finished pieces, such that, with K-free constants δ,η,C_⋆:

* (P1) there are o(m) unfinished pieces; with two types, σ maps the pendant edges onto A;
* (P2) the sums at the retained nonleaves of the finished pieces are distinct and lie in U;
* (P3) for all z∈[m] and all J_0 as in Section 5, at least δηm/3 members of 𝒞_σ pass the test (g,z,J_0) with the labels of σ;
* (P4) if N_k is the number of pairs (g,a), g∈𝒞_σ, a a nonleaf end of g, with y_a=k, then Σ_kN_k²≤C_⋆m.

*Proof.* **Auxiliary rows.** Call (A,H) good if the conclusions of Lemmas 5.1 and 5.2 hold. Fix a good (A,H). Let M=|U|−n'. By (E4), |U|=m∫_0^Ku+o(m)≥(1−ξ)(K−1)m−o(m), so M is of order m for K≥3 (as n'≤m+1 and ξ<1/2, K≥4 suffices). Put q_k=1−d_k for k∈U; by (E2) and (4.3), q_k is bounded below by a positive constant. S=Σ_{k∈U}q_k=|U|−Σ_kd_k, and Σ_kd_k is the total weight of the options times their numbers of sums, which is n'+O(m^{4/5}) by (E1) for the rows. So S=M+O(m^{4/5}). Add M *auxiliary rows*, each with one option for every k∈U, consisting of the row and the sum k, of weight q_k/S. Now every sum k∈U has degree d_k+Mq_k/S=1+O(m^{−1/5}), each auxiliary row has degree 1, and (H2) still holds. The number R of all rows is of order m. So Lemma 3.1 applies. As tests ψ use: r_e−1; log Φ_P and Σ_vlog u(S_v/m) on real options, extended by zero; the indicator of auxiliary options times log q_k; and for every (z,J_0) the number of g∈𝒞 in the piece of e for which e passes (g,z,J_0). There are m^{O(1)} of them, all bounded.

**Early candidates.** Let the early candidates be the members of 𝒞 in pieces chosen at steps i<⌊R/2⌋. By (3.2), Lemma 5.2 and (5.3), in a good run, for each (z,J_0) at least δηm/2−o(m)≥δηm/3 early candidates pass.

**Second moment.** Run this over random (A,H), and let N_k be defined with the early candidates. Σ_kN_k² counts ordered pairs of (candidate, nonleaf end) with equal y. Pairs with the same candidate number at most 4m. For different candidates apply Lemma 3.1(b) with one option or two disjoint options, then take expectations over (A,H) and use Lemma 5.3. So the expectation of Σ_kN_k², restricted to good (A,H) and good runs, is at most 4m+(2m)²(1+o(1))C_5/m. This is a K-free multiple of m. By Markov's inequality there is a K-free C_⋆ such that with probability at least 1/2, for large m, (A,H) is good, the run is good and Σ_kN_k²≤C_⋆m. Consequently, for a proportion at least 1/4 of all possible A there is a good H=H(A) for which, given (A,H), the run is good with Σ_kN_k²≤C_⋆m with probability at least 1/4. (Otherwise the total probability would be less than 1/4+1/4.) Fix such an H(A) for each such A.

**Counting histories.** Fix one of these (A,H). A *history* is the sequence (e_0,…,e_{L−1}). Its probability p satisfies

    −log p=Σ_{i<L}log W_i+Σ_{i<L}(r_{e_i}−1)log p_i−Σ_{i<L}log b_{e_i}.

For good runs we evaluate the three sums up to o(m).

*First.* By (3.1) it is Σ_{i<L}log(R−i)+o(m)=log R!+o(m), because (R−L)log R=O(m/log m).

*Second.* Σ_eb_e(r_e−1) is the sum of the degrees of all resources, m+|U|+O(m^{4/5}). By (3.2) the partial sums of r_{e_i}−1 up to j are (j/R)(m+|U|)+O(m^{19/20}). As log p_i is monotone with |log p_i|=O(log log m), partial summation gives (m+|U|)R^{−1}Σ_{i<L}log p_i+o(m)=−(m+|U|)+o(m), since ∫_0^1log p dp=−1.

*Third, real rows.* At most R−L pieces are not chosen, with at most K(R−L)=O(m/log²m) edges. So the factors m^{−j} contribute m log m+o(m), and the factors π^{−1} contribute Σ_{e∈E(T)}log π_e+o(m). By (3.2) and (E3), −Σlog Φ_P=−n'_2I_F+o(m) and ΣΣ_vlog u(S_v/m)=m∫w'log u+o(m).

*Third, auxiliary rows.* −Σlog(q_k/S) over the chosen auxiliary options is M log M−Σ_{k∈U}q_klog q_k+o(m), by (3.2), the bound S=M+O(m^{4/5}), and the fact that all but o(m/log m) auxiliary rows are used. By (E2) and (E4), Σ_kq_klog q_k=m∫_0^Ku(1−w'/u)log(1−w'/u)+o(m).

So every such history has probability at most e^{−E+o(m)}, where

    E=log R!−m−|U|+m log m+Σ_elog π_e−n'_2I_F+m∫w'log u
        +M log M−m∫_0^Ku(1−w'/u)log(1−w'/u).

The total probability is at least 1/4, so there are at least e^{E−o(m)} histories.

**From histories to labelings.** A set of L options arises from at most R! histories. Given the real options in it, the auxiliary ones can be chosen in at most e^{o(m)}·(M+K(R−L))! ways: name the at most R−L unused auxiliary rows, and inject the others into the sums not used by real options; at most K(R−L) sums that belong to unchosen pieces are missing from n', so at most |U|−n'+K(R−L) sums are available. Since K(R−L)log m=o(m), this is M!e^{o(m)}. So the number of families of real options is at least exp(E−log R!−log M!−o(m)). Fill the unfinished (that is, unchosen) pieces with the remaining labels in some way that respects the types. From the completed bijection and the set of unfinished pieces, which has e^{o(m)} possibilities, the family can be recovered. For two types A is also recovered, as the set of labels of pendant edges. The number of admissible A is at least binom(m,ℓ)/4, and log binom(m,ℓ)=−Σ_elog π_e+O(log m). For one type A=∅ and all π_e=1. Using log M!=M log M−M+o(m), M−|U|=−n'=−m∫w', and log m!=m log m−m+o(m), we get

    log(|𝓛|/m!) ≥ −m∫w'−n'_2I_F+m∫w'log u
                     −m∫_0^Ku(1−w'/u)log(1−w'/u)−o(m),

which is (6.2), as uD(w'/u)=w'+u(1−w'/u)log(1−w'/u). For every σ∈𝓛 fix one history that leads to it. (P1)–(P4) hold; for (P2) note that disjoint options have different sums, and all sums of options are in U. ∎

---

## 7. Repair by exchanging labels

**Proposition 7.1.** There is a function θ(K)→0 as K→∞, for fixed J, ξ, such that for every large K and m→∞ along the subsequence, log(N/m!) ≥ −mΛ_K−θ(K)m−o(m).

*Proof.* Let σ∈𝓛 with its data. **Marking.** Mark

1. all edges of unfinished pieces;
2. one edge at each omitted nonleaf and one at each vertex v with F_v≠{0};
3. one edge at each retained nonleaf of a finished piece whose sum lies in Z;
4. for one type, all pendant edges (ℓ=o(m) then);
5. for type II candidates, one edge at every nonleaf without a leaf neighbor (o(m) of them).

As sums in finished pieces are distinct, at most m/K+o(m) edges are marked. Next, for each marked edge that meets no other marked edge, mark one more edge meeting it (possible since m≥2). Now at most 2m/K+o(m) edges are marked. Call a vertex *touched* if it is an end of a marked edge. Finally, only for type II:

6. for each nonleaf v untouched so far whose sum is the label of an edge marked so far, mark one pendant edge at v.

Such an edge exists by 5. By 1 and 2 an untouched nonleaf is retained in a finished piece, so these sums are distinct and the number of marked edges at most doubles. Type II implies two types, so the labels of the edges marked in 6 are in A, whereas untouched nonleaves have sums in U. Hence after 6:

* (7.1) for type II, no untouched nonleaf has a sum equal to the label σ(e) of a marked edge e.

Let 𝑀 be the set of marked edges and a=|𝑀|≤4m/K+o(m). Consider the components of the graph formed by 𝑀. The edges marked in 6 meet no other marked edge at their nonleaf end, which was untouched before and gets only one, nor at their leaf end. So a component with a single edge arises only from 6, and its leaf end v has F_v={0}, as otherwise its only edge would have been marked in 2; its other end also has the trivial list {0}.

**What is untouched.** Let v be untouched.
* If v is a nonleaf, F_v={0} and σ gives v a sum in U∖Z. These sums are distinct.
* If v is a leaf, F_v={0}, there are two types, and its label is in A.
As A∩U=∅ and Z∩[m]=∅, all values at untouched vertices are distinct and avoid Z.

**Donors.** A *donor* is an early candidate g∈𝒞_σ both of whose ends are untouched. In particular g is not marked and meets no marked edge. Each touched vertex is an end of at most one member of 𝒞, so at most 2a early candidates are not donors. Donors do not interfere with each other. So replacing the label of a donor does not change y_a for another donor, and does not change the sum of a touched vertex.

**Procedure.** Treat the components of 𝑀 one after the other in a fixed order. In a component remove successively a leaf edge of the remaining tree (the first in a fixed order of E(T)), and process the edges in this order. When an edge e that is not the last of its component is processed, exactly one of its ends has no later marked edge; we say that this end is *completed*. The last edge completes both ends. All this depends only on 𝑀.

When e is processed it still has its label z=σ(e). Choose a donor g that has not been used, with label x, and exchange the two labels: e gets x, and g gets z. After this the labels at a completed end v of e are final. Its list of values is x+o_v+F_v, where o_v is the sum of the final labels of the other edges at v. Let J_0 be the union of the sets o_v+F_v over the one or two completed ends. These are at most 2B integers in [0,(1+C)m²], known before the choice of x. We require of the choice of g:

* (R1) If e is the last but one edge of its component, let e⁺ be the last edge. The edge e meets exactly one end v of e⁺, so o_v (for e⁺) is x plus a known number, whereas the number o_{v'} for the other end v' of e⁺ is known. Require that (o_v+F_v)∩(o_{v'}+F_{v'})=∅. This excludes at most B² values of x.
* (R2) The test (g,z,J_0) is passed.
* (R3) None of the numbers y_a+z (a a nonleaf end of g) and x+j (j∈J_0) is in Z, or is one of the values obtained before at completed vertices and at nonleaf ends of used donors, or is the original label σ(e') of an edge e'∈𝑀.

In a last step the sets o_v+F_v and o_{v'}+F_{v'} are disjoint: by (R1) if the component has at least two edges; and for a single edge, by the remarks after (7.1), one end is a leaf with J-set {0}, and the other is a nonleaf with trivial list and positive o_v. So in every step the numbers in J_0 represent different pairs (v,b), b∈F_v.

**The result is valid.** Let τ be the final bijection. All its values s(v)+b are of the following kinds:

* (i) sums at untouched nonleaves that are not ends of used donors: distinct, in U∖Z;
* (ii) labels of untouched leaves that are not ends of used donors: in A;
* (iii) values x+j at completed (touched) vertices;
* (iv) values y_a+z at nonleaf ends of used donors, whose lists are trivial;
* (v) for type II, values z=σ(e), e∈𝑀, at the leaf ends of used donors.

All values avoid Z: by the choice of marks for (i), because Z∩[m]=∅ for (ii) and (v), and by (R3). Values of kinds (iii), (iv) are different from each other, by the test within a step and by (R3) between steps. They are safe, hence not in U∪A, with one exception: for type II, x+0, which is a label in A; it is the value at a leaf (o_v=0 only for a leaf). This exceptional value is not in U, is different from the other values (iii), (iv) by the test and (R3), and is different from values (ii), (v), which are labels of other edges. So kinds (iii), (iv) are different from kinds (i), (ii). Kind (v) is different from (i) by (7.1), from (ii) and from each other as labels of different edges, and from (iii), (iv) by (R3), which forbids all original labels of marked edges, for later and earlier steps alike. Kinds (i) and (ii) are disjoint as U∩A=∅. So all indexed sums of τ are distinct and avoid Z, and τ is counted by N.

**Number of choices.** At any step, by (P3) at least δηm/3 early candidates satisfy (R2) with the labels of σ, and labels at unused donors have not changed. We subtract: at most 2a non-donors, at most a used ones, at most B² for (R1). The set X of forbidden numbers in (R3) has size at most |Z|+O_B(a)+a=O_B(a)+o(m). For each j∈J_0 a number in X excludes at most one x, hence at most 2B|X| candidates. A condition y_a+z∈X excludes at most Σ_{k∈X−z}N_k≤(|X|C_⋆m)^{1/2} candidates, by (P4) and Cauchy–Schwarz. Since a≤4m/K+o(m) and δ, η, C_⋆, B are K-free, all these exclusions together are less than δηm/6 if K is large and then m is large. So each step has at least c_0m choices, c_0=δη/6, K-free.

**Multiplicity.** By the preceding paragraph each σ∈𝓛 leads to at least (c_0m)^a pairs (τ, sequence of donors). Given τ, the set 𝑀 (which determines the order of processing) and the sequence of the a donor edges, reversing the exchanges recovers σ. So |𝓛|≤N·max_a[binom(m,a)m^a(c_0m)^{−a}]·(m+1), the maximum over a≤4m/K+o(m), and

    log|𝓛|−log N ≤ max_a[a log(em/a)+a log(1/c_0)]+O(log m) ≤ θ(K)m+o(m),

with θ(K)=O((log K+log(1/c_0))/K)→0. Combine with (6.2). ∎

---

## 8. Passage to G(T) when λ_⋆<1

For 0<c≤1 and 0≤w<c put

    L(c,w)=cD(w/c)−w log c=w+(c−w)log(c−w)−c log c.

Then L(c,0)=0, L(1,w)=D(w), and L(1−λ,w)=D(λ+w)−D(λ). Moreover ∂L/∂w=−log(c−w) and ∂L/∂c=log(1−w/c). The integrand in (6.1) is L(u,w').

For large m the full load satisfies w≤ρ(1−λ+1/m), as t≤ρ and g_d≤3/4≤ρ; in particular λ+w≤1. So

    G(T)=(n_2/m)I+∫_0^1L(1−λ,w)ds+∫_1^∞L(1,w)ds.

We compare Λ_K with G(T).

* *u replaced by c*. On the range c'∈[(1−ξ)c,c], w'/c'≤ρ_1<1, where ρ_1 may be taken fixed as ξ decreases (take its value for the largest ξ used). So |∂L/∂c|≤C''w' and the integral changes by at most C''ξ∫w'≤2C''ξ.
* *c replaced by 1−λ on [0,1]*. For two types they are equal. For one type c=1 and λ→0; the change is O(λ)=o(1).
* *w' replaced by w*. We have |n_2−n'_2|+Σ_{d≥3}|n_d−n'_d|≤m/K, where n'_d=0 for d>K, and all n_d vertices with d>K are omitted. So ∫|w−w'|≤1/K+2max|t_F−t|. Here w and w' are at most ρ(1−λ+1/m), so −log(c−w) is bounded on the segment between them by a constant depending only on ρ and λ_⋆, on the whole half line. So the integral changes by O(1/K+max|t_F−t|).
* *n'_2I_F/m replaced by n_2I/m*. The change is at most |I_F|/K+|I_F−I|.

By Proposition 7.1, liminf(log(N/m!)/m+G(T))≥−θ(K)−O(1/K)−O(ξ)−O(max|t_F−t|+|I_F−I|), the liminf along the subsequence, where the constants in the last three terms do not depend on K, ξ and J. The left side does not depend on K, ξ, J. Let K→∞, then ξ→0 and J→∞. So log(N/m!)≥−mG(T)−o(m) along the subsequence. This settles λ_⋆<1.

---

## 9. The case λ_⋆=1

Now q=m+1−ℓ, the number of nonleaves, is o(m). We have G(T)≥0, since I≥0, D≥0 and D is increasing. So it suffices to prove log(N/m!)≥−o(m).

**Setup.** A leaf v is *free* if F_v={0}. Let V_1 be the set of nonleaves with at least four free leaf neighbors, r=|V_1|≤q. Let E_0 consist of all edges between nonleaves, all edges at nonleaves outside V_1, and all edges at leaves that are not free. Then |E_0|≤(q−1)+3q+o(m)=o(m). The other edges join vertices of V_1 to free leaves, so r≥1 for large m. At each v∈V_1 choose two edges to free leaves and call them *designated*. Let E_2 be the set of the 2r designated edges, and E_1=E(T)∖(E_0∪E_2). So every v∈V_1 has d_v≥2 edges in E_1, all of them to free leaves, and m_1=|E_1|=Σd_v=m−o(m).

**First phase.** Give the edges in E_0∪E_2 labels from {⌊m/2⌋+1,…,m}. Then every nonleaf outside V_1, all of whose edges are in E_0, and every v∈V_1 has two labels whose sum exceeds m, and its sum exceeds m whatever the rest. Hence *base values of leaves are automatically distinct from each other, from Z, from all values at nonleaves, and from all values s(v)+b with b≠0*, since the last three kinds exceed m. What is left to arrange is that the *large values*, namely the values s(v)+b at nonleaves v (b∈F_v) and the values s(v)+b, 0≠b∈F_v, at leaves that are not free, are distinct and avoid Z. There are at most B(q+o(m))=o(m) large values.

Root T at a vertex of V_1. Label E_0 in the order of decreasing depth of the lower end of the edge, then label E_2. When the edge between v and its parent is labeled, all other edges at v that are in E_0 have been labeled. So if v∉V_1 is a nonleaf or a leaf that is not free, its values are now final. The parent p of v is either in V_1 or its parent edge comes later, so at most one vertex outside V_1 becomes final at each step. Its large values are the new label plus fixed numbers. So avoiding Z and all earlier large values, o(m) numbers in total, excludes o(m) labels. Large values at one vertex are distinct. As at least m/2−|E_0|−2r labels are available, each step has at least m/3 choices for large m. So the first phase can be done in at least (m/3)^{|E_0|+2r} ways, and all large values outside V_1 are distinct and avoid Z. Let X be the set consisting of Z and these values; |X|=o(m).

**Second phase.** Let Y be the set of the m_1 remaining labels. We claim that the number of bijections E_1→Y for which the lists s(v)+F_v (v∈V_1) are disjoint from each other and from X is at least m_1!e^{−o(m)}, uniformly over the results of the first phase. This is sufficient, since then

    N ≥ (m/3)^{|E_0|+2r}m_1!e^{−o(m)} ≥ m!·3^{−|E_0|−2r}e^{−o(m)}=m!e^{−o(m)}.

*Case r=1.* The sum at the only vertex of V_1 is at least 1+…+m_1≥m_1²/2=(1/2−o(1))m². All elements of X are at most Cm+m|E_0|+Cm=o(m²). So every bijection is allowed.

Let r≥2 and number the members of V_1 as v_1,…,v_r with d_1≥d_2≥…≥d_r≥2, d_i=d_{v_i}; write S_i=s(v_i) and F_i=F_{v_i}. Let s=|X|+Br+1=o(m) and t_0=⌈(ms)^{1/2}⌉. Then t_0=o(m) and s=o(t_0). At any time at most s numbers are in X or in lists of members of V_1 that have been treated. We *treat* v_i by giving labels to its d_i edges in E_1 one at a time. The last label, given the others, must avoid at most B·s values in order that the list of v_i avoids X and the lists of the members already treated.

*Case 1: d_1≥t_0.* Treat v_2,…,v_r in turn and give the remaining labels to v_1. When the last label at v_i, i≥2, is chosen, more than d_1≥t_0 labels remain, and at most Bs=o(t_0) are excluded. At the last label y at v_r we require in addition that the list of v_1 is good. Here S_r=c+y and S_1=c'−y with known c, c'. Avoiding X and earlier lists by S_1+F_1 excludes at most Bs further values of y. Disjointness of S_r+F_r and S_1+F_1 excludes at most B² values, as 2y takes at most B² values. For large m each of the r−1 restricted choices keeps at least half of the available labels. So there are at least m_1!2^{−r} good bijections.

*Case 2: d_1<t_0.* Let p be minimal with d_1+…+d_p≥t_0. Then d_1+…+d_p<2t_0. Treat v_r,v_{r−1},…,v_{p+1} in this order. At each restricted choice at least t_0 labels remain and at most Bs=o(t_0) are excluded, so at least half are allowed. Then give the remaining labels to v_1,…,v_p arbitrarily. Consider this as a random procedure in which each choice is uniform among the allowed labels. Each outcome has probability at most 2^r/m_1!.

Let V_2={v_r,v_{r−1},…,v_{r'}} be the longest initial segment of the order of treatment with total Σd_i≤m_1/2. It does not contain v_1,…,v_p for large m, and as d_i<t_0, the set E_3 of all edges in E_1 at V_2 has at least m_1/2−t_0≥m/3 elements. While V_2 is treated, at least m_1/2 labels remain before each choice, so at least m/3 labels are allowed at each choice, for large m.

For an integer k let N_k be the number of pairs (e,b), e∈E_3 at v_i, b∈F_i, with S_i−x_e+b=k, where x_e is the label of e. Then Σ_kN_k² is the number of coincidences S_i−x_e+b=S_{i'}−x_{e'}+b'. For i=i', e, b, b' determine x_{e'}, so there are at most B²m of them. For i≠i', let v_{i'} be treated after v_i. As d_{i'}≥2, some edge at v_{i'} in E_1 is different from e'. Let e'' be the one whose label is chosen last. Condition on everything chosen before e''. If e' comes before e'', the coincidence prescribes the label of e''. If e' comes after e'', then x_{e'} cancels in S_{i'}−x_{e'}, and again the coincidence prescribes the label of e''. So its probability is at most 3/m. Hence E Σ_kN_k²≤B²m+B²m²·3/m=4B²m, and with probability at least 1/2

    Σ_kN_k²≤8B²m.                                                       (9.1)

So at least m_1!2^{−r−1} outcomes satisfy (9.1). Call them *inputs*.

*Exchanges.* For i=1,…,p in turn let e_i be a fixed edge in E_1 at v_i, with label z. Choose an edge e∈E_3, with label y, at a vertex v_j∈V_2 that has not been used for this purpose, and exchange the two labels. S_i becomes S_i+y−z, and S_j becomes S_j−y+z. So each entry of the list S_i+F_i changes by y−z, and each entry of the list S_j+F_j changes by z−y. No other nonleaf sum changes, and these edges go to free leaves, which have no large values, so every large value outside the lists of v_i and v_j stays the same. Let X' be the union of X and the lists of all members of V_1 other than v_i,…,v_p, in their state before this exchange. The list of v_j before the exchange is included, for every candidate v_j∈V_2. So X' is one fixed set, the same for all choices of e, and |X'|≤|X|+B(r−1)<s. We require that the new lists of v_i and v_j avoid X' and each other. The excluded choices of e are at most:

* B|X'| for the list of v_i, as each number in X' and b∈F_i determine y, and y determines e;
* Σ_{k∈X'}N_{k−z}≤(8B²m|X'|)^{1/2} for the list of v_j, as S_j−y+z+b=k∈X' means that the pair (e,b) is counted by N_{k−z}, by (9.1) and Cauchy–Schwarz; the numbers N_k may be used since v_j has not changed since the input;
* B²r for the two lists: for given j, b∈F_i and b'∈F_j the equation S_i+y−z+b=S_j−y+z+b' determines y;
* Σd_j over the fewer than p vertices v_j used before. As j>p, d_j≤d_p, so this is at most p·d_p≤d_1+…+d_p<2t_0.

All of this is o(m), and |E_3|≥m/3, so there are at least m/4 choices at each step. After p steps all lists of V_1 are disjoint from each other and from X: the members treated in the procedure and not used are so by construction, and each exchange keeps this property for all lists fixed so far. Given the final bijection and the edges e chosen in the p steps, one recovers the input. So the number of good bijections is at least

    m_1!2^{−r−1}(m/4)^p m^{−p} ≥ m_1!2^{−r−1}4^{−r}=m_1!e^{−o(m)}.

This proves the claim, and with Section 8 the first inequality of (A). ∎

---

## 10. The second inequality of (A)

We show that, with an o(1) uniform over all trees with m edges,

    G(T) ≤ γ−(γ−κ)b/m−ℓ/(20m)+o(1).                                     (10.1)

Let c=1−λ, α=n_2/m, β=b/m. Then α+β=(m+1−ℓ)/m=c+1/m>0. Let q=α/(α+β)∈[0,1] and

    p=w/(α+β)=q t+(1−q)g̃,

where g̃ is an average of the g_d, d≥3 (if b=0 omit it). p is a probability density with p≤ρ<1. Replace w by cp and n_2/m by cq in the definition of G. As w−cp=p/m, the first integral changes by at most the modulus of continuity of D at 1/m, the second by O(1/m) as w≤(1+1/m)ρ and D' is bounded on [0,(1+ρ)/2], and the first term by I/m. So up to a uniform o(1),

    G=cqI+∫_0^1[D(λ+cp)−D(λ)]ds+∫_1^∞D(cp)ds.

By the formula for L(1−λ,cp) in Section 8, D(λ+cp)−D(λ)=cD(p)−cp log c (both sides 0 if c=0). By (0.1), for s>1, D(cp)≤c²D(p)=cD(p)−cλD(p). Hence, with P_1=∫_0^1p,

    G ≤ c[qI+∫_0^∞D(p)]−(c log c)P_1−cλ∫_1^∞D(p)+o(1).

* By convexity and Lemma 2.3(ii), ∫D(p)≤q∫D(t)+(1−q)κ. So the first term is at most c[qγ+(1−q)κ]=γ−γλ−(γ−κ)c(1−q), and |c(1−q)−β|≤1/m.
* P_1≤q/2+(1−q)/6=1/6+q/3, because t is symmetric about 1 and ∫_0^1g_d=1/d!≤1/6.
* −c log c=λ−D(λ)≤λ(1−λ/2), by D(λ)≥λ²/2.
* ∫_1^∞D(p)≥∫_1^2D(qt)ds≥D(q/2), by Jensen's inequality on [1,2], as ∫_1^2t=1/2.

Therefore G ≤ γ−(γ−κ)β−λE(λ,q)+o(1) with

    E(λ,q)=γ−(1−λ/2)(1/6+q/3)+(1−λ)D(q/2).

E is affine in λ. E(1,q)≥γ−1/4>0.15. E(0,q)=γ−[1/6+q/3−D(q/2)]. The bracket is concave in q with derivative 1/3+(1/2)log(1−q/2), which vanishes at 1−q/2=e^{−2/3}, that is, for a q in [0,1]; with y=1−q/2 the bracket equals 1/6+(2/3)(1−y)−(1−y)−y log y, so its maximum is e^{−2/3}−1/6<0.3468. Hence E(0,q)>0.4018−0.3468=0.055. So E(λ,q)≥1/20 for all λ, q∈[0,1], which gives (10.1). Together with the first inequality of (A), log(N/m!)≥−γm+ℓ/20+(γ−κ)b−o(m). This proves (A). ∎

---

## 11. The upper bound and part (B)

**Chains.** Link the two edges at each vertex of degree two. The links form no cycle, so they join the m edges into h_0=m−n_2 maximal chains; some may consist of a single edge. Σ_{d≥3}(d−2)n_d=ℓ−2 (from Σ_v(deg v−2)=−2), so b≤ℓ−2, and as n_2=m+1−ℓ−b, 1≤h_0=ℓ+b−1≤2ℓ. Fix an order and orientations of the chains.

**Records.** For an antimagic labeling record the labels of the first edges of the chains, as an ordered h_0-tuple, and the set 𝒯_1 of the labels of last edges. Let 𝒯_0 be the set of labels of first edges. There are at most m^{h_0}binom(m,h_0) records. Each label i∉𝒯_1 has a *successor* j, the label of the next edge of its chain. The successor map is a bijection [m]∖𝒯_1→[m]∖𝒯_0. The record and the successor map determine the labeling, as one can follow the chains, whose lengths are known. The m−h_0=n_2 numbers i+j are the sums at the vertices of degree two, so they are distinct elements of [2m].

**Arrays.** Fix a record. Take a *real row* for each i∈[m]∖𝒯_1, which chooses its successor j (a *column*) and thereby occupies the sum i+j. Take m+h_0 *auxiliary rows*, which choose the remaining m+h_0 sums in [2m] bijectively. An *array* consists of all choices. If n(rec) labelings have the given record, there are 𝒩=n(rec)(m+h_0)! arrays obtained from them. Assume n(rec)>0.

With a, h, f from Lemma 2.2 give the choice j of the real row i the weight f(i/m,j/m)=a(i/m)a(j/m)h((i+j)/m), and the choice s of an auxiliary row the weight h(s/m). For each array every sum in [2m] occurs exactly once, so the product W of all weights satisfies

    log W=2Σ_{i=1}^mlog a(i/m)+Σ_{s=1}^{2m}log h(s/m)−Σ_{i∈𝒯_1}log a(i/m)−Σ_{i∈𝒯_0}log a(i/m)
         =m(γ−1)+O(h_0)+o(m),                                           (11.1)

by (2.2) and the continuity and positivity of a and h.

**Entropy.** Let 𝒜 be a uniformly random array, and give the rows independent uniform times in [0,1], independent of 𝒜. Reveal the rows in the order of time. For fixed times the chain rule gives log 𝒩 as the sum over the rows of the expected conditional entropies of their choices given the earlier rows. Given the past, let a row choose z with probability p_z, and let w_z>0 be the weights and Z_0 the sum of w_z over a set that contains all choices possible given the past. By Jensen's inequality Σp_zlog(1/p_z)+Σp_zlog w_z≤log Σ_{p_z>0}w_z≤log Z_0. Summing over all rows and taking expectations,

    log 𝒩+E log W ≤ Σ_{rows}E log Z_row,                                 (11.2)

where for Z_row we take all choices whose column and sum (respectively whose sum) are not used by earlier rows.

*Real rows.* Condition on 𝒜 and on the time 1−p of the row i, whose actual choice is j_0. Let j≠j_0 be another column in [m]∖𝒯_0. It is used in 𝒜 by a real row i'≠i. The sum i+j is used by a row different from i, since i uses i+j_0, and different from i', since i' uses i'+j≠i+j. So the column j and the sum i+j are used by two different rows, both different from i, and j is available if and only if both are later than i. This has probability p². So

    E[Z_i | 𝒜, time 1−p] ≤ max f+p²Σ_{j=1}^mf(i/m,j/m)=max f+m(1+o(1))p²,

uniformly in i, as f is continuous with ∫f(x,y)dy=1. *Auxiliary rows.* Each sum other than the actual choice is used by one other row, so the conditional expectation is at most max h+m(1+o(1))p, as ∫h=1.

By Jensen's inequality E log Z_row is at most the integral over p∈[0,1] of the logarithm of these bounds. Now ∫_0^1log(O(1/m)+(1+o(1))p²)dp→∫_0^1log p²dp=−2 by dominated convergence, and similarly ∫_0^1log(O(1/m)+(1+o(1))p)dp→−1. So real rows contribute at most log m−2+o(1) each, auxiliary rows log m−1+o(1) each. By (11.1) and (11.2),

    log n(rec) ≤ (m−h_0)(log m−2)+(m+h_0)(log m−1)−m(γ−1)−log((m+h_0)!)+O(h_0)+o(m).

Use log((m+h_0)!)≥(m+h_0)log(m+h_0)−(m+h_0)≥(m+h_0)log m−(m+h_0) and log m!≥m log m−m. Adding the logarithm of the number of records and subtracting log m!, the coefficient of log m is h_0+(m−h_0)+(m+h_0)−(m+h_0)−m=0, and the multiples of m are −2m−m+m+m+m−γm=−γm. So

    log(A(T)/m!) ≤ −γm+log binom(m,h_0)+O(h_0)+o(m) ≤ −γm+O(h_0log(em/h_0))+o(m).

All implied constants are absolute, since a, h, f are fixed functions, and o(m) is uniform over trees. The function x log(em/x) is increasing on (0,m]. If 2ℓ≤m, then h_0log(em/h_0)≤2ℓlog(em/(2ℓ))≤2ℓlog(em/ℓ). If 2ℓ>m, then h_0log(em/h_0)≤m<2ℓ≤2ℓlog(em/ℓ). This proves the upper bound of (B) with an absolute constant C_0.

**Conclusion of (B).** The lower bound is (A) with F_v={0} for all v and Z=∅ (B=1, C=2). Since γ>κ and b, ℓ≥0, it gives log(A(T)/m!)≥−γm−o(m) for all trees. For the path ℓ=2 and the upper bound gives log(A(P_{m+1})/m!)=−γm+o(m).

*The equivalence, for an arbitrary sequence.* Let T_1,T_2,… be any sequence of trees. Let T_i have m_i edges and ℓ_i leaves, and put X_i=log(A(T_i)/m_i!)+γm_i. No assumption is made on the numbers m_i. The uniform bounds just proved give a function ω(m)→0 (m→∞), independent of the sequence, with

    ℓ_i/20−ω(m_i)m_i ≤ X_i ≤ C_0ℓ_ilog(em_i/ℓ_i)+ω(m_i)m_i             (11.3)

for all i with m_i≥M_0, where M_0 is absolute; on the left the term (γ−κ)b_i≥0 was dropped.

*If ℓ_i=o(m_i), then X_i=o(m_i).* Let ε>0. The function ψ(x)=x log(e/x) is increasing on (0,1] and tends to 0 as x→0. Choose η∈(0,1] with C_0ψ(η)≤ε/2. There is M≥M_0 with ℓ_i≤ηm_i and ω(m_i)≤ε/2 for all i with m_i≥M. For these i, (11.3) gives −εm_i≤X_i≤C_0m_iψ(ℓ_i/m_i)+εm_i/2≤εm_i.

*If X_i=o(m_i), then ℓ_i=o(m_i).* Let ε>0. There is M≥M_0 with |X_i|≤εm_i/40 and ω(m_i)≤ε/40 for all i with m_i≥M. For these i, (11.3) gives ℓ_i≤20(X_i+ω(m_i)m_i)≤εm_i.

This covers all sequences. If m_i→∞, the two conditions say X_i/m_i→0 and ℓ_i/m_i→0. If m_i is bounded, both hold trivially, since o(m) restricts only members with many edges. If m_i is unbounded without tending to infinity, both are conditions on the members with large m_i, and the argument is the same. Note also that every tree has ℓ_i≥2, so ℓ_i/m_i→0 as i→∞ is possible only if m_i→∞. The statement is asymptotic: whether a single tree can satisfy A(T)/m!=e^{−γm} exactly is a different question, which is neither needed nor claimed. This proves (B), and the Theorem. ∎

---

## 12. The sparsity hypothesis in (A) cannot be dropped

This remark is not used in the proof. Let T=P_{m+1}, F_v={0,m+1} for all v and Z={m+1}. Here B=2 and C=2 are admissible, but |{v:F_v≠{0}}|=m+1 is not o(m). We show N=0 for every m≥2. In any bijection every s(v) lies in [1,2m−1], as at most two labels meet at v. If all indexed sums are distinct and avoid Z, then s(v)≠m+1 for all v, so no s(v) is divisible by m+1. For v≠v' we have s(v)≠s(v') and s(v)≠s(v')±(m+1). As |s(v)−s(v')|<2(m+1), the numbers s(v) are pairwise incongruent modulo m+1. So m+1 vertices have different residues among the m nonzero ones, a contradiction.

---

## 13. What the program checks

The only finite computations on which the proof relies are the numerical inequalities in Lemma 2.3, Section 1 and Section 10. `verify.py` proves them in rational arithmetic with explicit remainder bounds for the logarithm and the exponential function. Its other parts are controls on small cases and are not used in the proof:

* the numbers A(T) for all trees with at most 8 vertices, computed in two ways;
* the exact frequencies of label types and unused sums for a random 4-subset of [8] (Section 5), and the absence of forced coincidences (Lemma 5.3) in all trees with at most 8 vertices;
* label exchanges at one to three marked edges in paths and in stars with one or two subdivided edges, with at most 7 vertices: after a prescribed sequence of exchanges, detecting repeated values step by step and excluding one forbidden value gives the same answer as a direct test of all final indexed sums, unchanged sums stay unchanged, and reversing the exchanges recovers the labeling. Here a donor is an edge that meets no touched vertex and, if there are several, no two are equal, adjacent, or joined by an edge between their ends (equivalently, no edge meets an end of both). The script does not apply the test (R2) or the exclusion of the original labels of marked edges in (R3), so it does not test the full choice of donors in Section 7. With at most 7 vertices no such donors exist for three marked edges, and only pendant ones for two;
* the chain records and the different owners of columns and sums (Section 11);
* the counts for B_{20,2} and B_{100,1} and the scalar bounds of Section 1 at m=100;
* two examples in which the hypotheses of (A) fail and N=0: a star with Z={m(m+1)/2}, where Z is not contained in [m+1,Cm] for large m, and the path of Section 12.

These checks do not bound the o(m) terms.
