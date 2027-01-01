# Exponential rate of antimagic labelings of trees

## Definitions and conventions

A tree T is a finite simple connected acyclic undirected graph with vertex set V(T), edge set E(T) and m≥2 edges. Write [m]={1,…,m}. For a bijection of its fixed edges onto [m], s(v) is the sum of labels incident to vertex v. A(T) counts bijections with pairwise distinct vertex sums, called antimagic labelings, without identifying automorphic assignments. P_n is the path on n vertices for integer n≥2. Degree counts incident edges, and a leaf has degree one. Label and offset intervals contain only integers. Distinctness of indexed sums compares every two different pairs (v,a). Logarithms are natural, e is their base, log 0=−∞ for counts and 0 log 0=0 in integrands. Uniform o(m) means an error whose absolute value divided by m tends to zero uniformly, for each fixed B,C and each prescribed bound ε_m m on the sparsity count with ε_m≥0 tending to zero.

Use Lebesgue integrals. For 0≤u≤1 put D(u)=u+(1−u)log(1−u). For a probability density f on [0,1]² extended by zero write Tf(s)=∫_ℝ f(x,s−x)dx for real s. Here T in Tf denotes the sum-density operator. Let γ be the infimum of ∫_[0,1]² f log f + ∫₀² D(Tf(s))ds over such densities with both marginals uniform on [0,1] and Tf≤1 almost everywhere. Use a minimizer invariant under coordinate exchange and simultaneous reflection (x,y)↦(1−x,1−y), with attainment included in the problem. For this f set t=Tf and I=∫_[0,1]² f log f. For integer d≥2, g_d is the density of the sum of d independent uniform [0,1] variables, extended by zero outside [0,d]. Put κ=∫₀³ D(g₃(s))ds. Functions in the integrals defining G(T) are evaluated at s. In a tree with hub and legs, each leg is a path starting at the hub and otherwise disjoint from the other legs. Its length counts edges. The leg count k and threshold m_0 are positive integers.

## Statement

Let D, γ, κ, g_d, t and I be as defined in the context. Then 0.4018<γ≤1/2 and κ<0.395.

(A) Uniform lower bound. Fix a positive integer B and a real C>1. For trees T with m edges, let n_d be the number of vertices of degree d, ℓ=n_1 and b=Σ_{d≥3}n_d. For every vertex v let F_v be a set of at most B integers with 0∈F_v⊆{0}∪[m+1,Cm], and let Z⊆[m+1,Cm] be a set of integers, with |Z|+|{v:F_v≠{0}}|=o(m). Let N be the number of bijections E(T)→{1,…,m} for which all indexed sums s(v)+a (v∈V(T), a∈F_v) are distinct and avoid Z. Then, uniformly over all such data as m→∞, log(N/m!) ≥ −m·G(T)−o(m), where λ=ℓ/m, w=(n_2 t+Σ_{d≥3}n_d g_d)/m and G(T)=(n_2/m)I+∫_0^1[D(min(1,λ+w))−D(λ)]ds+∫_1^∞D(w)ds. Consequently log(N/m!) ≥ −γm+ℓ/20+(γ−κ)b−o(m).

(B) Path minimality and its equality case. There is an absolute constant C_0 such that, uniformly over all trees with m edges, −γm+ℓ/20+(γ−κ)b−o(m) ≤ log(A(T)/m!) ≤ −γm+C_0·ℓ·log(em/ℓ)+o(m). Hence log(A(P_{m+1})/m!)=−γm+o(m), every tree satisfies log(A(T)/m!)≥−γm−o(m), and along a sequence of trees log(A(T)/m!)=−γm+o(m) if and only if ℓ=o(m).

(C) The cost of a degree-two vertex is not at most γ in general. Let B_{m,k} be the tree with m edges formed by a hub, m−2k leaves adjacent to the hub, and k legs of length two at the hub. There are absolute constants m_0 and C_1 such that for m≥m_0 and 1≤k≤m/10, |log(A(B_{m,k})/m!)+k·log 2| ≤ C_1·k²/m. Since γ≤1/2<log 2, no bound of the form log(A(T)/m!)≥−γn_2−κb−o(m) holds uniformly over trees.

## Reading of o(m)

The symbol o(m) is asymptotic for m→∞, as in (A). A real quantity X(T) attached to the members T of a family of trees (with or without further data) is o(m) if for every ε>0 there is M such that |X(T)|≤εm for all members with m≥M edges. The equivalence in (B) is asserted for every sequence of trees; no condition is imposed on how m varies along the sequence. An inequality with −o(m) or +o(m) holds up to an error of this kind.

The Statement above ends with (C). Attainment of the infimum in the definition of γ is part of the problem, as said in the definitions. Two further facts are remarks beside the Statement and not part of it; the proof shows both. The minimizer in the definition of γ is unique up to null sets (Section 2 of the proof). The sparsity condition in (A) cannot be dropped: for the path with m edges, F_v={0,m+1} for every v and Z={m+1}, no bijection is counted by N (Section 12 of the proof).
