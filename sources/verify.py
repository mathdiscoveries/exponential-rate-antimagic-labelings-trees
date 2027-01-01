"""Finite checks for the exponential rate of antimagic labelings of trees.

Offline, standard library only.  Exit status 0 only if every check passes.

  constants     exact rational enclosures of every decimal used in the proof
  trees         all trees on at most 8 vertices, direct count = leaf elimination
  conditioning  label/sum indicators for a random 4-subset of [8]
  coincidences  no edge set of a nonleaf is the edge set of an end with one edge deleted
  repair        donor swaps on small trees: local test = direct test, reversal
  obstructions  a path with dense lists, a star with Z eventually above Cm for each fixed C
  chains        chain records rebuild the labeling, owners are distinct
  spiders       leg counts at (20,2) and (100,1), scalar bounds at m = 100
  planted       deliberately wrong inputs are rejected
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import ceil, comb, factorial, log


def require(good, name):
    if not good:
        raise ValueError(name)


# ---------------------------------------------------------------- constants
def ln_bounds(n, terms=80):
    """Rational lower and upper bounds for log n, n >= 2."""
    x = Q(n - 1, n + 1)
    low = sum(2*x**(2*j + 1)/(2*j + 1) for j in range(terms))
    tail = 2*x**(2*terms + 1)/((2*terms + 1)*(1 - x*x))
    return low, low + tail


def poly_int(p, a, b):
    return sum(c*(Q(b)**(i + 1) - Q(a)**(i + 1))/(i + 1)
               for i, c in enumerate(p))


def poly_mul(p, q):
    out = [Q(0)]*(len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a*b
    return out


def constants():
    l2, l3, l4 = ln_bounds(2), ln_bounds(3), ln_bounds(4)
    dual = 3 + l3[0] - Q(8, 3)*l4[1]
    require(dual > Q(4018, 10000), 'gamma lower bound')
    # 2 * integral of D over [0,1] = 2 (1/2 - 1/4)
    require(2*(Q(1, 2) - Q(1, 4)) == Q(1, 2) and l2[0] > Q(1, 2),
            'gamma upper bound')
    # g_3 = s^2/2 on [0,1] and -3/2 + 3s - s^2 on [1,2], reflected on [2,3]
    left, mid = [Q(0), Q(0), Q(1, 2)], [Q(-3, 2), Q(3), Q(-1)]
    mass = 2*poly_int(left, 0, 1) + poly_int(mid, 1, 2)
    square = (2*poly_int(poly_mul(left, left), 0, 1)
              + poly_int(poly_mul(mid, mid), 1, 2))
    peak = sum(c*Q(3, 2)**i for i, c in enumerate(mid))
    require(mass == 1 and square == Q(11, 20) and peak == Q(3, 4), 'g_3')
    # D(3/4) = 3/4 - (log 4)/4
    kappa = square*(Q(3, 4) - l4[0]/4)/Q(3, 4)**2
    require(kappa < Q(395, 1000), 'kappa bound')
    # exp(-2/3) from above: 19 alternating terms, the last of even degree 18
    # and so positive
    e23 = sum(Q(-2, 3)**j/factorial(j) for j in range(19))
    require(e23 - Q(1, 6) < Q(3468, 10000), 'gain loss')
    require(Q(4018, 10000) - Q(3468, 10000) > Q(1, 20)
            and Q(4018, 10000) - Q(1, 4) > Q(1, 20), 'gain bracket')
    # comparison density F_0 = 1 + (2x-1)(2y-1)/2 : T F_0 on [0,1]
    tf0 = [Q(0), Q(3, 2), Q(-1), Q(1, 3)]
    require(sum(tf0) == Q(5, 6), 'comparison density')
    # spider constants
    require(Q(5, 9) + 3 + Q(5, 2) <= 7 and Q(5)/Q(14, 100) <= 40, 'spider')
    # the printed upper bounds are rounded upward
    kappa_up, loss_up = (ceil(x*10**6)/10**6 for x in (kappa, e23 - Q(1, 6)))
    print(f'constants: gamma > {float(dual):.6f}, kappa < {kappa_up:.6f}, '
          f'loss < {loss_up:.6f}')


# -------------------------------------------------------------------- trees
def adjacency(parent):
    adj = [[] for _ in parent]
    for i in range(1, len(parent)):
        adj[i].append(parent[i])
        adj[parent[i]].append(i)
    return adj


def canonical(parent):
    adj = adjacency(parent)

    def rooted(i, prev):
        return tuple(sorted(rooted(j, i) for j in adj[i] if j != prev))

    return min(rooted(v, -1) for v in range(len(parent)))


def all_trees(nmax):
    current = [(-1,)]
    for n in range(2, nmax + 1):
        unique = {}
        for p in current:
            for i in range(n - 1):
                unique.setdefault(canonical(p + (i,)), p + (i,))
        current = list(unique.values())
        yield n, current


def incidence(parent):
    """inc[v] = edges at v.  Edge i-1 joins i to parent[i]."""
    inc = [[] for _ in parent]
    for i in range(1, len(parent)):
        inc[i].append(i - 1)
        inc[parent[i]].append(i - 1)
    return inc


def direct_count(parent):
    inc, n, m = incidence(parent), len(parent), len(parent) - 1
    total = 0
    for lab in permutations(range(1, m + 1)):
        total += len({sum(lab[e] for e in s) for s in inc}) == n
    return total


def eliminate(parent):
    """Close vertices from the last to the first, one parent edge a time."""
    n, sums = len(parent), [0]*len(parent)

    def visit(i, free, seen):
        if i == 0:
            return int(not seen >> sums[0] & 1)
        total, choices = 0, free
        while choices:
            bit = choices & -choices
            choices ^= bit
            x = bit.bit_length() - 1
            value = sums[i] + x
            if seen >> value & 1:
                continue
            sums[parent[i]] += x
            total += visit(i - 1, free ^ bit, seen | 1 << value)
            sums[parent[i]] -= x
        return total

    return visit(n - 1, (1 << n) - 2, 0)


def check_tree(parent, value):
    require(direct_count(parent) == value, 'tree count')


def trees():
    sizes = []
    for n, shapes in all_trees(8):
        if n < 3:
            continue
        counts = []
        for p in shapes:
            a = eliminate(p)
            check_tree(p, a)
            counts.append(a)
        sizes.append((n, len(shapes), min(counts), max(counts)))
    require([s[1] for s in sizes] == [1, 2, 3, 6, 11, 23], 'tree census')
    print('trees (n, classes, min, max):', sizes)


# ------------------------------------------------------------- conditioning
def conditioning():
    """Labels x1..x4 in [8], a random 4-subset A, sums x1+x2 and x3+x4.

    Given the types of the four labels, count the sets A of those types with
    both sums outside A.  A sum above 8 is free, a sum equal to a label is
    decided by the type of that label, the rest follow sampling without
    replacement from the 4 other integers.
    """
    n, half = 8, 4
    subsets = [frozenset(c) for c in combinations(range(1, n + 1), half)]
    tally = Counter()
    for x in permutations(range(1, n + 1), 4):
        sums = {x[0] + x[1], x[2] + x[3]}
        small = {s for s in sums if s <= n}
        hits, fresh = small & set(x), small - set(x)
        total, good = Counter(), Counter()
        for a in subsets:
            types = tuple(v in a for v in x)
            total[types] += 1
            good[types] += not (sums & a)
        for types, count in total.items():
            rest = half - sum(types)          # members of A among 4 others
            require(count == comb(4, rest), 'type count')
            blocked = any(v in hits and t for v, t in zip(x, types))
            want = 0 if blocked else comb(4 - len(fresh), rest)
            require(good[types] == want, 'conditioning')
            tally['coincident' if hits else 'separate'] += 1
    require(tally['coincident'] and tally['separate'], 'conditioning cases')
    print('conditioning cases:', dict(tally))


# ------------------------------------------------------------- coincidences
def coincidences():
    """Edges at a nonleaf v never equal (edges at a vertex a) minus one."""
    tested = 0
    for n, shapes in all_trees(8):
        for p in shapes:
            inc = [frozenset(s) for s in incidence(p)]
            for a, edges in enumerate(inc):
                for e in edges:
                    for v in inc:
                        if len(v) >= 2:
                            require(v != edges - {e}, 'forced coincidence')
                            tested += 1
    print('forced coincidence patterns excluded:', tested)


# ------------------------------------------------------------------- repair
def path(n):
    return (-1,) + tuple(range(n - 1))


def spider_tree(leaves, legs):
    return ((-1,) + (0,)*legs + tuple(range(1, legs + 1)) + (0,)*leaves)


def repair_shapes():
    out = {}
    for n in range(3, 8):
        out[canonical(path(n))] = path(n)
    for legs in (1, 2):
        for leaves in range(1, 7 - 2*legs):
            t = spider_tree(leaves, legs)
            if len(t) <= 7:
                out[canonical(t)] = t
    return list(out.values())


def removal_order(edges, ends):
    """Remove leaf edges one at a time; finished endpoints for each edge."""
    left, order = list(edges), []
    while left:
        deg = Counter(v for e in left for v in ends[e])
        e = next(e for e in left if min(deg[v] for v in ends[e]) == 1)
        order.append((e, [v for v in ends[e] if deg[v] == 1]))
        left.remove(e)
    return order


def connected_sets(ends, m, size):
    for c in combinations(range(m), size):
        seen, grow = {c[0]}, True
        while grow:
            grow = False
            for e in c:
                if e not in seen and any(set(ends[e]) & set(ends[g])
                                         for g in seen):
                    seen.add(e)
                    grow = True
        if len(seen) == size:
            yield c


def valid(values, z):
    return z not in values and len(set(values)) == len(values)


def repair():
    stats = Counter()
    for parent in repair_shapes():
        inc, n, m = incidence(parent), len(parent), len(parent) - 1
        ends = [(i, parent[i]) for i in range(1, n)]
        plans = []
        for size in (1, 2, 3):
            for marked in connected_sets(ends, m, size):
                touched = {v for e in marked for v in ends[e]}
                free = [e for e in range(m) if not set(ends[e]) & touched]
                near = {e: set(inc[ends[e][0]]) | set(inc[ends[e][1]])
                        for e in free}
                order = removal_order(marked, ends)
                for donors in permutations(free, size):
                    if any(near[a] & near[b]
                           for a, b in combinations(donors, 2)):
                        continue
                    fixed = [v for v in range(n) if v not in touched and
                             all(v not in ends[d] for d in donors)]
                    kinds = {('pendant' if min(len(inc[v]) for v in ends[d])
                              == 1 else 'internal') for d in donors}
                    plans.append((touched, order, donors, fixed, kinds, size))
        for lab in permutations(range(1, m + 1)):
            base = [sum(lab[e] for e in s) for s in inc]
            for touched, order, donors, fixed, kinds, size in plans:
                kept = [base[v] for v in fixed]
                if len(set(kept)) < len(kept):
                    continue
                now, steps = list(lab), []
                for (e, done), d in zip(order, donors):
                    now[e], now[d] = now[d], now[e]
                    # values completed at this step, by vertex
                    steps.append([(v, sum(now[g] for g in inc[v]))
                                  for v in done + list(ends[d])])
                final = [sum(now[e] for e in s) for s in inc]
                back = list(now)
                for (e, _), d in reversed(list(zip(order, donors))):
                    back[e], back[d] = back[d], back[e]
                require(tuple(back) == lab, 'reversal')
                for v in fixed:
                    require(final[v] == base[v], 'protected sum')
                for site in touched:
                    completed, clash = set(kept), False
                    for new in steps:
                        for v, value in new:
                            for a in ((0, m + 1) if v == site else (0,)):
                                clash |= value + a in completed
                                completed.add(value + a)
                    direct = final + [final[site] + m + 1]
                    for z in range(m + 1, 2*m + 1):
                        accept = not clash and z not in completed
                        require(accept == valid(direct, z), 'local test')
                        for kind in kinds:
                            stats[size, kind, 'tried'] += 1
                            stats[size, kind, 'accepted'] += accept
    for size in (1, 2, 3):
        for kind in ('internal', 'pendant'):
            print(f'repair marks={size} donor={kind}:',
                  stats[size, kind, 'tried'], 'tried,',
                  stats[size, kind, 'accepted'], 'accepted')
    require(all(stats[1, k, 'accepted'] for k in ('internal', 'pendant')),
            'repair coverage')


# ------------------------------------------------------------- obstructions
def path_blocked(lab):
    m = len(lab)
    sums = [lab[0], lab[-1]] + [a + b for a, b in zip(lab, lab[1:])]
    lists = sums + [s + m + 1 for s in sums]
    require(not valid(lists, m + 1), 'path obstruction')


def star_blocked(lab, z):
    require(not valid([*lab, sum(lab)], z), 'star obstruction')


def obstructions():
    seen = 0
    for m in range(2, 8):
        for lab in permutations(range(1, m + 1)):
            path_blocked(lab)
            star_blocked(lab, m*(m + 1)//2)
            seen += 1
    print('obstruction controls: labelings tested', seen)


# ------------------------------------------------------------------- chains
def chain_list(parent):
    """Oriented maximal chains of edges linked through degree-two vertices."""
    inc = incidence(parent)
    link = {e: [] for e in range(len(parent) - 1)}
    for s in inc:
        if len(s) == 2:
            link[s[0]].append(s[1])
            link[s[1]].append(s[0])
    out, seen = [], set()
    for e in sorted(link):
        if e in seen or len(link[e]) == 2:
            continue
        chain, prev = [e], None
        while True:
            seen.add(chain[-1])
            step = [g for g in link[chain[-1]] if g != prev]
            if not step:
                break
            prev = chain[-1]
            chain.append(step[0])
        out.append(chain)
    require(len(seen) == len(link), 'chains cover')
    return out


def owners(m, succ):
    """Every alternative column and its sum have two other, distinct owners."""
    col = {j: i for i, j in succ.items()}
    total = {i + j: i for i, j in succ.items()}
    require(len(col) == len(succ), 'distinct columns')
    require(len(total) == len(succ), 'distinct sums')
    for i in succ:
        for j in col:
            if j == succ[i]:
                continue
            a, b = col[j], total.get(i + j, 'auxiliary')
            require(a != i and b != i and a != b, 'owners')


def chains():
    seen = 0
    for n, shapes in all_trees(7):
        if n < 3:
            continue
        m = n - 1
        for p in shapes:
            inc, cs = incidence(p), chain_list(p)
            deg = Counter(map(len, inc))
            many = sum(c for d, c in deg.items() if d >= 3)
            require(len(cs) == m - deg[2] == deg[1] + many - 1
                    and len(cs) <= 2*deg[1], 'chain number')
            for lab in permutations(range(1, m + 1)):
                if len({sum(lab[e] for e in s) for s in inc}) < n:
                    continue
                succ = {lab[a]: lab[b] for c in cs for a, b in zip(c, c[1:])}
                back = [0]*m
                for c in cs:
                    x = lab[c[0]]
                    for k, e in enumerate(c):
                        back[e] = x
                        x = succ.get(x)
                require(tuple(back) == lab, 'chain record')
                owners(m, succ)
                seen += 1
    print('chain records rebuilt:', seen)


# ------------------------------------------------------------------ spiders
def leg_tuples(m, k):
    total = 0
    for lab in permutations(range(1, m + 1), 2*k):
        x, y = lab[:k], lab[k:]                    # outer, inner labels
        hub = m*(m + 1)//2 - sum(x)
        sums = {a + b for a, b in zip(x, y)}
        total += (len(sums) == k and hub not in sums
                  and all(s > m or s in y for s in sums))
    return total


def check_spider(m, k, legs):
    require(eliminate(spider_tree(m - 2*k, k)) == legs*factorial(m - 2*k),
            'spider count')


def spiders():
    for m, k in ((4, 1), (5, 1), (6, 1), (6, 2), (7, 2), (7, 3), (8, 2)):
        check_spider(m, k, leg_tuples(m, k))
    for m, k in ((20, 2), (100, 1)):
        a = leg_tuples(m, k)
        ratio = Q(a*factorial(m - 2*k), factorial(m))
        err = abs(log(ratio) + k*log(2))*m/k**2
        require(err <= 40, 'spider error')
        print(f'spider (m,k)=({m},{k}): legs {a}, scaled error {err:.4f}')
    # fewest ordered pairs above the diagonal among m-2r remaining labels
    for m, r in ((9, 1), (10, 1), (11, 2)):
        low = min(sum(a + b > m for a in s for b in s)
                  for s in combinations(range(1, m + 1), m - 2*r))
        require(low == (m - 4*r)*(m - 4*r + 1)//2, 'pair minimum')
    m = 100
    for k in range(1, 11):
        for r in range(k):                         # r = k-1 is the last step
            p = Q((m - 4*r)*(m - 4*r + 1)//2 - m - r*m, m*m)
            require(p >= Q(7, 100) and p >= Q(1, 2) - Q(5*r + 1, m),
                    'conditional step')
        upper = (Q(k*(k - 1), 2*(m - k)) + k*(Q(1 + 2*k, m)
                                              + Q(2*k, m - 2*k)))
        lower = sum(Q(10*r + 2) for r in range(k))/(Q(14, 100)*m)
        require(upper <= Q(7*k*k, m) and lower <= Q(40*k*k, m),
                'scalar spider bound')
    print('spider scalar bounds hold at m=100, k=1..10')


# ------------------------------------------------------------------ planted
def planted():
    cases = [
        (check_tree, (path(5), 7), 'tree count'),
        (check_spider, (5, 1, 13), 'spider count'),
        (star_blocked, ((1, 2, 4), 6), 'star obstruction'),
        (owners, (5, {1: 4, 2: 3}), 'distinct sums'),
        (owners, (5, {1: 2, 3: 2}), 'distinct columns'),
    ]
    for test, args, name in cases:
        try:
            test(*args)
        except ValueError as error:
            require(str(error) == name, f'wrong rejection: {error}')
        else:
            raise ValueError('accepted planted ' + name)
    print('planted errors rejected:', len(cases))


if __name__ == '__main__':
    for step in (constants, trees, conditioning, coincidences, repair,
                 obstructions, chains, spiders, planted):
        step()
    print('ALL CHECKS PASSED')
