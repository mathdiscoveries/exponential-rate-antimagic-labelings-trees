"""Finite computations beside the theorems on antimagic labelings of trees.

constants() gives one-sided rational bounds that confirm the decimal numbers of
Proposition 2, "Constants", and of the proof of the linear bound. No proof in the
paper or in Lean depends on this program. The rest illustrates the theorems.

variational() solves the equations a(x) q(x) = 1, h = 1/(1 + C_a) of the
minimizer in floating point by a damped fixed point iteration on n cells.
Its value of gamma is an approximation, not a bound.

small_trees() lists all trees with 2 <= m <= TREES edges, one from each
isomorphism class, and counts the antimagic labelings of each by a search
over all orders of the labels that stops at the first repeated final sum.
path_count() does the same for paths with at most PATHS edges.

spider_share() computes the exact fraction A(B_{m,k})/m! for k = 1, 2 from the
labels of the legs alone, by the criterion in the proof of the theorem on
B_{m,k}. It needs that the sum at the hub always exceeds 2m, which holds in
all calls below. For (m,k) = (7,1), (8,1) and (8,2) it is compared with the
direct count.
"""
# Standard Library
from fractions import Fraction as Q
from math import exp, factorial, log

# First Party
from ouropen_emit import Emitter

TREES = 8
PATHS = 10


def log_bounds(n, terms=80):
    """Rational lower and upper bounds for log n, n >= 2."""
    x = Q(n - 1, n + 1)
    low = sum(2 * x**(2 * j + 1) / (2 * j + 1) for j in range(terms))
    return low, low + 2 * x**(2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))


def exp_upper(x, terms=30):
    """An upper bound for e^-x, 0 < x < 1, from the alternating series."""
    term, total = Q(1), Q(0)
    for j in range(2 * terms + 1):
        total += term
        term *= -x / (j + 1)
    return total


def constants():
    """Return a dictionary of rational bounds; main() has the thresholds."""
    l2, l3, l4 = log_bounds(2), log_bounds(3), log_bounds(4)
    peak = Q(3, 4) - Q(1, 4) * l4[0]  # an upper bound for D(3/4)
    top = exp_upper(Q(2, 3)) - Q(1, 6)
    return dict(gamma_low=3 + l3[0] - Q(8, 3) * l4[1],
                kappa_high=Q(11, 20) * peak / Q(9, 16),
                bracket=top, log2_low=l2[0])


def variational(n, steps=400):
    """Return (gamma, max t, I, t at the points s = 0, 1/n, ..., 2)."""
    # Values of a at midpoints (i + 1/2)/n; sums of two midpoints are
    # (i + j + 1)/n, so h is needed at the points k/n only.
    a = [1.0] * n
    for _ in range(steps):
        conv = [0.0] * (2 * n)
        for i, x in enumerate(a):
            for j, y in enumerate(a):
                conv[i + j + 1] += x * y / n
        h = [1 / (1 + c) for c in conv] + [1.0]
        q = [sum(a[j] * h[i + j + 1] for j in range(n)) / n for i in range(n)]
        gap = max(abs(x * y - 1) for x, y in zip(a, q))
        a = [(x / y)**.5 for x, y in zip(a, q)]
        if gap < 1e-13:
            break
    t = [1 - x for x in h]
    # Trapezoid rule on [0, 2]; log h vanishes at both ends.
    gamma = 1 + 2 * sum(map(log, a)) / n + sum(map(log, h)) / n
    ent = sum(f * log(f) for i in range(n) for j in range(n)
              for f in [a[i] * a[j] * h[i + j + 1]]) / n**2
    return gamma, max(t), ent, t


def extrapolated(n):
    """Extrapolate from n and 2n as if the error were c/n^2 (not proved)."""
    rough, fine = variational(n), variational(2 * n)
    best = [y + (y - x) / 3 for x, y in zip(rough[:3], fine[:3])]
    return best, fine


def canonical(adj):
    """A canonical form of a tree, from its centre or centres."""
    left = {v: len(n) for v, n in enumerate(adj)}
    layer = [v for v in left if left[v] <= 1]
    alive = set(left)
    while len(alive) > 2:
        alive -= set(layer)
        nxt = []
        for v in layer:
            for w in adj[v]:
                if w in alive:
                    left[w] -= 1
                    if left[w] == 1:
                        nxt.append(w)
        layer = nxt

    def code(v, parent):
        return tuple(sorted(code(w, v) for w in adj[v] if w != parent))

    return min(code(v, -1) for v in alive)


def trees(most):
    """Yield (m, edges), one tree of each isomorphism class, 2 <= m <= most."""
    level = [[(0, 1)]]
    for m in range(2, most + 1):
        seen = {}
        for edges in level:
            for v in range(m):
                new = edges + [(v, m)]
                adj = [[] for _ in range(m + 1)]
                for x, y in new:
                    adj[x].append(y)
                    adj[y].append(x)
                seen.setdefault(canonical(adj), new)
        level = list(seen.values())
        for edges in level:
            yield m, edges


def count(edges):
    """The number of antimagic labelings, by a search with early stops."""
    m = len(edges)
    last = {}
    for i, (x, y) in enumerate(edges):
        last[x] = last[y] = i
    done = [tuple(v for v in e if last[v] == i) for i, e in enumerate(edges)]
    sums = [0] * (m + 1)

    def go(i, free, used):
        if i == m:
            return 1
        x, y = edges[i]
        total = 0
        for lab in range(1, m + 1):
            if not free >> lab & 1:
                continue
            sums[x] += lab
            sums[y] += lab
            now = used
            for v in done[i]:
                bit = 1 << sums[v]
                if now & bit:
                    break
                now |= bit
            else:
                total += go(i + 1, free ^ 1 << lab, now)
            sums[x] -= lab
            sums[y] -= lab
        return total

    return go(0, (1 << m + 1) - 2, 0)


def small_trees():
    """Return rows (m, leaves, count, is path) for all small trees."""
    rows = []
    for m, edges in trees(TREES):
        deg = [0] * (m + 1)
        for x, y in edges:
            deg[x] += 1
            deg[y] += 1
        rows.append((m, deg.count(1), count(edges), max(deg) == 2))
    return rows


def path_count(m):
    return count([(i, i + 1) for i in range(m)])


def spider(m, k):
    """The edges of B_{m,k}, hub 0."""
    inner = [(0, j) for j in range(1, m - k + 1)]
    return inner + [(j, m - k + j) for j in range(1, k + 1)]


def spider_share(m, k):
    """A(B_{m,k})/m! for k = 1, 2 if the hub sum exceeds 2m."""
    if k == 1:
        good = sum(1 for y in range(1, m + 1)
                   for x in range(max(1, m - y + 1), m + 1) if x != y)
        return Q(good, m * (m - 1))
    good = 0
    for y in range(1, m + 1):
        for z in range(1, m + 1):
            if y == z:
                continue
            xs = [x for x in range(1, m + 1)
                  if x != y and x != z and (x + y > m or x + y == z)]
            ws = [w for w in range(1, m + 1)
                  if w != y and w != z and (w + z > m or w + z == y)]
            good += len(xs) * len(ws)
            one, two = set(xs), set(ws)
            good -= sum(1 for x in one if x in two)
            good -= sum(1 for x in one if x + y - z in two and y != z)
    return Q(good, m * (m - 1) * (m - 2) * (m - 3))


def main():
    out = Emitter()
    con = constants()
    out.check('gamma > 0.4018', con['gamma_low'] > Q(4018, 10000))
    out.check('kappa < 0.395', con['kappa_high'] < Q(395, 1000))
    out.check('e^(-2/3) - 1/6 < 0.3468', con['bracket'] < Q(3468, 10000))
    out.check('log 2 > 1/2', con['log2_low'] > Q(1, 2))
    (gamma, top, ent), _ = extrapolated(40)
    out.check('gamma lies in the proved range', .4018 < gamma < .5)
    out.emit('gamma', round(gamma, 4), tex=f'{gamma:.4f}')
    out.emit('tmax', round(top, 3), tex=f'{top:.3f}')
    out.emit('ent', round(ent, 3), tex=f'{ent:.3f}')
    out.emit('base', round(exp(-gamma), 4), tex=f'{exp(-gamma):.4f}')
    rows = small_trees()
    out.emit('treem', TREES, tex=str(TREES),
             note='input_param: most edges of the listed trees')
    out.emit('treenum', len(rows), tex=str(len(rows)))
    for m in range(2, TREES + 1):
        least = min(r[2] for r in rows if r[0] == m)
        out.check(f'only the path is least, m = {m}',
                  [r[3] for r in rows if r[0] == m and r[2] == least]
                  == [True])
    out.emit('pathm', PATHS, tex=str(PATHS),
             note='input_param: most edges of the listed paths')
    known = {r[0]: r[2] for r in rows if r[3]}
    for m in range(3, PATHS + 1):
        a = known.get(m) or path_count(m)
        rate = abs(log(a / factorial(m))) / m
        out.emit(f'path{m}', a)
        out.emit(f'rate{m}', round(rate, 3), tex=f'{rate:.3f}')
    # The path with 5 edges against -5 gamma + 1/10. Oakwood's enclosure of
    # e^-gamma gives gamma < 0.4224284.
    low, high = log(known[5] / factorial(5)), -5 * .4224284 + .1
    out.check('the error term is needed for m = 5',
              low < -2.014 < -2.013 < high)
    out.emit('lognum', -2.014, tex='-2.014')
    out.emit('linnum', -2.013, tex='-2.013')
    for m, k in ((7, 1), (8, 1), (8, 2)):
        out.check(f'leg count of B_({m},{k})',
                  spider_share(m, k) == Q(count(spider(m, k)), factorial(m)))
    for m, k in ((100, 1), (100, 2)):
        gap = m * abs(log(spider_share(m, k)) + k * log(2)) / k**2
        out.check(f'the bound 40 k^2/m, k = {k}', gap <= 40)
    out.save()


if __name__ == '__main__':
    main()
