#!/usr/bin/env python3
"""Exact checks for Joint Interbank and Fire-Sale Contagion. Python 3.9+, stdlib.

Run without arguments for the full replication. No data files or network access.
The optimizer uses default sets, including sets whose complement would itself
prefer to default. Such a set certifies a bad outcome by the sub-box argument.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt
from random import Random
from typing import NamedTuple

ZERO, ONE = F(0), F(1)
CAP = F(4, 3)


def check(ok, context):
    if not ok:
        raise AssertionError(context)


class Network(NamedTuple):
    L: list                  # debtor rows
    cash: list
    outside: list
    q: list                  # banks by assets
    curves: list             # (discount, volume at floor, shape)
    a: F
    b: F


def price(curve, volume):
    gamma, scale, shape = curve
    x = min(ONE, F(volume, scale))
    loss = {'linear': x, 'step': F(x > 0), 'square': x*x,
            'cliff': F(x >= F(1, 2))}[shape]
    return 1 - gamma * loss


def balances(net):
    L, cash, outside, q, curves, a, b = net
    n = len(L)
    c = [sum(row) + d for row, d in zip(L, outside)]
    incoming = list(map(sum, zip(*L)))
    check(0 <= a <= 1 and 0 <= b <= 1, net)
    check(all(0 <= g <= 1 and v > 0 for g, v, _ in curves), net)
    for i in range(n):
        check(L[i][i] == 0 and len(q[i]) == len(curves)
              and min(L[i] + q[i] + [cash[i], outside[i]]) >= 0
              and c[i] <= cash[i] + sum(q[i]) + incoming[i], net)
    return c, incoming


def marked(net, D, i):
    return net.cash[i] + sum((h * price(net.curves[k], sum(net.q[j][k] for j in D))
                              for k, h in enumerate(net.q[i]) if h), ZERO)


def pair(net):
    """Solve singleton and joint tests directly. Return joint and both orders."""
    c, incoming = balances(net)
    a, b = net.a, net.b
    h = [max(ZERO, c[i] - incoming[i] - marked(net, [i], i)) for i in (0, 1)]
    w = [marked(net, [0, 1], i) for i in (0, 1)]
    p = [F(net.L[i][1-i], c[i]) if c[i] else ZERO for i in (0, 1)]
    det = 1 - b*b*p[0]*p[1]
    if not det and a:
        # An arbitrarily small extra first transfer precludes joint default.
        return (sum(h),) * 3
    den = det + a*b*p[0]*p[1]
    u = [a*p[1-i]/den if den else ZERO for i in (0, 1)]
    t = [(c[i]*det/den if den else c[i]) - w[i] - u[i]*w[1-i] for i in (0, 1)]
    joint = sum(h) + max(ZERO, min((t[i] - h[i] - u[i]*h[1-i]) / max(ONE, u[i])
                                   for i in (0, 1)))
    orders = []
    for i, j in ((0, 1), (1, 0)):
        # The other test may pass for free even when its slope is zero.
        first = t[i]
        if t[j] <= 0:
            first = ZERO
        elif u[j]:
            first = min(first, t[j]/u[j])
        orders.append(max(first, h[i]) + h[j])
    return joint, *orders


def dot(x, y):
    return sum((a*b for a, b in zip(x, y) if a and b), ZERO)


def solve(matrix, rhs):
    """Gauss-Jordan elimination with several right hand sides."""
    rows = [m + r for m, r in zip(matrix, rhs)]
    n = len(rows)
    for i in range(n):
        # I - b Q_D is a nonsingular M-matrix for b < 1.
        pivot = rows[i][i]
        check(pivot > 0, rows)
        rows[i] = [v/pivot for v in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                rows[j] = [v - rows[j][i]*w for v, w in zip(rows[j], rows[i])]
    return [r[n:] for r in rows]


def tests(net):
    """Each D has a disjunction of rows coeff.s >= threshold."""
    c, incoming = balances(net)
    n = len(c)
    I = range(n)
    a, b = net.a, net.b
    check(b < 1, 'General solver requires b < 1')
    Q = [[F(net.L[j][i], c[j]) if c[j] else ZERO for j in I] for i in I]
    result = {}
    for mask in range(1, 1 << n):
        D = tuple(i for i in I if mask >> i & 1)
        cash = [marked(net, D, i) for i in D]
        full = [incoming[i] - sum(net.L[j][i] for j in D) for i in D]
        matrix = [[F(i == j) - b*Q[i][j] for j in D] for i in D]
        rhs = [[a*x + b*y] + [a*int(i == j) for j in I]
               for i, x, y in zip(D, cash, full)]
        payments = solve(matrix, rhs)
        rows = []
        for i, x, y in zip(D, cash, full):
            receipts = [dot([Q[i][j] for j in D], col) for col in zip(*payments)]
            coeff = [v + int(i == j) for j, v in enumerate(receipts[1:])]
            rows.append((coeff, c[i] - x - y - receipts[0]))
        result[D] = rows
    return result


def sequential(n, clauses):
    """The first member of D to receive funds must break D unaided."""
    needs = {}
    for D, rows in clauses.items():
        for j in D:
            needs[D, j] = (ZERO if any(t <= 0 for _, t in rows)
                           else min(t/v[j] for v, t in rows if v[j]))
    totals = []
    for order in permutations(range(n)):
        s = [ZERO]*n
        for D in clauses:
            j = next(i for i in order if i in D)
            s[j] = max(s[j], needs[D, j])
        totals.append(sum(s))
    return totals


def relaxation(n, constraints):
    """Minimize sum(s) over s >= 0 and the selected linear inequalities.

    Dual simplex with Bland's rule. Each basic slack is constant + row.z
    in the current nonbasic variables z. Start with all slacks basic.
    """
    basic = {n+i: [-t] + v for i, (v, t) in enumerate(constraints)}
    free = [-1] + list(range(n))
    cost = [ZERO] + [ONE]*n
    while True:
        leave = min((i for i, row in basic.items() if row[0] < 0), default=None)
        if leave is None:
            s = [basic[i][0] if i in basic else ZERO for i in range(n)]
            check(cost[0] == sum(s) and all(dot(v, s) >= t for v, t in constraints), s)
            return s
        row = basic.pop(leave)
        k = min((j for j in range(1, n+1) if row[j] > 0),
                key=lambda j: (cost[j]/row[j], free[j]))
        pivot = [-x/row[k] for x in row]
        pivot[k] = ONE/row[k]
        for r in [cost] + list(basic.values()):
            if r[k]:
                mult, r[k] = r[k], ZERO
                r[:] = [x + mult*y for x, y in zip(r, pivot)]
        basic[free[k]], free[k] = pivot, leave


def general(net):
    """Branch only on a disjunction violated at a relaxation optimum."""
    n = len(net.L)
    clauses = tests(net)
    orders = sequential(n, clauses)
    best = min(orders)
    base = [rows[0] for D, rows in clauses.items() if len(D) == 1]
    pending = [base]
    while pending:
        constraints = pending.pop()
        s = relaxation(n, constraints)
        if sum(s) >= best:
            continue
        for rows in reversed(clauses.values()):
            if all(dot(v, s) < t for v, t in rows):
                pending.extend(constraints + [r] for r in rows)
                break
        else:
            best = sum(s)
    return (best, *orders)


def vertex_check(net, joint):
    """Independent LP check for the reported sample maxima, by active sets."""
    n = len(net.L)
    clauses = [rows for rows in tests(net).values() if all(t > 0 for v, t in rows)]
    planes = [([F(i == j) for i in range(n)], ZERO) for j in range(n)]
    planes.extend(r for rows in clauses for r in rows)
    found = False
    for active in combinations(planes, n):
        mat = [v+[t] for v, t in active]
        for i in range(n):
            j = next((j for j in range(i, n) if mat[j][i]), None)
            if j is None:
                break
            mat[i], mat[j] = mat[j], mat[i]
            mat[i] = [x/mat[i][i] for x in mat[i]]
            for j in range(n):
                if j != i:
                    mat[j] = [x-mat[j][i]*y for x, y in zip(mat[j], mat[i])]
        else:
            s = [row[-1] for row in mat]
            if min(s) >= 0 and all(any(dot(v, s) >= t for v, t in rows) for rows in clauses):
                check(sum(s) >= joint, (net, s))
                found |= sum(s) == joint
    check(found, net)


def loop(a, b, r):
    return Network([[0, 1], [r, 0]], [0, 0], [0, 0], [[1-r], [0]],
                   [(1-b, 1-r or ONE, 'linear')], a, b)


def witnesses(a, b):
    k = a/(1-b*(b-a))
    g = 1-b
    r = a/(1-b*b+a)
    loss = g*(1-r)
    for t, expected in [(k, (g*(1-k+k*k), g, g)),
                        (r, (loss, loss, (1+k)*loss))]:
        net = loop(a, b, t)
        check(pair(net) == general(net) == expected, (net, expected))
    return k


def examples():
    for a, b in product((F(j, 20) for j in range(21)), (F(j, 20) for j in range(20))):
        witnesses(a, b)
    print('Both families: 420 recovery pairs, including endpoints a=0, a=1 and b=0')
    examples = [
        (loop(F(1, 2), F(1, 2), F(1, 2)), F(3, 8), F(1, 2)),
        (Network([[0, 1, 1], [1, 0, 1], [1, 1, 0]], [0]*3, [0]*3,
                 [[], [], []], [], ONE, ZERO), F(5, 2), F(3)),
    ]
    for n in (3, 4):
        L = [[0]*n for _ in range(n)]
        for j in (1, 2):
            L[j][0], L[0][j] = 2, 1
        cash, outside = [0]*n, [0]*n
        if n == 4:
            cash[3] = L[3][0] = outside[0] = 1
        q = [[int(i in (1, 2))] for i in range(n)]
        examples.append((Network(L, cash, outside, q, [(ONE, 1, 'step')], ONE, ZERO),
                         F(2), F(3)))
    for net, joint, seq in examples:
        j, *orders = general(net)
        check((j, min(orders)) == (joint, seq), (net, j, orders))
        print('n=%d assets=%d joint=%s best=%s factor=%s orders=%s' %
              (len(net.L), len(net.curves), j, seq, seq/j, ','.join(map(str, orders))))
    # Sharpness at the asset floor and the surplus-holdings counterexample.
    for h in (1, 2):
        net = Network([[0, 0], [0, 0]], [0, 0], [1, 0], [[h], [0]],
                      [(F(1, 2), 1, 'step')], ZERO, ZERO)
        check(pair(net) == general(net) == (1-F(h, 2),)*3, net)
    for u in (F(1, 10), F(1, 1000)):
        net = Network([[0, 1], [u, 0]], [1-u, 0], [0, 1-u], [[], []], [], ZERO, ZERO)
        check(pair(net) == general(net) == (u, u, ONE), net)
    for a in (ZERO, ONE):
        closed = Network([[0, 1], [1, 0]], [0, 0], [0, 0], [[], []], [], a, ONE)
        check(pair(closed) == (1-a,)*3, closed)


def draw(rng, n):
    def pick(m):
        return int(m*rng.random())

    I = range(n)
    L = [[pick(10) if i != j else 0 for j in I] for i in I]
    outside = [pick(5) if pick(3) else 0 for _ in I]
    cash, q = [], []
    for i in I:
        gap = max(0, sum(L[i]) + outside[i] - sum(row[i] for row in L))
        total = gap + (pick(6) if pick(3) == 0 else 0)
        e = pick(total+1) if pick(2) else 0
        first = pick(total-e+1)
        cash.append(e)
        q.append([first, total-e-first])
    shapes = ['linear', 'step', 'square', 'cliff']
    curves = [(F(pick(11), 10), 1+pick(max(1, sum(col))), shapes[pick(4)])
              for col in zip(*q)]
    return Network(L, cash, outside, q, curves, F(pick(21), 20), F(pick(20), 20))


def experiment(n, count):
    rng = Random(4100+n)
    positive = strict = over = 0
    peak = ZERO
    for index in range(count):
        net = draw(rng, n)
        vals = pair(net) if n == 2 else general(net)
        if n == 2 and index < 500:
            check(vals == general(net), (net, vals))
        j, seq = vals[0], min(vals[1:])
        check(0 <= j <= seq and (j > 0 or seq == 0), (net, vals))
        check_bounds(net, j)
        if n == 2:
            check(3*seq <= 4*j, (net, vals))
            if not any(g for g, _, _ in net.curves):
                check(j == seq, (net, vals))
        if j:
            positive += 1
            strict += seq > j
            over += 3*seq > 4*j
            if seq/j > peak:
                peak, winner, sample = seq/j, (index, j, seq), net
    check(positive > 0, 'No positive joint costs')
    vertex_check(sample, winner[1])
    if n == 3:
        check(winner == (249, F(1497, 914), F(2517, 914)), winner)
        clauses = tests(sample)
        rows = [tuple(415*x for x in v+[t]) for v, t in clauses[0, 1, 2]]
        check(rows == [(421, 144, 24, 1525), (64, 457, 256, F(4341, 2)),
                       (384, 252, 457, 573)], rows)
        check(clauses[0, 1][0][1] == F(517, 160), clauses)
    if n == 4:
        check(winner == (113, F(74629, 10010), F(1593649, 154154)), winner)
    print(n, count, positive, strict, over, peak,
          'peak index and costs:', *winner, flush=True)
    return (positive, strict, over, peak)


def constant_parts(a, b):
    """Return N, D, R with c* = N / (D + 2 sqrt(R))."""
    if b == 1:
        return 1-a, F(2), ZERO
    z = b*(b-a)
    lam, nu = b*z, 1-b-z
    if lam <= nu:
        return 1-b*b, 2*(1-z), ZERO
    if nu*(1-a*b)**2 <= lam*(1-a)**2:
        return (1-a)*(1-a*b), 2-a-a*b, ZERO
    return (1-b)**2*(1+b), lam+nu, lam*nu


def check_bounds(net, joint):
    # Check both hedges, including Phase II, without floating point.
    N, D, R = constant_parts(net.a, net.b)
    short = [max(0, sum(row)+d-e) for row, d, e in zip(net.L, net.outside, net.cash)]
    W = sum(max(0, r-sum(q)) for r, q in zip(short, net.q))
    gross = sum(g*sum(col) for (g, _, _), col in zip(net.curves, zip(*net.q)))
    clipped = max((g for g, _, _ in net.curves), default=ZERO)*(sum(short)-W)
    x = joint-min(gross, clipped)
    if x > 0:
        margin = N*W - D*x
        check(margin >= 0 and margin**2 >= 4*x*x*R, net)


def cstar(a, b):
    N, D, x = constant_parts(a, b)
    root = F(isqrt(x.numerator), isqrt(x.denominator))
    check(root*root == x, 'Irrational Phase II value outside the rational table')
    return N/(D+2*root)


def policy():
    print('Scenario | a | b | gamma | c* | ceiling | kappa | family factor')
    for name, ar, br, gr in [
            ('Zero recovery', 0, 0, 0), ('Severe FDIC resolution', 50, 50, 50),
            ('Moderate stress', 75, 80, 20), ('Repo-backed interbank', 70, 95, 5),
            ('High collateral', 95, 98, 2), ('Severe fire sale', 75, 80, 60)]:
        a, b, gamma = (F(x, 100) for x in (ar, br, gr))
        c = cstar(a, b)
        k = witnesses(a, b)
        ratio = 1/(1-k+k*k)
        check(ratio <= CAP and (gamma >= 1-b or ratio == 1), name)
        print(name, a, b, gamma, c, max(gamma, c), k, ratio, sep=' | ')


if __name__ == '__main__':
    examples()
    policy()
    print('n draws positive strict above-4/3 maximum')
    expected = {
        (2, 60000): (52183, 16374, 0, CAP),
        (3, 2000): (1942, 1268, 7, F(839, 499)),
        (4, 1000): (993, 835, 3, F(7968245, 5746433)),
    }
    for (size, trials), row in expected.items():
        check(experiment(size, trials) == row, ('replication mismatch', size))
    print('All checks passed.')
