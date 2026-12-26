#!/usr/bin/env python3
"""Compare full and reduced basket MOT, certify prices, and time HiGHS.

Run: nice -n 15 python3 -B -W error verify/verify_basket_collapse.py
Requires NumPy and SciPy. All LP data are integers. Probability variables
are in units of 1/TOTAL. The timer covers linprog only. The independent
rational checks fail closed if reconstruction or optimality fails.
"""
import platform
from fractions import Fraction
from itertools import product
from random import Random
from statistics import median
from time import perf_counter_ns
from typing import NamedTuple

import numpy as np
import scipy
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

SEED, CASES, REPEATS = 20261226, 32, 5
N, M = 128, 16
TOTAL = N * M
Y = (0, M, 2 * M)


class Market(NamedTuple):
    x: list       # two sorted initial atoms per asset
    mu: list      # initial masses in integer units
    nu: list      # terminal masses on Y in integer units
    w: list
    strike: int


def market(rng, d):
    """Mix two distinct conditional laws on Y. Their means are the X atoms."""
    x, mu, nu = [], [], []
    for k in rng.sample(range(16, N - 15), d):
        while True:
            rows = []
            for _ in range(2):
                a, b = sorted(rng.sample(range(1, M), 2))
                rows.append((a, b - a, M - b))
            means = sorted(r[1] + 2 * r[2] for r in rows)
            if means[0] < means[1]:
                break
        lo, hi = sorted(rows, key=lambda r: r[1] + 2 * r[2])
        x.append(means)
        mu.append((k * M, (N - k) * M))
        nu.append(tuple(k * l + (N - k) * h for l, h in zip(lo, hi)))
    w = [rng.randint(1, 8) for _ in range(d)]
    return Market(x, mu, nu, w, rng.randint(10, 22) * sum(w))


def quantiles(masses):
    """Yield lengths and atom indices of all common quantile intervals."""
    cuts = [tuple(np.cumsum(row).tolist()) for row in masses]
    ends = sorted({0}.union(*cuts))
    for left, right in zip(ends, ends[1:]):
        yield right - left, [sum(c <= left for c in cs) for cs in cuts]


def payoff(m, indices):
    return max(0, sum(w * Y[j] for w, j in zip(m.w, indices)) - m.strike)


def static_price(m):
    # The common terminal quantile maximizes the call without row constraints.
    return Fraction(sum(n * payoff(m, j) for n, j in quantiles(m.nu)), TOTAL)


class LP:
    """Maximize c*x subject to A*x=b, x>=0."""
    def __init__(self, n):
        self.c = [0] * n
        self.b, self.entries = [], []

    def equation(self, terms, rhs):
        self.entries.extend((len(self.b), j, a) for j, a in terms if a)
        self.b.append(rhs)

    def matrix(self):
        i, j, a = zip(*self.entries)
        return coo_matrix((a, (i, j)), shape=(len(self.b), len(self.c))).tocsc()

    def certify(self, result):
        # HiGHS minimized -c*x. Reverse the sign of equality multipliers.
        def rational(t):
            return Fraction(float(t)).limit_denominator(10**6)

        x = [rational(t) for t in result.x]
        u = [rational(-t) for t in result.eqlin.marginals]
        ax, atu = [0] * len(u), [0] * len(x)
        for i, j, a in self.entries:
            ax[i] += a * x[j]
            atu[j] += a * u[i]
        primal = sum(a * z for a, z in zip(self.c, x))
        dual = sum(b * z for b, z in zip(self.b, u))
        if (min(x) < 0 or ax != self.b or primal != dual or
                any(at < c for at, c in zip(atu, self.c))):
            raise ArithmeticError("Invalid rational primal/dual certificate")
        return primal / TOTAL


def full(m):
    """All paths, including every possible initial coupling."""
    d = len(m.w)
    if d > 3:
        raise ValueError("Full enumeration is limited to three assets")
    xs = list(product(range(2), repeat=d))
    ys = list(product(range(len(Y)), repeat=d))
    paths = list(product(xs, ys))
    lp = LP(len(paths))
    lp.c = [payoff(m, y) for x, y in paths]
    for i in range(d):
        for a, n in enumerate(m.mu[i]):
            lp.equation(((j, 1) for j, (x, _) in enumerate(paths) if x[i] == a), n)
        for a, n in enumerate(m.nu[i]):
            lp.equation(((j, 1) for j, (_, y) in enumerate(paths) if y[i] == a), n)
        for r, x in enumerate(xs):
            lp.equation(((r * len(ys) + j, Y[y[i]] - m.x[i][x[i]])
                         for j, y in enumerate(ys)), 0)
    return lp


def reduced(m):
    rows = list(quantiles(m.mu))
    R, d, h = len(rows), len(m.w), len(Y)
    lp = LP(R + 2 * R * d * h)

    def p(r, i, e, j):
        return R + ((r * d + i) * 2 + e) * h + j

    for r, (n, idx) in enumerate(rows):
        lp.c[r] = -m.strike
        for i, w in enumerate(m.w):
            for j, y in enumerate(Y):
                lp.c[p(r, i, 1, j)] = w * y
            for e in range(2):
                mass = [(p(r, i, e, j), 1) for j in range(h)]
                lp.equation(mass + [(r, 1 - 2 * e)], (1 - e) * n)
            lp.equation(((p(r, i, e, j), y) for e in range(2)
                         for j, y in enumerate(Y)), n * m.x[i][idx[i]])
    for i in range(d):
        for j, n in enumerate(m.nu[i]):
            lp.equation(((p(r, i, e, j), 1) for r in range(R) for e in range(2)), n)
    return lp


def solve(lp, repeats=1):
    A, b, c = lp.matrix(), np.array(lp.b), -np.array(lp.c)
    times = []
    for _ in range(repeats):
        start = perf_counter_ns()
        result = linprog(c, A_eq=A, b_eq=b, method="highs-ds")
        times.append(perf_counter_ns() - start)
        if not result.success:
            raise RuntimeError(result.message)
        price = lp.certify(result)
        if abs(-result.fun / TOTAL - float(price)) >= 1e-11:
            raise ArithmeticError("Solver value differs from exact certificate")
    return price, -result.fun / TOTAL, median(times)


def main():
    print(platform.system(), platform.machine(), "Python", platform.python_version(),
          "NumPy", np.__version__, "SciPy", scipy.__version__, "seed", SEED)
    rng = Random(SEED)
    worst = 0.0
    examples = []
    for trial in range(1, 10001):
        m = market(rng, 3)
        v, vf, _ = solve(full(m))
        u, uf, _ = solve(reduced(m))
        if v != u or abs(vf - uf) >= 1e-11:
            raise ArithmeticError((trial, v, u, vf, uf))
        if v < static_price(m):
            examples.append(m)
            worst = max(worst, abs(vf - uf))
            if len(examples) == CASES:
                break
    else:
        raise RuntimeError("Insufficient binding cases")
    print("trials", trial, "binding", CASES, "max absolute difference", worst,
          "exact difference 0")
    print("median of", REPEATS, "linprog calls, excluding assembly and certificates")
    print("d rows full_cols cols eqs exact_value static_value reduced_ns full_ns")
    for d in (3, 5, 10, 20):
        if d == 3:
            m = examples[0]
        else:
            # Select the first binding draw before starting the timed runs.
            for _ in range(1000):
                m = market(rng, d)
                if solve(reduced(m))[0] < static_price(m):
                    break
            else:
                raise RuntimeError("No binding benchmark case")
        lp = reduced(m)
        value, _, elapsed = solve(lp, REPEATS)
        full_time = "-"
        if d == 3:
            other, _, full_time = solve(full(m), REPEATS)
            if other != value:
                raise ArithmeticError("Timing case mismatch")
        print(d, len(list(quantiles(m.mu))), 6**d, len(lp.c), len(lp.b),
              value, static_price(m), elapsed, full_time)


if __name__ == "__main__":
    main()
