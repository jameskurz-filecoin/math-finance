#!/usr/bin/env python3
"""Checks for the section on solvent networks with outside assets and outside creditors.

  python3 verify_unbalanced.py          exact identities, Bernstein certificate, exact clearing, fast sampling
  python3 verify_unbalanced.py --full   also the optimized searches

A reduced network has e_i + r_i = c_i. It is stored as (L, inv) with inv_i = 1/c_i, and inv_i = 0 is
the limit of an infinite outside book. Order costs are computed only for reduced networks. For a
network with surplus the hypothetical payments behind an order program can exceed the debts, and
the resulting "costs" can be too small (see surplus_example). Such networks are reduced first.
"""
import math
import os
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from multiprocessing import Pool

for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(key, '1')
import numpy as np
import sympy as sp
from scipy.optimize import minimize

np.seterr(all='ignore')     # Accelerate raises spurious flags. NaN is caught by the finite checks.


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check(ok, msg):
    require(ok, msg)
    print('ok:', msg, flush=True)


def peak(values):
    """Maximum that refuses NaN."""
    v = np.asarray(list(values), dtype=float)
    if not np.isfinite(v).all():
        raise SystemExit('FAIL: a check produced a value that is not finite')
    return float(v.max())


# ---------------------------------------------------------------- constants

def c_bal(a, b):
    return (1 - b * b) / (2 * (1 - b * b + a * b))


def c_three(a, b):
    return (1 - a) * (1 - a * b) / (2 - a - a * b)


def phase(a, b):
    if b * (1 + b) * (b - a) <= 1 - b:
        return 'I'
    return 'III' if (1 - b - b * (b - a)) * (1 - a * b)**2 <= b * b * (b - a) * (1 - a)**2 else 'II'


def c_star(a, b):
    """Sharp constant for all sizes, evaluated numerically in Phase II."""
    if b == 1:
        return (1 - a) / 2
    ph = phase(a, b)
    if ph == 'I':
        return c_bal(a, b)
    if ph == 'III':
        return c_three(a, b)
    s, t = b * math.sqrt(b - a), math.sqrt(1 - b - b * (b - a))
    return (1 - b)**2 * (1 + b) / (s + t)**2


def v_star(a, b):
    """Optimal v = r_2/c_2 of the extremal pair with e_1 = 0."""
    ph = phase(a, b)
    if ph != 'II':
        return 1. if ph == 'I' else 0.
    q, s, t = b * (b - a), b * math.sqrt(b - a), math.sqrt(1 - b - b * (b - a))
    return (t * (1 - a * b) - s * (1 - a)) / (s * (a * (1 - b) - q) + q * t)


def c_upper(a, b):
    """Bound for the average of an arbitrary order and its reverse."""
    return max(c_bal(a, b), (2 - a - a * b) / 4)


# ---------------------------------------------------------------- order costs of reduced networks

@lru_cache(None)
def orders(n):
    return np.array(list(permutations(range(n))))


def order_costs(L, inv, a, b, O=None):
    """Costs and injections (by bank) of the equality solutions for the rows of O. With y = Q x the tests read s_i = y_i, and
    y = Q k - a Q s + b Q y on every suffix. Only L k/c enters, so inv_i = 0 is allowed."""
    n = len(inv)
    O = orders(n) if O is None else O
    z = L.sum(0) * inv
    row, col = O[:, :, None], O[:, None, :]
    G = (L.T * (1 - a - (b - a) * z)[None, :])[row, col]
    Q = (L.T * inv[None, :])[row, col]
    s = np.zeros(O.shape)
    for i in reversed(range(n)):
        Y = Q[:, i:, i:]
        rhs = G[:, i:, i:].sum(2) - a * (Y @ s[:, i:, None])[:, :, 0]
        y = np.linalg.solve(np.eye(n - i) - b * Y, np.stack([rhs, Y[:, :, 0]], axis=2))
        s[:, i] = y[:, 0, 0] / (1 + a * y[:, 0, 1])
    by_bank = np.zeros_like(s)
    np.put_along_axis(by_bank, O, s, axis=1)
    return s.sum(1), by_bank


def solve_exact(M, v):
    M = [list(r) + [x] for r, x in zip(M, v)]
    n = len(M)
    for p in range(n):
        t = next(i for i in range(p, n) if M[i][p] != 0)
        M[p], M[t] = M[t], M[p]
        M[p] = [x / M[p][p] for x in M[p]]
        for i in range(n):
            if i != p and M[i][p] != 0:
                M[i] = [x - M[i][p] * y for x, y in zip(M[i], M[p])]
    return [r[-1] for r in M]


def exact_ratio(L, inv, a, b, keep=6):
    """Rational cost of the cheapest few orders, divided by S. This is at least min over all orders."""
    best = orders(len(inv))[np.argsort(order_costs(L, inv, a, b)[0])[:keep]].tolist()
    a, b, n = F(a), F(b), len(inv)
    L = [[F(float(x)) for x in r] for r in L]
    r = [sum(L[j][i] for j in range(n)) for i in range(n)]
    cap = [max(sum(L[i]), r[i]) for i in range(n)]
    inv = [min(F(float(x)), 1 / m) if m else F(0) for x, m in zip(inv, cap)]
    g = [1 - a - (b - a) * r[i] * inv[i] for i in range(n)]
    val = []
    for o in best:
        s = [F(0)] * n
        for t in reversed(range(n)):
            D = o[t:]
            M = [[(i == j) - b * L[j][i] * inv[j] for j in D] for i in D]
            rhs = [sum(L[j][i] * g[j] - a * L[j][i] * inv[j] * s[j] for j in D) for i in D]
            y0, y1 = solve_exact(M, rhs)[0], solve_exact(M, [L[o[t]][i] * inv[o[t]] for i in D])[0]
            s[o[t]] = y0 / (1 + a * y1)
        val.append(sum(s))
    return float(min(val) / sum(r)) if sum(r) else 0.


def clears(L, e, d, s, a, b, tol=0):
    """Independent of order programs: look for a fixed point with a nonempty set of defaulting banks.
    Works for every solvent network, with or without surplus, in floats or in fractions."""
    n = len(e)
    exact = isinstance(a, F)
    c = [sum(L[i]) + d[i] for i in range(n)]
    for bits in product((0, 1), repeat=n):
        D = [i for i in range(n) if bits[i]]
        if not D or any(c[i] <= 0 for i in D):
            continue
        S = [i for i in range(n) if not bits[i]]
        q = [[L[j][i] / c[j] if c[j] else 0 for j in range(n)] for i in range(n)]
        M = [[(i == j) - b * q[i][j] for j in D] for i in D]
        rhs = [a * (e[i] + s[i]) + b * sum(q[i][j] * c[j] for j in S) for i in D]
        pD = solve_exact(M, rhs) if exact else np.linalg.solve(np.array(M, float), np.array(rhs, float))
        p = list(c)
        for i, x in zip(D, pD):
            p[i] = x
        fund = [e[i] + s[i] + sum(q[i][j] * p[j] for j in range(n)) for i in range(n)]
        if all(fund[i] < c[i] - tol for i in D) and all(fund[i] >= c[i] - tol for i in S):
            return False
    return True


# ---------------------------------------------------------------- networks

def random_network(n, rng):
    """Solvent network with random outside books. A part of the draws has surplus."""
    L = rng.exponential(1, (n, n))**rng.choice([1, 2, 3]) * (rng.random((n, n)) < rng.choice([.4, .7, 1]))
    np.fill_diagonal(L, 0)
    w, r = L.sum(1), L.sum(0)
    g = rng.exponential(1, n) * rng.choice([0, .3, 3, 30]) * (rng.random(n) < .6)
    e, d = np.maximum(0, w - r) + g, np.maximum(0, r - w) + g
    kind = rng.integers(3)
    if kind == 1:
        d = d * rng.random(n)
    if kind == 2:
        e = e + rng.exponential(.3, n) * (rng.random(n) < .5)
        d = d * np.where(rng.random(n) < .5, 1, rng.random(n))
    return L, e, d


def reduce(L, e, d):
    """Lemma on zero surplus. Returns (L', e', d') with the same debts and the same shortfall."""
    c, r = L.sum(1) + d, L.sum(0)
    u = np.maximum(c - e, 0)
    L1 = L * np.divide(np.minimum(u, r), r, out=np.zeros_like(r), where=r > 0)
    return L1, np.minimum(e, c), c - L1.sum(1)


def books(L, h):
    """Inverse debts h_i / max(w_i, r_i) with 0 <= h_i <= 1. Covers all reduced networks."""
    m = np.maximum(L.sum(0), L.sum(1))
    return np.divide(h, m, out=np.zeros_like(m), where=m > 0)


def unpack(x, n):
    L = np.zeros((n, n))
    L[~np.eye(n, dtype=bool)] = x[:-n]
    return L, books(L, x[-n:])


def clock_law(T, O):
    """Probability of each order when bank i draws an exponential time with rate T_i."""
    t = T[O]
    return (t / np.cumsum(t[:, ::-1], axis=1)[:, ::-1]).prod(axis=1)


# ---------------------------------------------------------------- exact checks

def multiplier(old, rank, z, b, delta):
    """One update at a bank whose clock has the given rank. Ties count."""
    return [z * (b * value if t < rank else delta * old[rank])
            for t, value in enumerate(old)]


def identities():
    a, b, p, u, w, z, t, W, I, C, Q, y, M = sp.symbols('a b p u w z t W I C Q y M')
    A, D, B, be, de, q = 1-a, 1-b, 1-a*b, a*(1-b), b-a, b*(b-a)
    V, rho, C3 = 1-b*b, de/b, A*B/(A+B)
    G = lambda v: A-de*v
    N = lambda v: A+(be-Q)*v
    E = lambda v: B-Q*v
    T = lambda v: N(v)/E(v)
    count = 0

    def zero(expr):
        nonlocal count
        require(sp.cancel(expr) == 0, f'identity failed: {expr}')
        count += 1

    # Two-bank feasibility, reverse pairs and all three values of max C_q.
    zero(E(p)-N(p)-be*(1-p))
    zero(N(p)-p*E(p)-(1-p)*(A-Q*p))
    zero((A+B)/2-V/(1-q)-a*((1+b)*q-D)/(2*(1-q)))
    reciprocal = (1-Q*p)*(1/N(p)+1/E(p))
    zero(sp.diff(reciprocal, p)-a*b*Q/E(p)**2-a*(Q-D)/N(p)**2)
    zero(reciprocal.subs(p, 0)*C3-1)
    zero(reciprocal.subs({Q:q, p:1})*c_bal(a, b)-1)
    lam, nu = b*q, D-q
    zero((D*V*(1-Q*p)-lam*N(p)-nu*E(p)).subs(Q, q))
    R, l, h = sp.symbols('R l h')
    zero((l*l*R+h*h/R+l*l+h*h).subs(R, h/l)-(l+h)**2)
    zero((1+R)*(lam+nu/R)-lam-nu-lam*R-nu/R)
    zero((l*l-h*h/R**2).subs(R, h/l))
    zero(((1+R)*(l*l+h*h/R)).subs(R, h/l)-(l+h)**2)
    zero(D*V-D**2*(1+b))
    zero(lam-nu-((1+b)*q-D))

    # Rate bounds, including the slack at the lower endpoint.
    zero(1-T(z)-be*(1-z)/E(z))
    zero(sp.diff(T(z), z)-be*(B-Q)/E(z)**2)
    zero(T(0)-A/B)
    zero(T(1)-1)
    zero(E(z)-V-(q-Q*z))
    zero(A*(1+b)-B-de)
    zero(a*(1-z)/(1+b)-(1-T(z))-a*(1-z)*(q-Q*z)/((1+b)*E(z)))

    # Each branch of the implemented recursion vs the weak-record product.
    values = sp.symbols('v0:3')
    for j, value in enumerate(multiplier(values, 1, z, b, de)):
        zero(value-b*z*(values[j] if j < 1 else rho*values[1]))
    # Literal forward scans include repeated minima, including the root.
    for word in ((0, 1, 0, 1), (1, 2, 1, 2), (0, 1, 2, 1), (2, 1, 0, 1)):
        ratios = (w, u, z)
        old = [int(rank >= word[0]) for rank in range(3)]
        for vertex in word[1:]:
            old = multiplier(old, vertex, ratios[vertex], b, de)
        for rank, value in enumerate(old):
            least, records = rank, 0
            for vertex in reversed(word[1:]):
                if vertex <= least:
                    least, records = vertex, records+1
            literal = math.prod(b*ratios[j] for j in word[1:])*rho**records
            zero(value-literal*int(word[0] <= least))
    zero(1-b*z-G(z)-a*(1-z))
    H = I+W
    kappa = lambda v: G(w)+de*w*C*v/I
    zero(I/H*t/(H+t)-I/H+I/(H+t))
    zero(I/(H+t)*t/(W+t)/(I/(H+t))-t/(W+t))
    zero(I/H*kappa(H)-I/H*G(w)-de*w*C)
    zero((1+t/H)*kappa(H)-kappa(H+t)-G(w)*t/H)
    zero((1+t/H)*rho-b*z*rho-(1-b*z)*rho-G(w)*t/H-(rho-G(w))*t/H)
    gap = (1-b*(1-y))*M+D*t/(W+1)-G(1-y)*(rho+(1-rho)*t/(W+t))
    zero((W+t)*gap-D*((M-rho)*W+M*t-t*(1-t)/(W+1))
         -b*y*((M-rho)*t+(M-rho**2)*W))
    zero(M-rho**2-M*a/b-rho*(M-rho))
    zero(G(u)+b*u*rho-A)
    P = I/(I+t)
    zero(P*(G(u)+b*u*kappa(I+t))-P*(A+(be-q*w)*u)-q*w*u*C)
    zero(A/(1+A/B)-C3)

    # Transfer from Q to q. When d > 0, Q=D and d*C=d*C3.
    d = q-Q
    zero(G(u)+b*u*G(w)-A-(be-q*w)*u)
    zero(G(u)+b*u*(G(w)+a*d*w)-(A+be*u-Q*w*u-B*d*w*u))
    zero(P*(A+be*u-Q*p)-P*d*p-P*(A+be*u-q*p))
    zero((1-Q*p)*C-d*p*C-(1-q*p)*C)
    zero(B*(A/B)/(1+A/B)-C3)
    x, y = sp.symbols('x y')
    zero((N(z)-A*(1+(x-y)*z)).subs({x:be/A, y:Q/A}))
    zero((E(z)-A*(1+x-y*z)).subs({x:be/A, y:Q/A}))
    zero(q/A-b*(1-D/A))
    zero(be/A+q/A-a*D/A-b*(1-D/A))
    # For Q=D the second term of the reciprocal derivative vanishes. At q its
    # numerator, after multiplication by d, is a square times a.
    zero((d*(Q-D)).subs(Q, D))
    zero(((q-D)*(Q-D)).subs(Q, q)-(q-D)**2)
    check(count == 57, f'{count} symbolic cancellations: phases, rates, records, first return, transfer')


def certificate():
    """Divide the cleared fixed-product difference and convert 16 Z to Bernstein form."""
    u, w, x, y, X, Y = sp.symbols('u w x y X Y')
    p = u*w
    K = lambda v: 1+(x-y)*v
    L = lambda v: 1+x-y*v
    weight = L(u)*K(w)
    total = weight+K(u)*L(w)
    cleared = L(p)*K(p)*total-(1+x*u-y*p)*(L(p)+K(p))*weight
    # Clear denominators independently from the normalized probability.
    prob = (K(w)/L(w))/(K(w)/L(w)+K(u)/L(u))
    fixed_gap = L(p)*K(p)/(L(p)+K(p))-prob*(1+x*u-y*p)
    require(sp.cancel(fixed_gap*total*(L(p)+K(p))-cleared) == 0,
            'fixed-product denominator clearing')
    poly = lambda f: sp.Poly(f, u, w, x, y, domain=sp.ZZ)
    quotient, rem = poly(cleared).div(poly(x*(1-u)*(1-w)), auto=False)
    Z = (1+x-u*y*(x+2)+u*w*(-x**3+x*x*y-x*x+y*y-y)
         +u*u*w*(2*y*y-x*y)+u*u*w*w*y*y*(x-y))
    require(rem.is_zero and quotient == poly(Z), 'incorrect fixed-product division')
    tensor = sp.Poly(16*Z.subs({x:X*(1-Y/2), y:Y/2}), u, w, X, Y, domain=sp.ZZ)
    degrees = tensor.degree_list()
    require(degrees == (2, 2, 3, 3), f'unexpected degrees {degrees}')
    # d! binom(i,k)/binom(d,k) = (d-k)! i!/(i-k)! for i >= k.
    def scaled(d, i, k):
        return math.factorial(d-k)*math.perm(i, k) if i >= k else 0

    coeffs = []
    terms = tensor.terms()
    for index in product(*(range(d+1) for d in degrees)):
        value = sum(int(c)*math.prod(scaled(d, i, k) for d, i, k in zip(degrees, index, powers))
                    for powers, c in terms)
        require(value >= 0, f'negative Bernstein coefficient {index}: {value}')
        coeffs.append(value)
    stats = len(coeffs), min(coeffs), max(coeffs), sum(coeffs), coeffs.count(0)
    require(stats == (144, 0, 4608, 327336, 5), f'Bernstein statistics {stats}')
    return coeffs


def surplus_example():
    """Bank 3 is always solvent. Skipping the reduction would report cost 0. The true cost is 5/8."""
    h, z = F(1, 2), F(0)
    L = [[z, F(1), z], [F(1), z, z], [F(1), z, z]]
    e, d = [z, z, F(10)], [F(1), z, z]
    check(not clears(L, e, d, [z] * 3, h, h), 'surplus example: no injection leaves a default')
    check(clears(L, e, d, [z, F(5, 8), z], h, h), 'surplus example: 5/8 into bank 2 clears')
    grid = [(F(i, 40), F(j, 40)) for i in range(26) for j in range(26 - i) if i + j < 25]
    check(not any(clears(L, e, d, [x, y, z], h, h) for x, y in grid),
          f'surplus example: none of {len(grid)} cheaper injections clears')
    L1, e1, d1 = reduce(*(np.array(x, float) for x in (L, e, d)))
    inv = 1 / (L1.sum(1) + d1)
    check(abs(order_costs(L1, inv, .5, .5)[0].min() - .625) < 1e-12, 'surplus example: reduction gives 5/8')


def below_star(h, a, b):
    """Exact h <= c*, checking the sign before squaring in Phase II."""
    if b == 1:
        return 2*h <= 1-a
    ph = phase(a, b)
    if ph == 'I':
        return h <= c_bal(a, b)
    if ph == 'III':
        return h <= c_three(a, b)
    q = b*(b-a)
    lam, nu = b*q, 1-b-q
    g = (1-b)**2*(1+b)-h*(lam+nu)
    return g >= 0 and g*g >= 4*h*h*lam*nu


def rate(z, a, b, clip=True):
    q = b*(b-a)
    Q = min(q, 1-b) if clip else q
    return (1-a+(a*(1-b)-Q)*z)/(1-a*b-Q*z)


def payment_test(L, e, d, order, a, b):
    """Solve each suffix's default payments and its first bank's pass equation jointly."""
    c = [sum(row)+debt for row, debt in zip(L, d)]
    s = [F(0)]*len(c)
    for pos in reversed(range(len(order))):
        U = order[pos:]
        i = U[0]
        paid = {j: sum(L[k][j] for k in order[:pos]) for j in U}
        M = [[(k == j)-b*L[k][j]/c[k] for k in U]+[-a*(j == i)] for j in U]
        rhs = [a*(e[j]+s[j])+b*paid[j] for j in U]
        M.append([L[k][i]/c[k] for k in U]+[F(1)])
        rhs.append(c[i]-paid[i]-e[i])
        sol = solve_exact(M, rhs)
        require(all(0 <= x <= c[j] for x, j in zip(sol, U)), 'invalid default payments')
        s[i] = sol[-1]
    return s


def exact_mean(network, a, b, clip=True):
    """Reduce in fractions, then enumerate orders and default sets in both networks."""
    L, e, d = network
    L = [list(map(F, row)) for row in L]
    e, d = list(map(F, e)), list(map(F, d))
    c = [sum(row)+debt for row, debt in zip(L, d)]
    claims = list(map(sum, zip(*L)))
    r = [max(F(0), v-x) for v, x in zip(c, e)]
    require(all(x <= y for x, y in zip(r, claims)), 'insolvent input')
    reduced = [[x*h/g if g else F(0) for x, h, g in zip(row, r, claims)] for row in L]
    net = reduced, [v-h for v, h in zip(c, r)], [v-sum(row) for v, row in zip(c, reduced)]
    require(list(map(sum, zip(*reduced))) == r, 'reduction changed the shortfall')
    banks = [i for i, v in enumerate(c) if v]
    rates = {i: rate(r[i]/c[i], a, b, clip) for i in banks}
    mean, mass, count = [F(0)]*len(c), F(0), 0
    for order in permutations(banks):
        prob = math.prod(rates[i]/sum(rates[j] for j in order[k:]) for k, i in enumerate(order))
        s = payment_test(*net, order, a, b)
        require(all(0 <= x <= h for x, h in zip(s, r)), 'invalid injection')
        require(clears(*net, s, a, b) and clears(L, e, d, s, a, b), 'nonfull fixed point')
        mean = [x+prob*v for x, v in zip(mean, s)]
        mass += prob
        count += 1
    require(mass == 1, 'order probabilities do not sum to one')
    return mean, r, count


def exact_networks():
    networks = [
        ([[0, 1], [1, 0]], [0, 0], [0, 0]),
        ([[0, 3], [2, 0]], [4, 0], [3, 1]),
        ([[0, 1, 0], [1, 0, 0], [1, 0, 0]], [0, 0, 10], [1, 0, 0]),
        ([[0, 4, 1], [1, 0, 1], [2, 1, 0]], [2, 2, 7], [0, 5, 6]),
        ([[0, 2, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]],
         [2, 0, 2, 0], [0, 2, 2, 0]),
        # A surplus column with raw claims above debt, including a zero book.
        ([[0, 4, 1, 1], [1, 0, 0, 0], [2, 1, 0, 0], [0, 0, 0, 0]],
         [3, 0, 2, 1], [0, 0, 0, 0]),
    ]
    params = [('0', '.8'), ('.5', '.5'), ('.2', '.4'), ('.5', '.73'), ('.7', '.83'),
              ('.5', '.77'), ('.4', '.9'), ('.95', '.999999'), ('0', '0'),
              ('5/12', '3/4')]  # last pair has q = D
    phases = set()
    banks = zero = count = 0
    for sa, sb in params:
        a, b = F(sa), F(sb)
        phases.add(phase(a, b))
        for network in networks:
            mean, r, orders_solved = exact_mean(network, a, b)
            count += orders_solved
            for i, (value, h) in enumerate(zip(mean, r)):
                require(below_star(value/h, a, b) if h else value == 0,
                        f'bank {i} at {(a, b)}: {value} on claims {h}')
                banks += 1
                zero += h == 0
    check(phases == {'I', 'II', 'III'} and (count, banks, zero) == (460, 180, 30),
          f'exact clearing: {count} orders, {banks} bank means ({zero} zero claims), all phases')
    # b=1 is a separate theorem. Use a leaking pair, so every default matrix is invertible.
    for a in map(F, ('0', '.4', '1')):
        net = ([[F(0), F(1)], [F(1), F(0)]], [F(0), F(3)], [F(0), F(3)])
        costs = []
        for order in permutations(range(2)):
            s = payment_test(*net, order, a, F(1))
            require(clears(*net, s, a, F(1)), 'edge injection fails')
            costs.append(sum(s))
        require(min(costs) == 3*(1-a)/(3+a) and below_star(min(costs)/2, a, F(1)),
                'wrong edge cost')
    print('ok: full interbank recovery, including both corners')


def counterexample(clip):
    w, u = F(1, 1000), F(1081, 1250)
    outside = [1/w-1, 1/u-1]
    net = ([[0, 1], [1, 0]], outside, outside)
    return exact_mean(net, F(2, 5), F(9, 10), clip)[0][0]


def mutations():
    a, b = F(2, 5), F(9, 10)
    C = c_three(a, b)
    clipped, raw = counterexample(True), counterexample(False)
    check(C == F(48, 155) and clipped == F(121878073472639, 394994174223778)
          and raw == F(5961552501300119, 19202973511492038) and clipped < C < raw,
          'removing clipping violates the per-bank bound at (2/5, 9/10)')

    # Separate diagnostic for the unfloored continuation estimate at u=w=1.
    # The max with rho in the main proof makes this restriction unnecessary there.
    # The slack below is divided by the positive factor (1-b)/(1+t).
    repeat_a, repeat_b = F(2, 5), F(3, 4)
    m = rate(F(0), repeat_a, repeat_b)
    def slack(t):
        delta = repeat_b-repeat_a
        return 1-repeat_b+delta*c_three(repeat_a, repeat_b)*(1+t)-delta/repeat_b

    check(phase(repeat_a, repeat_b) == 'III' and m == F(6, 7)
          and slack(2*m) == F(88, 975) and slack(m) == F(-1, 150),
          'relaxing t >= 2m breaks the unfloored repeat estimate')

    # On a closed pair, average the two orders on an alternating word. Every
    # return to the earlier bank after the first step is a tied weak record.
    def alternating(discount):
        total = F(0)
        for root in (0, 1):
            M = [F(t >= root) for t in range(2)]
            for h in range(1, 13):
                rank = (root+h) % 2
                total += (1-b)*M[rank]/2
                M = multiplier(M, rank, F(1), b, discount)
        return total
    check(alternating(b-a) <= C < alternating(b), 'dropping record factors violates the path bound')


# ---------------------------------------------------------------- numerical checks

def two_banks():
    g = np.linspace(0, 1, 201)
    U, V = np.meshgrid(g, g, indexing='ij')
    lo, hi = [], []
    for a in np.linspace(.01, .99, 40):
        for b in np.linspace(.01, .99, 40):
            den = 1 - b * (b - a) * U * V
            l1, l2 = 1 - (a - a * (1 - b) * U) / den, 1 - (a - a * (1 - b) * V) / den
            x = (l1 * l2 / (l1 + l2)).max() - c_star(a, b)
            lo.append(-x)
            hi.append(x)
    check(peak(hi) < 1e-12 and peak(lo) < 1e-5,
          f'two banks: 1600 pairs (a,b) against a grid, excess {peak(hi):.1e}, deficit {peak(lo):.1e}')
    for a, b in [(.8, .4), (.5, .7), (.7, .83), (.5, .73), (.4, .9), (.6, .85)]:
        v = max(v_star(a, b), 1e-7)
        q, be = b * (b - a), a * (1 - b)
        y, x = 1 - a * b - q * v, 1 - a + (be - q) * v
        L, e, d = np.array([[0, x], [y, 0]]), np.array([0, x / v - x]), np.array([y - x, x / v - y])
        cost = order_costs(L, np.array([1 / y, v / x]), a, b)[0] / (x + y)
        good = min(e.min(), d.min()) >= -1e-15 and abs(e + L.sum(0) - L.sum(1) - d).max() < 1e-7
        check(good and abs(cost - c_star(a, b)).max() < 1e-6,
              f'extremal pair at ({a},{b}), phase {phase(a, b)}: {cost.min():.6f}')


def sampled_networks(seeds, per_seed):
    """min over orders against c*, after the reduction."""
    ex, ex_up, sizes, big_a = [], [], 0, 0
    for seed in seeds:
        rng = np.random.default_rng([7, seed])
        for _ in range(per_seed):
            n = int(rng.integers(2, 7))
            a, b = rng.random(2) * .999
            L, e, d = random_network(n, rng)
            c = L.sum(1) + d
            S = np.maximum(c - e, 0).sum()
            if S < 1e-6:
                continue
            L1 = reduce(L, e, d)[0]
            inv = np.divide(1, c, out=np.zeros(n), where=c > 0)
            if abs(L1.sum() - S) > 1e-9 * max(1, c.max()):
                raise SystemExit('FAIL: the reduction changed the shortfall')
            ratio = order_costs(L1, inv, a, b)[0].min() / S
            ex.append(ratio - c_star(a, b))
            ex_up.append(ratio - c_upper(a, b))
            sizes, big_a = sizes + 1, big_a + (a >= b)
    check(peak(ex) < 1e-9 and peak(ex_up) < 1e-9,
          f'random networks: {sizes} with 2 to 6 banks ({big_a} with a >= b), largest B/S - c* = {peak(ex):.4f}')


def fixed_points(count):
    """Equality solutions against enumeration of all fixed points, on the reduced AND on the original
    network. The second part tests the lemma that clearing the reduced network clears the original."""
    rng = np.random.default_rng(8)
    cheap = done = 0
    while done < count:
        n = int(rng.integers(2, 5))
        a, b = rng.random(2) * .98
        L, e, d = random_network(n, rng)
        c = L.sum(1) + d
        S = np.maximum(c - e, 0).sum()
        if S < 1e-3 or c.min() < 1e-3:
            continue
        L1, e1, d1 = reduce(L, e, d)
        cost, s = order_costs(L1, 1 / c, a, b)
        k = cost.argmin()
        s0 = np.maximum(s[k], 0) + 1e-6 * S
        if s[k].min() < -1e-9 * S or not (clears(L1, e1, d1, s0, a, b, 1e-10)
                                          and clears(L, e, d, s0, a, b, 1e-10)):
            raise SystemExit('FAIL: an equality solution does not clear')
        for _ in range(4):
            p = s[k] if rng.random() < .4 else rng.dirichlet(np.full(n, .4))
            if cost[k] > 1e-3 * S:
                cheap += 1
                if clears(L1, e1, d1, p / p.sum() * cost[k] * .995, a, b, 1e-10):
                    raise SystemExit('FAIL: an injection below the computed cost clears')
        done += 1
    check(True, f'fixed points: {done} networks, s* clears before and after reduction, '
                f'{cheap} cheaper injections fail')


def reverse_pairs(count):
    """Pair bounds for one arbitrary order, networks with up to 12 banks, and convexity of alpha_n."""
    rng = np.random.default_rng(9)
    ex, dual, conv = [], [], []
    for i in range(count):
        n = int(rng.integers(2, 13))
        a, b = rng.random(2) * .999
        if i % 2:
            a = b * rng.random()
        L = rng.exponential(1, (n, n)) * (rng.random((n, n)) < rng.choice([.15, .4, 1]))
        if i % 3 == 0:
            p = rng.permutation(n)
            L *= .05
            L[p[:-1], p[1:]] = 1
        np.fill_diagonal(L, 0)
        if L.sum() < 1e-3:
            L[0, 1] = 1
        inv = books(L, rng.random(n)**rng.choice([.1, 1, 6]))
        o = np.arange(n)
        cost = order_costs(L, inv, a, b, np.array([o, o[::-1]]))[0]
        S = L.sum()
        ex.append(cost.sum() / S - 2 * c_upper(a, b))
        ok = inv > 1e-9         # cost formula sum k_i f_i, for finite books
        if ok.all():
            P = inv[:, None] * L
            H = np.zeros((n, n))
            for t in range(n):
                Q = P[t:, t:].T
                H[t, t:] = np.linalg.solve((np.eye(n - t) - b * Q).T, Q[0])
            f = np.linalg.solve((np.eye(n) + a * H).T, H.sum(0))
            k = (1 - a) / inv - (b - a) * L.sum(0)
            dual.append(abs(f @ k - cost[0]) / max(S, abs(k).sum()))
            alive, x = [], np.ones(n)
            for _ in range(8):
                alive.append(((1 / inv) @ x))
                x = P @ x
            al = np.array(alive) / alive[0]
            conv.append(max((al[1:] - al[:-1]).max(), (2 * al[1:-1] - al[:-2] - al[2:]).max()))
    check(peak(ex) < 1e-9 and peak(dual) < 1e-9 and peak(conv) < 1e-12,
          f'reverse pairs: {count} orders with 2 to 12 banks, largest excess {peak(ex):.1e}, '
          f'cost formula error {peak(dual):.1e}')


# ---------------------------------------------------------------- searches (--full)

PAIRS = [(.8, .4), (1., .5), (.5, .5), (.9, .9), (1., 0.), (.95, .6), (0., .7), (.3, .6), (.5, .7), (.1, .5),
         (.7, .83), (.5, .73), (.3, .65), (.9, .94), (.785, .875), (.4, .9), (.6, .85), (.1, .9), (.2, .7),
         (.6, .95)]
CLOCK_PAIRS = PAIRS[10:] + [(.01, .99), (.85, .995), (.97, .983), (.682, .827), (.05, .525), (.999, .9994)]


def search(job):
    """Maximize min over orders of cost/S. The reported value is computed in rational arithmetic."""
    n, a, b, seed, warm = job
    rng = np.random.default_rng([31, n, int(1e4 * a), int(1e4 * b), seed, warm])
    N, allO = n * n, orders(n)

    def ratios(x, O=None):
        L, inv = unpack(x, n)
        return order_costs(L, inv, a, b, O)[0] / max(L.sum(), 1e-9)

    if warm:
        L, h = np.zeros((n, n)), rng.random(n)
        L[0, 1], L[1, 0], h[0], h[1] = 1, 1, 1, max(v_star(a, b), .01)
        x = np.r_[L[~np.eye(n, dtype=bool)], h] + rng.choice([.03, .1, .3]) * rng.random(N) * (rng.random(N) < .7)
        x[-n:] = np.minimum(x[-n:], 1)
    else:
        starts = [np.r_[rng.exponential(1, N - n) * (rng.random(N - n) < rng.choice([.5, .8, 1])) + .05,
                        rng.random(n)**rng.choice([.3, 1, 3])] for _ in range(25 if n < 6 else 8)]
        x = max(starts, key=lambda x: ratios(x).min())
    best, active = (ratios(x).min(), x), set()
    bounds = [(0, 20)] * (N - n) + [(0, 1)] * n + [(None, None)]
    for _ in range({6: 1, 5: 3}.get(n, 5)):
        cur = ratios(x)
        active |= set(np.argsort(cur)[:30].tolist())
        O = allO[sorted(active)]
        r = minimize(lambda y: -y[-1], np.append(x, cur.min()), jac=lambda y: np.append(np.zeros(N), -1.),
                     constraints=[{'type': 'ineq', 'fun': lambda y: ratios(y[:-1], O) - y[-1]}],
                     bounds=bounds, method='SLSQP', options=dict(maxiter={5: 30, 6: 12}.get(n, 80), ftol=1e-11))
        if not np.isfinite(r.x).all():
            break
        x = np.clip(r.x[:-1], 0, [20] * (N - n) + [1] * n)
        val = ratios(x).min()
        if val > best[0] + 1e-10:
            best = (val, x)
        elif len(active) >= len(allO):
            break
    return job, exact_ratio(*unpack(best[1], n), a, b) - c_star(a, b)


def clock_search(job):
    """Explore the separate unclipped network-sum conjecture."""
    n, a, b, seed = job
    rng = np.random.default_rng([32, n, int(1e4 * a), int(1e4 * b), seed])
    q, be, O = b * (b - a), a * (1 - b), orders(n)
    L, h = rng.exponential(1, (n, n)), rng.random(n)
    if seed == 1:
        L, h[0], h[1] = L * .02, 1, v_star(a, b)
        L[0, 1] = L[1, 0] = 1
    if seed == 2:
        L = L * .02 + np.roll(np.eye(n), 1, axis=1)
        h[::2], h[1::2] = 1, .01
    if seed == 3:
        L = L * .01
        L[0, :] = L[:, 0] = 1
        h[:] = 0
        h[0] = 1

    def mean(x):
        L, inv = unpack(x, n)
        z = inv * L.sum(0)
        T = (1 - a + (be - q) * z) / (1 - a * b - q * z)
        return clock_law(T, O) @ order_costs(L, inv, a, b)[0] / max(L.sum(), 1e-9)

    x = np.r_[L[~np.eye(n, dtype=bool)], h]
    r = minimize(lambda x: -mean(x), x, method='L-BFGS-B', bounds=[(0, 5)] * (n * n - n) + [(0, 1)] * n,
                 options=dict(maxiter={5: 40, 6: 15}.get(n, 90), ftol=1e-14, gtol=1e-10))
    return job, max(-r.fun, mean(x)) - c_star(a, b)


def searches():
    jobs = [(n, a, b, s, w) for a, b in PAIRS for n, k, l in
            ((2, 8, 0), (3, 8, 2), (4, 6, 2), (5, 2, 2)) for w, m in ((0, k), (1, l)) for s in range(m)]
    jobs += [(6, a, b, 0, 0) for a, b in PAIRS[::4]]
    clocks = [(n, a, b, s) for a, b in CLOCK_PAIRS for n in (3, 4, 5, 6) for s in range(4)]
    jobs.sort(key=lambda t: -t[0])
    clocks.sort(key=lambda t: -t[0])
    with Pool(max(1, min(8, (os.cpu_count() or 2) - 2))) as pool:
        f = pool.map_async(search, jobs, chunksize=1)
        g = pool.map_async(clock_search, clocks, chunksize=1)
        res, clk = f.get(), g.get()
    near = sum(x > -1e-4 for _, x in res)
    check(peak(x for _, x in res) < 1e-12,
          f'searches: {len(res)} with 2 to 6 banks at {len(PAIRS)} pairs (a,b), largest B/S - c* = '
          f'{peak(x for _, x in res):.1e}, {near} end within 1e-4 of c*')
    check(peak(x for _, x in clk) < 1e-9,
          f'clock searches: {len(clk)} with 3 to 6 banks at {len(CLOCK_PAIRS)} pairs (a,b), '
          f'largest mean/S - c* = {peak(x for _, x in clk):.1e}')


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--full']):
        raise SystemExit('usage: verify_unbalanced.py [--full]')
    full, start = bool(sys.argv[1:]), time.time()
    identities()
    surplus_example()
    certificate()
    print('ok: 144 Bernstein coefficients, min 0, max 4608, sum 327336, 5 zeros, 0 negative')
    exact_networks()
    mutations()
    two_banks()
    sampled_networks(range(100 if full else 20), 60)
    fixed_points(800 if full else 150)
    reverse_pairs(6000 if full else 1200)
    if full:
        searches()
    print(f'verify_unbalanced PASSED{" (full)" if full else ""} in {time.time() - start:.0f}s')
