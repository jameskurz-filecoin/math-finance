"""Exact and 140-bit Arb checks for the symmetric unimodal thresholds.

The default run needs python-flint 0.9.0 and NumPy. It checks the uniform
moments, the first-lobe margins for K = 2, 3, 4, 5, the common bound for K >= 6,
the sinc floor, and the characteristic-function floor certificates for even
K >= 6. The option --search also runs floating-point searches over mixing laws.
Those searches need SciPy and are exploratory. No proof step depends on them.
"""
import argparse
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path

import numpy as np
from flint import acb, arb as R, arb_series as Jet, ctx, fmpq, fmpq_poly

ctx.prec = 140
pi = R.pi()
PL6 = Path(__file__).resolve().parent / "scripts" / "pl_6_23_480_2.npy"
PAIRS = ((4, 15), (2, 7), (2, 8), (2, 9), (2, 10))


def need(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def ball(q):
    return R(q.numerator)/q.denominator


def moment(n):
    """E|U_1+...+U_n| for independent uniforms on [-1,1]."""
    return F(2*sum((-1)**j*comb(n, j)*(n-2*j)**(n+1) for j in range((n+1)//2)),
             2**n*factorial(n+1))


def gain(k, m):
    return m*(moment(k)-moment(k-1))-moment(m)


def uniform_gains():
    expected = {(4, 15): F(21282101557153, 952219415347200),
                (2, 7): F(-5629, 92160), (2, 8): F(25, 1134)}
    for k, m in PAIRS:
        g = gain(k, m)
        need(g < 0 if m == 7 else g > 0, k, m, g)
        need(expected.get((k, m), g) == g, k, m, g)
        print("uniform", (k, m), "G =", g)
    need(moment(4)-moment(3) == F(29, 240), moment(4)-moment(3))
    need(moment(2)-moment(1) == F(1, 6))
    print("uniform a_4 - a_3 =", moment(4)-moment(3))


def sinc_floor():
    """min sinc > -0.2174, by bracketing the first minimizer."""
    lo, hi = R(44934)/10000, R(44935)/10000
    need(pi < lo and hi < 3*pi/2)
    need(lo*lo.cos()-lo.sin() < 0 and hi*hi.cos()-hi.sin() > 0)
    b = R(2174)/10000
    need(lo.cos() > -b and 2*pi*b > 1, lo.cos())
    # The coarser floor -2/9 used for K = 2, 4 and K >= 6.
    c = R(2)/9
    need(pi**2/4 < 4 and 1+3*c*c/4 < 3*pi*c/2 and 2*pi*c > 1 and pi*c < 1)
    print("sinc floor: cos(4.4934) =", lo.cos(), "> -0.2174")


def first_lobe(k):
    """H = int_0^pi h(sinc u) du/u^2 - 1/pi at M = 4K-1, for K = 3, 5."""
    m = 4*k-1
    eps = R("1e-6")

    def f(t, _):
        y = t.sinc()
        return (m*y**(k-1)*(1-y)-1+y**m)/t**2

    v = acb.integral(f, eps, pi, abs_tol=1e-20, rel_tol=1e-20).real
    # On [0,eps], d = 1-sinc(u) <= u^2/6 and
    # -m(k-1)d^2 <= h(1-d) <= m(m-1)d^2/2, so |h| <= m^2 d^2.
    v -= m*m*eps**3/108
    v -= 1/pi
    need(v.is_finite() and v.rad() < 1e-12, v)
    return v


def small_odd():
    for k, target in ((3, "0.0539"), (5, "0.0417")):
        v = first_lobe(k)
        need(v > R(target), k, v)
        print(f"K={k}: first-lobe integral H =", v)


def four():
    # Both terms below bound (T/pi)(pi/2)G from below: the first-lobe integral
    # H, less the largest cost of the oscillating tail beyond the first zero T.
    c = R(2)/9
    need(15*(1+c)+c**12 < 19)
    head = pi/2*ball(gain(4, 15))-15/(4*(2*pi)**4)-1/(16*(2*pi)**16)
    cost = 19*c**3*(1-3*pi*c/4)/pi
    need(head > R(".03270") and cost < R(".03162") and head-cost > R(".00108"), head, cost)
    print("K=4: H lower, tail cost, margin", head, cost, head-cost)


def two():
    # B(pi) = 8 pi int_pi^inf sinc(1-sinc)/x^2. Integrate the two alternating
    # series over [0,pi]. Their omitted terms decrease separately, so add both
    # first omitted absolute terms.
    def terms(j):
        a = pi**(2*j-1)/(2*j-1)
        return a/factorial(2*j+1), a*2**(2*j+1)/factorial(2*j+2)

    n = 16
    need((2*pi)**2 < (2*n+2)*(2*n+3))
    head = sum((-1)**j*(a-b) for j in range(1, n+1) for a, b in [terms(j)])
    head += R(0, 1)*sum(terms(n+1))
    big = 8*pi*(pi/12-head)
    need(big > R("-.58") and big < R("-.57"), big)
    loss, s = R(1)/20, R(58)/100
    need(s**2*3*pi/64 < loss)                       # pi <= z <= 3 pi/2
    line = lambda d: -s*d+8*(1+d)/(9*pi)            # 3 pi/2 <= z <= 2 pi
    need(8/(9*pi) < s and line(R(1)/2) > -loss and line(R(1)) > -loss)
    need(-R(56)/(3*(2*pi)**2) > big)                # z >= 2 pi
    need(pi**2/2*ball(gain(2, 8))-big-1/(9*pi**8) > 0)
    margin = pi**2/2*ball(gain(2, 8))-loss-1/(9*pi**8)
    need(margin > R(".0587"), margin)
    print("K=2: B(pi), lower bound for T*pi*G/2", big, margin)


def large():
    """All K >= 6. The polynomial sign is checked over the rationals."""
    v = fmpq_poly([0, 1])
    q = 1+v/10+v**2/32
    p = q**6-v*q**4+fmpq(3, 10)*v**2*q**2-fmpq(3, 70)*v**3
    exp4 = fmpq_poly([fmpq(1, factorial(i)) for i in range(5)])
    co = (p*exp4-q**6).coeffs()
    need(len(co) == 17 and all(x == 0 for x in co[:3]) and all(x > 0 for x in co[3:]), co)
    c, r, g = R(2)/9, (R(5)/6).sqrt(), (pi/6).sqrt()
    lead = g/4
    linear = g/20*(4/(r*(1+r))+(R(6)/23).sqrt())
    rest = 21*g/(8*32)*4/6/r**5
    tail = R(6).sqrt()/pi*(23*(1+c)*c**5+c**23)
    need((R(7)/6).sqrt()*27/23*c < 1)
    need(lead > R(".1809") and linear < R(".1014") and rest < R(".0625") and tail < R(".0119"))
    margin = lead-linear-rest-tail
    need(margin > R(".0052"), margin)
    print("K>=6: leading, linear, remainder, tail, margin", lead, linear, rest, tail, margin)


def floors(path):
    """Characteristic-function floors for even K >= 6."""
    def eps(k, c):
        return (4*k-1)*(1+c)*c**(k-1)+c**(4*k-1)

    # Even K >= 8, floor -2/9, using the margins certified by verify_arb.py.
    c = R(2)/9
    need(pi*R(8).sqrt()/2 > 4)
    need(eps(8, c)/2 < R(".000508") < R(".00058645"))
    need(101*eps(101, c)/2 < R("1.2e-61") < R(".0329034") and R(9)/8*35/31*c < 1)
    print("floor, even K>=8: cost at 8, scaled cost at 101", eps(8, c)/2, 101*eps(101, c)/2)

    # K = 6, floor -0.2174. Recheck the chord bound for the stored piecewise
    # linear data, then the exact weighted integral of the residual.
    n = 480
    data = np.load(path, allow_pickle=False)
    need(data.shape == (2, n+1) and np.isfinite(data).all())
    rows = [[max(0, round(F(float(v))*2**40)) for v in row] for row in data]
    h = pi*R(6).sqrt()/(2*n)
    need(all(not any(row[:4]) for row in rows) and 3*h < 1)

    def profile(s):
        a = s/R(6).sqrt()
        y = a.cos()
        return R(23)/6*(a.sin()/a)*y**4*(1-12*(a/2).sin()**2-y**18)

    nodes = []
    for i in range(3, n+1):
        value = profile(i*h) if i < n else R(0)
        for d, row in enumerate(rows, 2):
            j, b = divmod(i, d)
            value += (R((d-b)*row[j]+b*row[j+1])/(d*d)-row[i])/2**40
        need(value.is_finite())
        nodes.append(value.lower())
    floor = R(1)
    for i, (u, v) in enumerate(zip(nodes, nodes[1:]), 3):
        curv = R(0)
        for j in range(8):
            s = Jet([h*(i+R(j).union(R(j+1))/8), 1], 3)
            b = abs(2*profile(s)[2]).upper()
            need(b.is_finite())
            curv = max(curv, b)
        floor = min(floor, (min(u, v)-curv*h*h/8).lower())
    need(floor > R(".0017823"), floor)

    def weighted(row, count):
        return h*h*sum((3*i+1)*row[i]+(3*i+2)*row[i+1] for i in range(count))/(6*2**40)

    mass = R(-1)+sum(d*weighted(row, n//d)-weighted(row, n) for d, row in enumerate(rows, 2))
    cost = eps(6, R(2174)/10000)
    need(mass > R(".013718") and cost < R(".013598"), mass, cost)
    slack = mass*199/200-cost
    need(slack > R(".0000519"), slack)
    print("floor, K=6: chord bound, residual mass, cost, slack", floor, mass, cost, slack)


# Floating-point searches. Exploratory only.

def coefficients(k, m):
    # h(1-d)/d^2
    return [(-1)**j*(comb(m, j)-m*comb(k-1, j-1)) for j in range(2, m+1)]


def grid(y, step):
    # Quadrature in log t with the constant tail at phi = P(Y=0).
    x = np.arange(-13-np.log(y.max()), 11-np.log(y[y > 0].min()), step)
    t = np.exp(x)
    z = y[:, None]*t
    d = 1-np.sinc(z/np.pi)
    tiny = z < 1e-3
    a = z[tiny]**2
    d[tiny] = a*(1/6-a/120+a*a/5040)
    return np.c_[d, (y > 0).astype(float)], np.r_[step/t, np.exp(-x[-1]-step/2)]*4/np.pi


def kernel(d, k, m):
    u = 1-d
    v = m*u**(k-1)*d-1+u**m
    j = d < .09
    v[j] = d[j]**2*np.polynomial.polynomial.polyval(d[j], coefficients(k, m))
    return v


def search():
    """Discrete mixing laws on seven scale grids, then local optimization."""
    from scipy.optimize import minimize
    rng = np.random.default_rng(490415)
    families = [
        ("log-spaced scales", np.geomspace(1e-6, 1e6, 20)),
        ("scales near one, atom at zero", np.r_[0., np.geomspace(.87, 1.15, 19)]),
        ("wide scales, atom at zero", np.r_[0., np.geomspace(1e-12, 1e12, 19)]),
        ("power-law weights", np.geomspace(1, 1e20, 20)),
        ("cluster near zero", np.r_[0., np.geomspace(1e-15, 1e-9, 9), np.geomspace(.5, 2, 10)]),
        ("irregular scales", np.exp(rng.uniform(-7, 7, 20))),
        ("dense scales", np.r_[0., np.geomspace(.05, 20, 63)])]
    for name, y in families:
        D, w = grid(y, .024)
        n, B = len(y), 1200
        H = np.minimum.outer(y, y)
        if name == "power-law weights":
            p = np.exp(-rng.uniform(.22, 2.8, (4*B, 1))*np.log(y)+rng.normal(size=(4*B, n)))
        else:
            p = np.vstack([rng.dirichlet(np.full(n, a), B) for a in (.04, .25, 2.)] +
                          [np.exp(rng.normal(size=(B, n))*rng.uniform(1, 20, (B, 1)))])
        p /= p.sum(axis=1, keepdims=True)
        if y[0] == 0:
            t = 10**rng.uniform(-12, 0, (B, 1))
            p[-B:, 0] = 0
            p[-B:, 1:] += 1e-50
            p[-B:] *= t/p[-B:].sum(axis=1, keepdims=True)
            p[-B:, 0] = 1-t[:, 0]
        v = np.vstack([np.stack([kernel(a@D, *q)@w for q in PAIRS], axis=1)
                       for a in np.split(p, 48)])
        norm = v/(p@H*p).sum(axis=1)[:, None]
        need((v[:, [0, 2, 3, 4]] > 0).all(), name)
        print(name, len(p), "negative counts at", PAIRS, (v < 0).sum(axis=0), flush=True)
        D, w = grid(y, .009)
        for idx, (k, m) in enumerate(PAIRS):
            def fun(z):
                q = np.exp(z-z.max())
                q /= q.sum()
                d = q@D
                u = 1-d
                r = H@q
                den = q@r
                val = kernel(d, k, m)@w/den
                deriv = m*u**(k-2)*(1-k*d-u**(m-k+1))
                g = (D@(w*deriv)-2*val*r)/den
                return val, q*(g-q@g)
            starts = [np.argmin(norm[:, idx]), *rng.choice(len(p), 7)]
            best = min(minimize(fun, np.log(p[i]+1e-30), jac=True, method="L-BFGS-B",
                                options={"maxiter": 140, "ftol": 1e-12}).fun for i in starts)
            need(m == 7 or best > 0, name, k, m, best)
            print("  ", (k, m), "smallest 2G/E min(Y1,Y2)", best, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pl6", metavar="FILE", default=PL6,
                    help="piecewise linear data for K = 6 (default: scripts/pl_6_23_480_2.npy)")
    ap.add_argument("--search", action="store_true",
                    help="also run the exploratory floating-point searches (needs SciPy)")
    args = ap.parse_args()
    need(ctx.prec == 140)
    uniform_gains()
    sinc_floor()
    small_odd()
    four()
    two()
    large()
    floors(args.pl6)
    if args.search:
        search()
    print("All exact and 140-bit Arb unimodal checks passed.")
