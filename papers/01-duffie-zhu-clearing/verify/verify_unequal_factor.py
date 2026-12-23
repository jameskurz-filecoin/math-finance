"""Exact and 140-bit Arb checks for unequal class sizes and common factors.

Write n = K-1 for the number of classes that stay bilateral and w for the ratio
of the cleared weight to each remaining weight. The default run needs only
python-flint 0.9.0. It checks the 56-cell table of the paper, every upper
certificate behind it, the small-w expansion, the formula for w >= 3, and the
witnesses and upper bounds of both common-factor models. The option --full adds
a floating-point stress suite with 8,400 randomized comparisons. That suite
needs NumPy and SciPy and is exploratory.
"""
import argparse
import math
import os
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial

import flint
from flint import acb, arb as A, ctx, fmpq, fmpq_poly, fmpz_poly

ctx.prec = 140
N = [1, 2, 3, 4, 5, 7, 9]
W = [Q(1, 4), Q(1, 2), Q(3, 4), Q(1), Q(3, 2), Q(2), Q(3), Q(4)]
RHO = [Q(0), Q(1, 100), Q(1, 10), Q(1, 4), Q(1, 2), Q(9, 10), Q(1)]
pi = A.pi()
r = A(2)/9          # every symmetric unimodal law has phi >= -r
C0 = 1+r

# The table printed in the paper: Gaussian count / robust count or bracket.
# Rows are K = 2,3,4,5,6,8,10 and columns are the weights in W.
PAPER = """
66/123-152 18/31-39 10/14-17 6/8 4/4-5 3/3 2/3 2/2
130/144-152 34/37-39 17/18 10/11 6/6 4/4 3/4 3/3
194/219-278 50/56-59 24/26 14/15 8/8 5/6 4/5 3/4
258/277-278 66/71 31/32 18/19 10/10 6/7 4/6 3/5
322/342-348 82/87 38/40 22/23 11/11-12 7/9 4/7 3/6
450/470 114/119 52/54 30/31 15/15 9/12 5/10 4/8
578/598 146/151 66/68 38/39 18/19 11/14 6/12 5/10
"""
# Gaussian counts of the within-pair factor model at the correlations in RHO.
PAPER_FACTOR = """
6 6 5 3 2 2 2
10 10 6 4 2 2 2
14 13 7 4 2 2 2
18 16 8 4 2 2 2
22 19 8 4 2 2 2
30 25 9 4 2 2 2
38 30 9 4 2 2 2
"""
# Upper counts for the within-pair factor model, K = 2,...,10.
FACTOR_UPPER = [9, 12, 17, 21, 26, 31, 35, 40, 45]
FACTOR_MARGIN = [".00025", ".0030", ".0022", ".00027", ".00117", ".00176",
                 ".00032", ".00080", ".00113"]


def need(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def ball(q):
    return A(q.numerator)/q.denominator


# ---------------------------------------------------------------- exact counts

def gauss(n, w):
    # M > (sqrt(R+1)+sqrt(R))^2 with R = n/w^2, i.e. w^2 (M-1)^2 > 4 M n
    return next(m for m in range(2, 10**5) if w*w*(m-1)**2 > 4*m*n)


def factor_gauss(n, rho):
    s, t = (n+1)*(1+n*rho), n*(1+(n-1)*rho)
    return next(m for m in range(1, 10**5) if m*(s+t) > 1 and (m*(s+t)-1)**2 > 4*m*m*s*t)


def rare(n, w):
    # ceil(1+2n/sqrt(w)), the count forced by rare multiscale exposures
    return next(m for m in range(2, 10**5) if (m-1)**2*w >= 4*n*n)


@lru_cache(None)
def unif(n):
    return Q(2*sum((-1)**j*comb(n, j)*(n-2*j)**(n+1) for j in range((n+1)//2)),
             2**n*factorial(n+1))


@lru_cache(None)
def spread(groups):
    """E|sum| for independent centered uniforms, groups = ((radius, count),...)."""
    terms = [(Q(1), Q(0))]
    total, prod = 0, Q(1)
    for rad, c in groups:
        total += c
        prod *= Q(rad)**c
        terms = [(s*(-1)**i*comb(c, i), x+rad*(c-2*i)) for s, x in terms for i in range(c+1)]
    return 2*sum(s*x**(total+1) for s, x in terms if x > 0)/(2**total*factorial(total+1)*prod)


def first(n, h, w):
    """First positive count for a sum of h unit uniforms (h = 1 or 2)."""
    d = spread(((w, h), (Q(1), n*h)))/w-unif(n*h)/w
    m = gauss(n, w)
    while m*d <= unif(m*h):
        m += 1
    while (m-1)*d > unif((m-1)*h):
        m -= 1
    return m


@lru_cache(None)
def beta22(n, b=1, a=0):
    # sum of n Beta(2,2) laws on [-b,b], plus one on [-a,a] when a > 0
    k = n+int(a > 0)
    top = 3*k+1
    den = factorial(top)
    mult = [den//factorial(2*k+1+j) for j in range(k+1)]
    t = 0
    for i in range(n+1):
        if b*(n-2*i)+a <= 0:
            break
        p = fmpz_poly([b, -1])**(n-i)*fmpz_poly([b, 1])**i
        for j in range(1+int(a > 0)):
            x = b*(n-2*i)+a*(1-2*j)
            if x <= 0:
                continue
            f = p*fmpz_poly([a, 2*j-1]) if a else p
            v = 0
            for u in range(k, -1, -1):
                v = v*x+int(f[u])*mult[u]
            t += comb(n, i)*x**(2*k+1)*v
    return Q(2*t*3**k, den*2**k*b**(3*n)*(a or 1)**3)


def beta_first(w):
    a, b = w.numerator, w.denominator
    d = (beta22(2, b, a)-b*beta22(2))/a
    m = gauss(2, w)
    while m*d <= beta22(m):
        m += 1
    while (m-1)*d > beta22(m-1):
        m -= 1
    return m


# --------------------------------------------------------- upper certificates

EPS = A("1e-6")


def integ(fun, a, b):
    z = acb.integral(lambda t, an: fun(t, an)/t**2, a, b, abs_tol=1e-17, rel_tol=1e-17).real
    need(z.is_finite() and z.rad() < 1e-11, z)
    return z


@lru_cache(None)
def lobe(n, w, m):
    """Layer primitive at pi. The final term covers the omitted [0,1e-6]."""
    a = 1/ball(w)
    return (integ(lambda t, _: (1-t.sinc())*(a*t).sinc()**n, EPS, pi/a)
            - integ(lambda t, _: (1-t.sinc()**m)/m, EPS, pi)-1/(m*pi)-A("1e-12"))


def lobe_margin(n, w, m):
    need(m-1 > 2*n/w**2, n, w, m)
    cost = C0*A(".081")*r**(n-1)/(ball(w)*pi) if n % 2 else 0
    return lobe(n, w, m)-cost-r**m/(m*pi)


def tail_constant():
    # z int_z^infty max(-sin x,0)/x^3 dx <= .081 for every z >= 0
    d = A(1)/1000
    v = A(1)/(2*100**2)
    for j in range(99999, 3139, -1):
        x = j*d
        v += (-(x+d/2).sin()+d/2).max(A(0))*d/x**3
        if j <= 7000:
            need((x+d)*v < A(".081"), j)
    need(1/A(14) < A(".081"))
    need(1+3*r*r/4 < 3*pi*r/2)
    print("oscillating-tail constant .081 passed")


# (M, 100c) for w = 3/2 and w = 2, in the order of N
YOUNG = {Q(3, 2): [(5, 35), (6, 90), (8, 140), (10, 210), (12, 274), (15, 406), (19, 522)],
         Q(2): [(3, 34), (5, 129), (6, 180), (7, 241), (9, 325), (12, 465), (14, 550)]}


def young(n, w, m, cc):
    a, c = 1/ball(w), A(cc)/100
    L, B = 1+c, n+n/c
    need(m-L > a*n*n/c)

    def der(d):
        y = 1-d
        return y**L-y**m-a*n*(y**n-y**B)

    def H(d):
        h = lambda k: d.beta_lower(A(1)/2, k)
        return h(L)-h(m)-a*n*(h(n)-h(B))

    cost = r**m*(m % 2)/m
    if n % 2:
        cost += a*C0*r**(n-1)*(A(".081") if n == 1 else r)
    margin = H(A(1))-cost
    need(margin > 0, n, w, m, margin)
    if n == 1:
        y = A(".39")
        need(1/(2*pi)+r < y and a*y-y**L/L+y**m/m-a*y**B/B > 0)
    if L < n:
        # The derivative has a second root. Bracket it and check H there.
        lo = next((A(j)/100 for j in range(1, 100) if der(A(j)/100) < 0), None)
        need(lo is not None)
        hi = 1-A("1e-15")
        need(der(hi) > 0)
        for _ in range(50):
            mid = (lo+hi)/2
            if der(mid) > 0:
                hi = mid
            else:
                need(der(mid) < 0)
                lo = mid
        dip = H(lo.union(hi))
        need(dip > 0, n, w, m, dip)
        margin = margin.min(dip)
    else:
        need(L > n)
    return margin


SMALL = [[152, 39, 17], [152, 39, 18], [278, 59, 26], [278, 71, 32],
         [348, 87, 40], [470, 119, 54], [598, 151, 68]]


def equal(n):
    """Equal-weight threshold of the symmetric unimodal theorem."""
    return 8 if n == 1 else 4*n+3


def upper(i, j):
    n, w = N[i], W[j]
    if j < 3:
        return SMALL[i][j]
    if j == 3:
        return equal(n)
    if (n, w) == (2, 2):
        return 4                         # the square identity
    if j < 6:
        return YOUNG[w][i][0]
    return rare(n, w)


def weight_certificates():
    # Square identity at (n,w,M) = (2,2,4): 4(d-B_4(d)) = 2d^2+(1-y^2)^2.
    y = fmpz_poly([0, 1])
    need(4*(1-y)-(1-y**4) == 2*(1-y)**2+(1-y*y)**2)
    for w, rows in YOUNG.items():
        low = min(((young(n, w, m, c), n) for n, (m, c) in zip(N, rows)), key=lambda t: float(t[0]))
        print(f"w={w}: seven Young certificates passed, smallest margin", low)
    low = []
    for i, n in enumerate(N):
        for j, w in enumerate(W[:3]):
            # At three cells one class is added before the test is applied.
            k = n+int((n, w) in ((1, Q(1, 4)), (1, Q(1, 2)), (3, Q(1, 4))))
            v = lobe_margin(k, w, SMALL[i][j])
            need(v > 0, n, w, v)
            low.append((float(v), n+1, str(w)))
    print("w<1: 21 first-lobe certificates passed, smallest margin (value, K, w)", min(low))


# --------------------------------------------------------------- lower witnesses

def laplace():
    """Exact Laplace gain per counterparty at K = 10, w = 3/2, M = 18."""
    a, v = Q(2, 3), Q(1)
    for i in range(1, 10):
        v = (v-a*Q(comb(2*i-2, i-1), 4**(i-1)))/(1-a*a)
    g = v-2*Q(comb(36, 18), 4**18)
    need(g == Q(-15498186892149, 16777216000000000), g)
    print("Laplace law, K=10, w=3/2, M=18: gain per counterparty", g)


def poisson():
    # Compound Poisson law with exponent q = 3/2 at K = 8, w = 2, M = 11.
    q = A(3)/2
    c = 7*2**(-1/q)
    v = c**q-(1+c)**q+A(11).sqrt()
    need(v < A("-.0056"), v)
    print("compound Poisson bracket, K=8, w=2, M=11:", v)


def large_weight():
    """Constants in the proof for w >= 3, then both sides of the formula."""
    b = A(3).rsqrt()
    need(2+6*b < 4+1/b and 3*b < 2)
    need(A(1)/3-b/2 > 3*r**3)
    need(A(1)/3-b/3 > 3*r**3+C0*r**3*(2+3+6*b)/3)
    need(A(2)/3/(A(6)/5)-(1+r**3)/3 > C0*r/3)
    need(1-A(6)/5+2 > A(1)/3*5)
    cells = 0
    for n in N:
        for w in (Q(3), Q(4), Q(9), Q(10), Q(25)):
            t = rare(n, w)
            root = 1+2*n/ball(w).sqrt()
            need(t-1 < root and not t < root, n, w, t)   # t = ceil(root)
            if t > 2:
                need(multiscale(n, w, t-1) < 0, n, w, t)
                cells += 1
            # The residual of the convex upper bound, sampled in 0 < y < 1.
            if t > 2 and n > 1:
                c = n/ball(w).sqrt()
                need(all(residual(n, w, t, c, A(j)/64) > 0 for j in range(64)), n, w, t)
    print("w>=3: constants passed,", cells, "explicit bounded counterexamples at the count below")


def residual(n, w, m, c, y):
    L, B = 1+c, n+n/c
    p = lambda e: y**e if y > 0 else A(0)
    return (1-p(L))/L-(1-p(m))/m-(1/L-p(n)+c/L*p(B))/ball(w)


def multiscale(n, w, m, logb=20000):
    """(M-1)J_1/2 - n J_{1/w}, relative to J_1, for the capped power law.

    With survival x^(-1/2) on [1,B] and B = exp(logb), the innovation tail is
    1-kx on [0,1] and (2/3)(x^(-1/2)-x B^(-3/2)) on [1,B], k = (1+2B^(-3/2))/3.
    """
    B = A(logb).exp()
    e = (-A(3)*logb/2).exp()
    k = (1+2*e)/3

    def J(b):
        s = b.sqrt()
        # [0,b], [b,1], [1,bB]
        one = b-k*(b*b+b)/2+k*k*b*b/3
        two = A(2)/3*((2*s*(1-s)-e/b*(1-b*b)/2)
                      - k*(s*A(2)/3*(1-b*s)-e/b*(1-b**3)/3))
        lg = logb+b.log()
        half = lambda p: ((A(p)*lg).exp()-1)/p
        # int_1^{bB} (x^-.5-ex)(sqrt(b) x^-.5-ex/b) dx
        three = A(4)/9*(s*lg-(e/b+e*s)*half(A(3)/2)+e*e/b*half(A(3)))
        return one+two+three

    one = J(A(1))
    ratio = J(1/ball(w))/one
    need(ratio < ball(1/w).sqrt(), ratio)
    return A(m-1)/2-n*ratio


def heterogeneity():
    # Two portfolios with R = 1/100 and n = 4, hence the same Gaussian count 2.
    R = Q(1, 100)
    need(4*Q(1, 20)**2 == R and 3*Q(1, 10**4)**2 < R)
    need((2-1)**2 > 4*2*R)
    need(4*A(".05").sqrt() > A(".5"))
    last = (ball(R)-3*A("1e-8")).sqrt()
    need(3*A(".0001").sqrt()+last.sqrt() < A(".5"))
    # Equal weights with fixed R: L = R^(1/4) n^(3/4) is unbounded.
    need(all(1+2*(ball(R)*n**3).root(4) > t for n, t in ((10**4, 600), (10**8, 600000))))
    print("same Gaussian count, different robust counts: passed")


def table():
    paper = []
    for row in PAPER.split("\n"):
        for cell in row.split():
            g, _, v = cell.partition("/")
            lo, _, hi = v.partition("-")
            paper.append((int(g), int(lo), int(hi or lo)))
    need(len(paper) == 56)
    need(beta22(1) == Q(3, 8))
    beta = [beta_first(w) for w in W]
    need(beta[:3] == [144, 37, 18], beta)
    need([first(2, 1, w) for w in W[:3]] == [131, 35, 17])
    need([first(2, 2, w) for w in W[:3]] == [140, 37, 17])
    need([first(9, h, Q(3, 2)) for h in (1, 2)] == [18, 18])
    found = []
    print("  K    w  Gaussian  uniform triangular  rare  lower upper")
    for i, n in enumerate(N):
        for j, w in enumerate(W):
            g, u, t, s = gauss(n, w), first(n, 1, w), first(n, 2, w), rare(n, w)
            extra = beta[j] if n == 2 else 0
            if (n, w) == (9, Q(3, 2)):
                extra = 19               # laplace() fails at 18
            if (n, w) == (7, Q(2)):
                extra = 12               # poisson() fails at 11
            lo, hi = max(g, u, t, s, extra), upper(i, j)
            need(lo <= hi, n, w, lo, hi)
            found.append((g, lo, hi))
            print(f"{n+1:3} {str(w):>4} {g:9} {u:8} {t:10} {s:5} {lo:6} {hi:5}")
    need(found == paper, [x for x in zip(found, paper) if x[0] != x[1]])
    exact = sum(lo == hi for _, lo, hi in found)
    need(exact == 45, exact)
    print("table: all 56 cells match the paper, 45 exact and 11 brackets")


# ------------------------------------------------------------ small-w expansion

def small_weight():
    """Coefficients of T = 4n/w^2 + 6/(5w^2) + 13/10 + O(1/n), then direct tests."""
    # log sinc(u) = -u^2/6 - u^4/180 + O(u^6)
    f = fmpq_poly([1, 0, fmpq(-1, 6), 0, fmpq(1, 120)])-1
    lg = f-f*f/2
    need(lg[2] == fmpq(-1, 6) and lg[4] == fmpq(-1, 180))
    # Half-Gaussian moments 3/4 and 1/2 give the first-term correction
    # -(3/4)/(5n) - (3/(10 a^2 n))/2 = -3(1+1/a^2)/(20n). The clearing term is
    # 1+1/(20M). Matching squares gives M = 4a^2 n(1+2x), x as below.
    for a in (Q(1), Q(4, 3), Q(2), Q(4), Q(7, 3)):
        bil = -(Q(3, 4)/5+Q(3, 10)/a**2/2)
        need(bil == -3*(1+1/a**2)/20)
        shift = 4*a*a*(-2*bil)+Q(1, 10)
        need(shift == 6*a*a/5+Q(13, 10), a, shift)
    # The first-lobe balance has one real root. Enclose n(root - prediction).
    brackets = {Q(1): (".018", ".031"), Q(3, 4): (".29", ".31"),
                Q(1, 2): ("1.09", "1.11"), Q(1, 4): ("5.44", "5.49")}
    for w, ends in brackets.items():
        a = 1/ball(w)
        for n in (10, 40, 160):
            base = 4*a*a*n+6*a*a/5+A(13)/10
            lo, hi = (real_balance(n, a, base+A(e)/n) for e in ends)
            need(lo < 0 and hi > 0, w, n, lo, hi)
    print("w<=1: expansion coefficients and real roots at n=10,40,160 passed")
    # Exact integer thresholds: the uniform law fails at T-1, the certificate
    # holds at T, and T is the floor formula with the error inside the floor.
    c = {Q(3, 4): Q(3, 10), Q(1, 2): Q(11, 10), Q(1, 4): Q(109, 20)}
    for n, w in ((23, Q(3, 4)), (12, Q(3, 4)), (12, Q(1, 2)), (20, Q(1, 2)), (12, Q(1, 4))):
        pred = 4*n/w**2+Q(6, 5)/w**2+Q(13, 10)
        t = math.floor(pred+c[w]/n)+1
        need(first(n, 1, w) == t and lobe_margin(n, w, t) > 0, n, w, t)
        note = ""
        if (n, w) == (23, Q(3, 4)):
            need((t, math.floor(pred)+1) == (168, 167))
            note = " (167 if the error term is dropped)"
        print(f"   K={n+1}, w={w}: exact threshold {t}{note}")


def real_balance(n, a, m):
    """First-lobe balance for real m, split at pi-1/2 where sinc < 1/5."""
    cut = pi-A(1)/2
    bil = integ(lambda t, _: (1-t.sinc())*(a*t).sinc()**n, EPS, pi/a)
    ccp = integ(lambda t, an: (1-(m*t.sinc().log(analytic=an)).exp())/m, EPS, cut)
    rest = cut.sinc()**m*A(0).union(A(1))
    need(cut.sinc() < A(".2"))
    ccp += ((1-rest)*(1/cut-1/pi)+1/pi)/m
    return bil-ccp+A(0, 1)*A("1e-12")


# --------------------------------------------------- within-pair common factor

def factor_margin(n, m):
    """Terminal margin of the convexity reduction, for n = 1,...,9."""
    slope = lambda y: 1-(n+1)*(1-y)-y**(m-n)
    lo, hi = 1e-4, 3.1415
    for _ in range(60):
        mid = (lo+hi)/2
        if slope(math.sin(mid)/mid) > 0:
            lo = mid
        else:
            hi = mid
    z, e = A(lo), A("1e-11")
    need(z > A(".51") and slope((z-e).sinc()) > 0 and slope((z+e).sinc()) < 0)

    def f(t, _):
        y = t.sinc()
        return y**n*(1-y)-(1-y**m)/m

    def q(t, _):
        y = t.sinc()
        return (y**n-y**m)/(n+1)-y**n*(1-y)

    h = integ(f, EPS, pi)+C0*integ(q, z, pi)-1/(pi*m)-A("1e-10")

    def der(d):
        return -n*C0/(n+1)-r+r*(n+1)*d+(m*C0/(n+1)-1)*(1-d)**(m-n)

    if der(A(1)) > 0:                    # subtract the late recovery
        lo, hi = 1-z.sinc(), A(1)
        need(der(lo) < 0)
        for _ in range(55):
            mid = (lo+hi)/2
            if der(mid) > 0:
                hi = mid
            else:
                need(der(mid) < 0)
                lo = mid
        d = lo.union(hi)
        y = 1-d
        rise = -(y**n*(C0/(n+1)-r*d)+(A(1)/m-C0/(n+1))*y**m)
        need(rise > 0)
        h -= rise/z
    if n % 2:
        h -= A(".081")*r**(n-1)*(C0+r**(m-n)/m)/pi
    else:
        h -= (r**n*(r*C0-C0/(n+1)).max(A(0))+C0*r**m)/pi
    return h


def factor_large():
    """Every n >= 10 at M = ceil(4.7n+7), on 1,000 cells in 1/n."""
    need((-A(".94")*3).exp() < A(".06"))
    need(r*A("1.1")*(-A(6)).exp()+C0*(-A(20)).exp() < A(".0007"))
    low = A(1)
    for j in range(1000):
        z = A(j).union(A(j+1))/10000
        q = 1/(1+z)

        def tail(t, l):
            return 2*((-t*l).exp()/l.sqrt()-(pi*t).sqrt()*(t*l).sqrt().erfc())

        I = (pi/q).sqrt()*q.sqrt().erfc()-tail(q, A(1))+tail(q+3, A(".94"))
        margin = ((1+A(".8")*z).rsqrt()/2-(A("4.7")+A("6.5")*z).rsqrt()
                  - C0/2*(q/pi).sqrt()*I-A(".0003"))
        need(margin > 0, j, margin)
        low = low.min(margin.lower())
    need(3*r**10*4 < A(".00001"))
    need(A(".0007")/(5*pi).sqrt()+A(".00001") < A(".0003"))
    print("factor model, K>=11: smallest scaled margin", low)


def factor():
    for n, (m, target) in enumerate(zip(FACTOR_UPPER, FACTOR_MARGIN), 1):
        v = factor_margin(n, m)
        need(v > A(target), n, m, v)
    print("factor model, K=2..10: upper counts", FACTOR_UPPER, "passed")
    factor_large()
    rows = [[int(x) for x in row.split()] for row in PAPER_FACTOR.split("\n") if row]
    need(rows == [[factor_gauss(n, p) for p in RHO] for n in N])
    # Rare-factor witnesses, exact. Z is a sum of h unit uniforms, h = 1 for
    # K = 2 and h = 2 for K = 3, 4. F is a uniform of radius h*t, active with
    # probability 1/(h t^2), so Var F = Var Z = h/3. The loadings have ratio s,
    # hence rho = s^2/(1+s^2). By conditional Jensen the clearing charge is at
    # least its value without the factor.
    for n, h in ((1, 1), (2, 2), (3, 2)):
        m = equal(n)-1
        base = unif(h*(n+1))-unif(h*n)-unif(h*m)/m
        need(base < 0)
        for s in (Q(1, 3), Q(1), Q(3)):
            t = math.ceil((2*n+2)*s/abs(base))
            g, p = h*t*s, Q(1, h*t*t)
            size = lambda k, c: (1-p)*unif(h*k)+p*spread(((g*c, 1), (Q(1), h*k)))
            dealer = size(n+1, n+1)-size(n, n)
            need(dealer-unif(h*m)/m < 0, n, s)
            need(s*s/(1+s*s) in (Q(1, 10), Q(1, 2), Q(9, 10)))
    print("factor model: exact failures one count below the equal-weight guarantee at"
          " rho = 1/10, 1/2, 9/10")


# --------------------------------------------------- across-dealer market factor

def market():
    """One bounded pair of laws that fails at every count, for each K >= 2."""
    need(unif(4)-unif(2) == Q(4, 15) and unif(1) == Q(1, 2))
    steps = [unif(2*n+2)-unif(2*n) for n in range(1, 40)]
    need(all(x > y > 0 for x, y in zip(steps, steps[1:])))
    # Take F uniform and Z = q U with probability 1/q^2 (equal variances).
    # Per counterparty the clearing charge is at least E|F| = 1/2. The bilateral
    # increment is at most 4/15 + (2n+1)(eta/gamma)/(2q).
    for n in range(1, 40):
        for e in (0, 1, 4, 30):          # e = eta/gamma, delta = 1/(2+e^2)
            q = (2*n+1)*e*3
            need(Q(4, 15)+(Q((2*n+1)*e, 2*q) if e else 0) < Q(1, 2))
    # Finite Gaussian threshold: K = 2, eta/gamma = 4, delta = 1/18 < b_2.
    delta, n, e = Q(1, 18), 1, 4
    b = (A(2).sqrt()-1)**2
    need(ball(delta) < b)
    cut = (1-ball(delta))/(b-ball(delta))
    need(A(8) < cut < A(9), cut)
    q = 36
    p = Q(1, q*q)

    def active(k, groups):
        # k independent copies of eta Z, each nonzero with probability p
        return sum(comb(k, h)*p**h*(1-p)**(k-h)*spread(groups+((Q(e*q), h),))
                   for h in range(k+1))

    dealer = active(2, ((Q(1), 4),))-active(1, ((Q(1), 2),))
    for m in range(2, 25):
        charge = active(m, ((Q(m), 1), (Q(1), m)))/m
        need(charge >= Q(1, 2) and dealer < charge, m, dealer, charge)
    need(dealer < Q(1, 2), dealer)       # hence failure at every M
    print("market factor: K=2, delta=1/18, Gaussian count 9, bounded laws with increment",
          float(dealer), "< 1/2 fail at every M, rechecked exactly for M=2..24")
    # K = 1 is a genuine exception: 2/3 exceeds 1/2.
    need(unif(2) == Q(2, 3))


# ------------------------------------------- floating-point stress suite (--full)

def stress():
    import numpy as np
    from scipy.special import gamma, jv

    def delta(x):
        h = x*x
        return np.where(x < .05, h*(1/6-h*(1/120-h*(1/5040-h/362880))), 1-np.sinc(x/np.pi))

    def dm(d, m):
        z = np.minimum(d, .99)
        return np.where(d < .99, -np.expm1(m*np.log1p(-z)), 1-(1-d)**m)

    def saving(d, m):
        return np.where(m*d < .0001, (m-1)*d*d/2*(1-(m-2)*d/3*(1-(m-3)*d/4)), d-dm(d, m)/m)

    def grid(step):
        t = np.exp(np.arange(-19, 19, step))
        return t, step/t

    def gain(d, e, n, m, wt):
        return (saving(d, m)-d*dm(e, n))@wt

    def gain2(af, bf, n, m, p, t, wt):
        if p == 0:
            return gain(bf(t), bf(t), n, m, wt)
        s = np.sqrt(p)*t
        a, b = af(s), bf(np.sqrt(1-p)*t)
        return (saving(b, m)-b*dm(b, n)+saving(a, m)+dm(a, m)*dm(b, m)/m +
                af(n*s)*dm(b, n)-af((n+1)*s)*dm(b, n+1))@wt

    def named():
        for h in (1, 2, 3, 4, 8):
            yield f"sum of {h} uniforms", lambda t, h=h: dm(delta(t*np.sqrt(3/h)), h)
        for v in (.75, 1., 1.25, 1.5, 1.75, 2., 2.5, 4.5):
            def beta(t, v=v):
                x = t*np.sqrt(2*v+2)
                u = x*x/(4*v+4)
                return np.where(x < .01, u-u*u*(v+1)/(2*v+4), 1-jv(v, x)*gamma(v+1)*(2/x)**v)
            yield f"Beta({v+.5})", beta
        yield "normal", lambda t: -np.expm1(-.5*t*t)
        yield "Laplace", lambda t: t*t/(2+t*t)

    t, wt = grid(.0015)
    best = np.zeros((7, 8), int)
    for label, f in named():
        d = f(t)
        for j, w in enumerate(W):
            e = f(t/float(w))
            for i, n in enumerate(N):
                m = max(1, best[i, j]-1)
                while m <= upper(i, j) and gain(d, e, n, m, wt) <= 0:
                    m += 1
                need(m <= upper(i, j), label, n, w, m)
                best[i, j] = max(best[i, j], m)
    print("largest first positive count over named laws", best, sep="\n")

    rng = np.random.default_rng(722926)
    t, wt = grid(.009)

    def law():
        k = int(rng.integers(2, 10))
        p = rng.dirichlet(np.full(k, rng.uniform(.18, 2)))
        y = np.exp(-rng.random(k)*rng.choice([.03, 1, 4, 10]))
        y /= np.sqrt(np.dot(p, y*y)/3)
        if rng.random() < .3:
            prob = rng.uniform(.025, .9)
            p *= prob
            y /= np.sqrt(prob)
        return lambda x: p@delta(y[:, None]*x)

    draws, low = 2800, [1., 1., 1.]
    for h in range(draws):
        i, j, l = h % 7, h//7 % 8, h//56 % 7
        n, w, p = N[i], float(W[j]), float(RHO[l])
        xf, af = law(), law()
        d, e = xf(t), xf(t/w)
        g = gain(d, e, n, upper(i, j), wt)
        need(g > 0, h, n, w, g)
        low[0] = min(low[0], g)
        m = FACTOR_UPPER[n-1] if 0 < p < 1 else (2 if p == 1 else equal(n))
        g = gain2(af, xf, n, m, p, t, wt)
        need(g > 0, h, n, p, g)
        low[1] = min(low[1], g)
        a = np.exp(rng.uniform(-4, 1.5, n))
        if h % 5 == 0:
            a *= .24/np.sqrt(a).sum()**2
        c = np.maximum(a, 1)
        m = 2 if np.sqrt(a).sum() <= .5 else min(
            equal(n) if a.max() <= 1 else 10**7, 2*math.ceil((11.2*c.dot(c)+.5)/2))
        prod = np.ones(len(t))
        for x in a:
            prod *= 1-xf(x*t)
        g = (saving(d, m)-d*(1-prod))@wt
        need(g > 0, h, n, a, g)
        low[2] = min(low[2], g)
    print(f"stress suite: {3*draws} comparisons, 0 violations, smallest raw values", low)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true",
                    help="also run the 8,400-comparison floating-point stress suite")
    args = ap.parse_args()
    if args.full:
        for name in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
            os.environ.setdefault(name, "1")
    need(flint.__version__ == "0.9.0" and ctx.prec == 140)
    tail_constant()
    weight_certificates()
    laplace()
    poisson()
    large_weight()
    heterogeneity()
    table()
    small_weight()
    factor()
    market()
    if args.full:
        stress()
    print("All exact and 140-bit Arb unequal-weight and factor checks passed.")
