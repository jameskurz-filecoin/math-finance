"""Independent verification suite for balanced Rogers-Veraart clearing networks. Imports nothing from verify_certificates.py or stress_search.py.

Design: wherever possible quantities are derived from the clearing model itself
(brute-force fixed-point enumeration, probing the solvency test with unit vectors)
instead of from the formulas under audit. Exact checks use fractions.Fraction.
"""
import itertools, math, random, sys, time
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import linprog, minimize

random.seed(20261223)
rng = np.random.default_rng(20261223)
# matmul raises FP flags on some platforms; matmul_flags() examines them and finiteness is asserted explicitly.
np.seterr(divide='ignore', over='ignore', invalid='ignore')
T0 = time.time()
def say(*x): print(f'[{time.time()-T0:7.1f}s]', *x, flush=True)

# ---------------------------------------------------------------- exact helpers
def solve(M, v):
    """Fraction Gaussian elimination; None if singular."""
    n = len(M); A = [list(M[i]) + [v[i]] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return None
        A[c], A[p] = A[p], A[c]
        q = A[c][c]; A[c] = [x / q for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                q = A[r][c]; A[r] = [x - q * y for x, y in zip(A[r], A[c])]
    return [A[i][n] for i in range(n)]

def cycles_to_L(n, cyc):
    L = [[Fr(0)] * n for _ in range(n)]
    for t, v in cyc:
        for i, j in zip(v, v[1:] + v[:1]): L[i][j] += t
    keep = [i for i in range(n) if sum(L[i]) > 0]
    return [[L[i][j] for j in keep] for i in keep]

def rand_net(n, minlen=2, maxc=None):
    cyc = []
    for _ in range(random.randint(1, maxc or 2 * n)):
        k = random.randint(minlen, n)
        t = random.choice([Fr(1), Fr(random.randint(1, 9)), Fr(1, 10**random.randint(1, 6))])
        cyc.append((t, random.sample(range(n), k)))
    return cycles_to_L(n, cyc)

def default_pay(L, w, D, s, a, b):
    """Payments on D when complement pays in full and all of D defaults."""
    full = [i for i in range(len(w)) if i not in D]
    M = [[Fr(int(i == j)) - b * L[j][i] / w[j] for j in D] for i in D]
    return solve(M, [a * s[i] + b * sum((L[j][i] for j in full), Fr(0)) for i in D])

def fixed_points(L, a, b, s):
    """All fixed points for b<1 (one candidate per solvent set)."""
    n = len(L); w = [sum(r) for r in L]; out = []
    for r in range(n + 1):
        for D in itertools.combinations(range(n), r):
            q = default_pay(L, w, D, s, a, b) if D else []
            p = list(w)
            for i, x in zip(D, q): p[i] = x
            f = [s[i] + sum(L[j][i] * p[j] / w[j] for j in range(n)) for i in range(n)]
            if all((f[i] < w[i]) == (i in D) for i in range(n)): out.append(p)
    return out

def order_lp(L, a, b, order):
    """Probe the test s_i + inflow_i - w_i with unit vectors. Returns A,h in ORDER coordinates."""
    n = len(L); w = [sum(r) for r in L]; A = []; h = []
    for k, i in enumerate(order):
        D = list(order[k:]); full = order[:k]
        def test(s):
            p = default_pay(L, w, D, s, a, b)
            return s[i] + sum((L[j][i] for j in full), Fr(0)) + sum(L[j][i] * x / w[j] for j, x in zip(D, p)) - w[i]
        c = test([Fr(0)] * n); row = []
        for j in order:
            e = [Fr(0)] * n; e[j] = Fr(1); row.append(test(e) - c)
        A.append(row); h.append(-c)
    return A, h

def back(A, h):
    n = len(h); s = [Fr(0)] * n
    for i in range(n - 1, -1, -1):
        s[i] = (h[i] - sum(A[i][j] * s[j] for j in range(i + 1, n))) / A[i][i]
    return s

def score_vec(L, a, b, order, sign):
    """f from first-step analysis with an explicit threshold state (current, record)."""
    n = len(L); w = [sum(r) for r in L]; rk = {v: k for k, v in enumerate(order)}
    rec = (lambda y, m: rk[y] <= rk[m]) if sign < 0 else (lambda y, m: rk[y] >= rk[m])
    S = [(x, m) for x in range(n) for m in range(n) if x == m or not rec(x, m)]
    ix = {q: k for k, q in enumerate(S)}
    M = [[Fr(int(i == j)) for j in range(len(S))] for i in range(len(S))]; v = [Fr(0)] * len(S)
    for (x, m), k in ix.items():
        for y in range(n):
            P = L[x][y] / w[x]
            if P == 0: continue
            if rec(y, m): v[k] += P; M[k][ix[y, y]] -= P * (b - a)
            else: M[k][ix[y, m]] -= P * b
    z = solve(M, v)
    return [z[ix[x, x]] for x in range(n)]

def cconst(a, b): return (1 - b * b) / (2 * (1 - b * b + a * b))
PARAMS = [(Fr(1), Fr(0)), (Fr(0), Fr(0)), (Fr(0), Fr(9, 10)), (Fr(1), Fr(9999, 10000)), (Fr(1, 3), Fr(2, 3)),
          (Fr(4, 5), Fr(1, 5)), (Fr(1, 2), Fr(1, 2)), (Fr(1, 10**6), Fr(999, 1000)), (Fr(1), Fr(1, 2)), (Fr(3, 10), Fr(0)),
          (Fr(1), Fr(1, 10**6)), (Fr(1, 10**6), Fr(1, 10**6))]

# ---------------------------------------------------------------- A. symbolic
def symbolic():
    a, b, d, e, x, y, q, t, z = sp.symbols('a b d e x y q t z', positive=True)
    zero = lambda E: sp.simplify(E) == 0
    assert zero((1-b)*(1+b)/(1-b*(b-a)) - (1-b**2)/(1-b**2+a*b))                       # (7)->(1)
    k = sp.symbols('k', integer=True, nonnegative=True)
    assert zero((1+b)/(1-b*b*q).subs(q, (b-a)/b) - (1+b)/(1-b*(b-a)))
    C = b*(1-(1+d)*e)/(1+b*d)
    assert zero((1-d*(C+e)) + C - (1+b-(b+d)*e)/(1+b*d)) and zero(C - b*((1-d*(C+e))-e))  # (10)
    assert zero((1-b)/2*(1-b)*b*(2-(b-a)/b)/3 - (1-b)**2*(a+b)/6)                       # Delta, a<=b
    assert zero((1-b)/2*(b+d)*((1-b-b*d)/4)/(1+b*d) - (1-b)*(b+d)*(1-b-b*d)/(8*(1+b*d)))
    # (14) generating functions, V, V(7/100)
    V = t**2/(1-t)**3 + sp.Rational(5,8)*((1-t)**-3-1) - sp.Rational(1,4)*((1-t)**-2-1)
    ser = sum((sp.binomial(m-1,2)+sp.Rational(5,8)*sp.binomial(m+1,2)-sp.Rational(m,4))*t**(m-1) for m in range(2,12))
    assert sp.expand(sp.series(V, t, 0, 11).removeO() - ser) == 0
    assert V.subs(t, sp.Rational(7,100)) == sp.Rational(766129,6434856) < sp.Rational(1,8)
    root = sp.nsolve(V - sp.Rational(1,8), 0.07)
    # g: closed form, ODE, integral equation, D
    J = sp.log((1-b+b*x)/(1-b))/b; g = (1-sp.exp(-a*J))/a
    assert zero((1-b+b*x)*sp.diff(g, x) - 1 + a*g) and zero(g.subs(x, 0))
    say('A symbolic identities ok; V(t)=1/8 at t =', root)

def D(a, b):
    J = lambda x: x if b == 0 else math.log1p(b*x/(1-b))/b
    return (1-b)*quad(lambda x: J(x) if a == 0 else -math.expm1(-a*J(x))/a, 0, 1, epsabs=1e-13, epsrel=1e-13, limit=400)[0]

# ---------------------------------------------------------------- B. exact model-level checks
def exact(N):
    cnt = dict(pairs=0, fp=0, conv_ok=0, conv_bad=0, cheap=0, disc=0)
    for it in range(N):
        n = random.choice([2, 3, 3, 4, 4, 5]); L = rand_net(n)
        if it % 5 == 0:                                     # force a disconnected network
            M = rand_net(3); k = len(L); m = len(M)
            if k + m <= 5:
                L = [r + [Fr(0)]*m for r in L] + [[Fr(0)]*k + r for r in M]; cnt['disc'] += 1
        n = len(L); w = [sum(r) for r in L]; W = sum(w)
        assert all(sum(L[i][j] for i in range(n)) == w[j] for j in range(n))
        a, b = PARAMS[it % len(PARAMS)] if it % 2 else (Fr(random.randint(0, 20), 20), Fr(random.randint(0, 19), 20))
        order = random.sample(range(n), n); costs = []
        for o, sg in ((order, -1), (order[::-1], -1)):
            A, h = order_lp(L, a, b, o)
            assert all(A[i][j] == 0 for i in range(n) for j in range(i)) and all(A[i][i] >= 1 for i in range(n))
            s = back(A, h); assert min(s) >= 0
            y = [Fr(0)]*n                                   # dual A^T y = 1
            for i in range(n): y[i] = (1 - sum(A[j][i]*y[j] for j in range(i))) / A[i][i]
            assert min(y) >= 0 and sum(yi*hi for yi, hi in zip(y, h)) == sum(s)
            f = score_vec(L, a, b, o, -1)
            assert all(y[k] == 1 - a*f[o[k]] for k in range(n))
            assert sum(s) == (1-b)*sum(w[i]*f[i] for i in range(n))
            S = [Fr(0)]*n
            for k, v in enumerate(o): S[v] = s[k]
            for k in range(n):                              # suffix payments in [0,w]
                p = default_pay(L, w, list(o[k:]), S, a, b)
                assert all(0 <= x <= w[i] for x, i in zip(p, o[k:]))
            F = fixed_points(L, a, b, S)
            assert F == [w], ('non-full fixed point', L, a, b, o, F); cnt['fp'] += 1
            costs.append(sum(s))
        fp, fm = score_vec(L, a, b, order, +1), score_vec(L, a, b, order[::-1], -1)
        assert fp == fm
        assert sum(costs) <= 2*W*cconst(a, b), ('BOUND (1) VIOLATED', L, a, b, order); cnt['pairs'] += 1
        # converse, both directions, against brute-force clearing
        if n <= 4 and it % 2 == 0:
            LPs = [(o, *order_lp(L, a, b, o)) for o in itertools.permutations(range(n))]
            B = min(sum(back(A, h)) for _, A, h in LPs)
            for _ in range(6):
                S = [w[i]*random.choice([Fr(0), Fr(random.randint(0, 24), 20), Fr(1)]) for i in range(n)]
                clears = fixed_points(L, a, b, S) == [w]
                feas = any(all(sum(A[i][j]*S[o[j]] for j in range(n)) >= h[i] for i in range(n)) for o, A, h in LPs)
                if clears: assert feas and sum(S) >= B; cnt['conv_ok'] += 1
                else: cnt['conv_bad'] += 1
                tot = sum(S)
                if tot > 0:                                 # anything cheaper than B must fail to clear
                    S2 = [x*B*Fr(999, 1000)/tot for x in S]
                    if B > 0: assert fixed_points(L, a, b, S2) != [w]; cnt['cheap'] += 1
    say('B exact model checks ok', cnt)

# ---------------------------------------------------------------- C. float stress of (1) and edgewise Section 4
def fnet(n, fam):
    L = np.zeros((n, n))
    def cyc(v, t): L[v, np.roll(v, -1)] += t
    amp = lambda: 10**rng.uniform(-8, 0)
    if fam == 'two':                                        # disjoint 2-cycles + faint noise
        for i in range(0, n-1, 2): cyc(np.array([i, i+1]), amp())
        if rng.random() < .5: cyc(rng.permutation(n), 1e-7)
    elif fam == 'three':
        for _ in range(n): cyc(rng.permutation(n)[:3], amp())
    elif fam == 'long': cyc(rng.permutation(n), 1.); cyc(rng.permutation(n), amp())
    elif fam == 'star':
        for i in range(1, n): cyc(np.array([0, i]), amp())
    elif fam == 'complete': L[:] = 1; np.fill_diagonal(L, 0)
    elif fam == 'disc':
        c = max(2, n//2); cyc(np.arange(c), amp())
        if n-c >= 2: cyc(np.arange(c, n), amp())
    elif fam == 'bip':
        h = n//2
        for _ in range(3*n): cyc(np.array([rng.integers(h), h+rng.integers(n-h)]), amp())
    elif fam == 'mix':
        for _ in range(3*n): cyc(rng.permutation(n)[:rng.integers(2, n+1)], amp())
    k = L.sum(1) > 0; L = L[k][:, k]
    p = rng.permutation(len(L)) if rng.random() < .7 else np.arange(len(L))
    return L[p][:, p]/L.sum()

def fs(L, a, b):
    """f^- for the identity order by backward/forward first passage (no H, no primary formula)."""
    n = len(L); w = L.sum(1); P = L/w[:, None]; f = np.zeros(n); G = [None]*n
    for x in range(n):                                      # f[y], y<x known (strictly lower or self after excursion)
        up = np.arange(x+1, n)
        pay = lambda rows: P[np.ix_(rows, np.arange(x))] @ (1+(b-a)*f[:x])
        if len(up):
            R = np.eye(len(up)) - b*P[np.ix_(up, up)]
            u0 = np.linalg.solve(R, pay(up)+P[up, x]); u1 = np.linalg.solve(R, (b-a)*P[up, x])  # score = u0+u1 f[x]
            c0 = pay(np.array([x]))[0] + b*P[x, up] @ u0; c1 = b*P[x, up] @ u1
            f[x] = c0/(1-c1); G[x] = u0+u1*f[x]
        else: f[x] = pay(np.array([x]))[0]; G[x] = np.zeros(0)
    return f, G, P, w

def floats(N):
    ex = [0., 1e-9, 1e-6, 1e-3, .05, .3, .5, .7, .95, 1.]; eb = [0., 1e-9, 1e-6, .05, .3, .5, .7, .95, .999, 1-1e-6]
    worst = -9.; worst4 = -9.; cnt = 0; lp = 0; sharp = 0
    for it in range(N):
        fam = ['two','three','long','star','complete','disc','bip','mix'][it % 8]
        L = fnet(int(rng.integers(3 if fam == 'three' else 2, 14)) if it % 20 else 40, fam)
        a = ex[rng.integers(10)] if rng.random() < .7 else rng.random()
        b = eb[rng.integers(10)] if rng.random() < .7 else rng.random()*.999
        f, G, P, w = fs(L, a, b); f2, G2, P2, w2 = fs(L[::-1, ::-1], a, b)
        n = len(w); fp = f2[::-1]; mu = w/w.sum()
        assert np.isfinite(P).all() and np.isfinite(f).all() and np.isfinite(fp).all()
        assert np.abs(np.einsum('i,ij->j', mu, P)-mu).max() < 1e-12
        assert f.min() >= -1e-12 and (a*f).max() <= 1+1e-9 and (a*fp).max() <= 1+1e-9
        z = (mu@(f+fp))*(1-b*(b-a))/(1+b)-1; worst = max(worst, z); cnt += 1; sharp += z > -1e-9
        assert z <= 1e-9, ('BOUND', fam, a, b, z)
        if a > b:                                           # edgewise (9): b*G(y;x) <= b f(y); aggregates
            d = a-b; A = Cc = E = 0.
            for x in range(n):
                for y in range(n):
                    if P[x, y] == 0: continue
                    m = mu[x]*P[x, y]
                    if y > x: aa = 1-d*fp[y]; cc = b*G[x][y-x-1]; same = fp[y]; opp = f[y]
                    else: aa = 1-d*f[y]; cc = b*G2[n-1-x][(n-1-y)-(n-1-x)-1]; same = f[y]; opp = fp[y]
                    assert cc <= b*opp+1e-10 and aa >= b-1e-12 and -1e-12 <= cc <= b+1e-12
                    A += m*aa; Cc += m*cc; E += m*same
            E -= Cc; assert E >= -1e-10 and abs(A+Cc-mu@(f+fp)) < 1e-9
            assert abs(A-(1-d*(Cc+E))) < 1e-10 and Cc <= b*(A-E)+1e-10
            worst4 = max(worst4, A+Cc-(1+b-(b+d)*E)/(1+b*d)); assert worst4 < 1e-9
        if n <= 8 and it % 4 == 0 and b < .9999:            # LP optimum by HiGHS from an independent row build
            Q = P.T; rows = []; rhs = []
            for i in range(n):
                T = np.linalg.inv(np.eye(n-i)-b*Q[i:, i:]); r = np.zeros(n); r[i] = 1
                r[i:] += a*(Q[i, i:]@T); rows.append(r); rhs.append((1-b)*(Q[i, i:]@T@w[i:]))
            res = linprog(np.ones(n), -np.array(rows), -np.array(rhs), method='highs')
            assert abs(res.fun-(1-b)*(w@f)) < 2e-6; lp += 1
    say(f'C float stress ok: {cnt} instances, max normalized excess {worst:.2e}, near-tight {sharp}, '
        f'max (10) residual {worst4:.2e}, HiGHS agreement {lp}')

def attack():
    """Hill climb on (1) from many starts, all orders implicit through labels."""
    best = -9.; ev = 0
    for n in (3, 4, 5, 6):
        for a, b in [(1, 0), (1, .5), (.6, .5), (.5, .6), (.9, .1), (.1, .9), (1, .99), (.3, .3)]:
            arcs = [c for k in (2, 3) for c in itertools.permutations(range(n), k) if c[0] == min(c)][:40]
            basis = np.zeros((len(arcs), n, n))
            for q, c in enumerate(arcs):
                for i, j in zip(c, c[1:]+c[:1]): basis[q, i, j] = 1
            def obj(x):
                L = np.tensordot(np.exp(np.clip(x, -25, 3)), basis, 1); f, _, P, w = fs(L, a, b)
                fp = fs(L[::-1, ::-1], a, b)[0][::-1]; return -((w@(f+fp))/w.sum()*(1-b*(b-a))/(1+b)-1)
            for _ in range(2):
                r = minimize(obj, rng.uniform(-12, 1, len(arcs)), method='L-BFGS-B', options=dict(maxiter=40)); ev += r.nfev
                best = max(best, -r.fun)
    assert best < 1e-9; say(f'C2 gradient attack ok: {ev} evals, best excess {best:.2e}')

# ---------------------------------------------------------------- D. pathwise lemmas on arbitrary (nonstationary) paths
def pathwise(N):
    H = 260
    for it in range(N):
        n = random.choice([2, 3, 4, 6, 50]); X = [random.randrange(n)]
        mode = random.choice(['iid', 'zig', 'drift'])
        while len(X) < H:
            y = random.randrange(n)
            if mode == 'zig' and random.random() < .9: y = X[-2] if len(X) > 1 else y
            if mode == 'drift' and random.random() < .7: y = X[-1]+random.choice([1, 1, -1])
            if 0 <= y < n and y != X[-1]: X.append(y)
        b = random.choice([0, .1, .5, .8, .9]); a = random.choice([0, b, 1, random.random(), b*random.random()]); r = b-a
        def F(t, sg):
            m = X[t]; tot = 0.; c = 0
            for k in range(1, H-t):
                x = X[t+k]
                if (x <= m) if sg < 0 else (x >= m): tot += r**c*b**(k-1-c); c += 1; m = x
            return tot
        tail = lambda t: 3*max(b, abs(r))**(H-t-1)/(1-max(b, abs(r))) if max(b, abs(r)) < 1 else (0 if n < 60 else 1)
        for t in (0, 1, 5):
            Fm, Fp = F(t, -1), F(t, 1); e = 1e-9+tail(t)
            if a <= b: assert Fm+Fp <= (1+b)/(1-b*r)+e
            else:
                sg = 1 if X[t+1] > X[t] else -1; d = a-b
                A, C = (Fp, Fm) if sg > 0 else (Fm, Fp)
                assert abs(A-(1-d*F(t+1, sg))) <= e and C <= b*F(t+1, -sg)+e and A >= 1-d-e and C <= b+e
    say('D pathwise (7),(8),(9) ok on', N, 'paths')

# pathwise (10) is FALSE without averaging: record how stationarity is really used
def need_stationarity():
    a, b = 1., .5; d = a-b
    # path 0->1->0->1...: both scores alternate exactly, F++F- = (1+b)/(1+bd).  A monotone-then-zigzag shift:
    best = 0
    for X in itertools.product(range(4), repeat=7):
        if any(x == y for x, y in zip(X, X[1:])): continue
        tot = 0.
        for sg in (-1, 1):
            m = X[0]; c = 0
            for k in range(1, 7):
                if (X[k] <= m) if sg < 0 else (X[k] >= m): tot += (b-a)**c*b**(k-1-c); c += 1; m = X[k]
        best = max(best, tot)
    say(f'D2 for a>b the pathwise sum can reach {best:.4f} > {(1+b)/(1+b*d):.4f}: stationarity is essential in Section 4')

# ---------------------------------------------------------------- E. b = 1
def b_one(N):
    def fps_full(L, a, S):
        n = len(L); w = [sum(r) for r in L]
        for r in range(1, n+1):
            for Dd in itertools.combinations(range(n), r):
                p = list(w); q = default_pay(L, w, Dd, S, a, Fr(1))
                if q is None:                               # closed component inside Dd: p=c*w there needs a*s=0; c=0 is weakest
                    comp = components(L); ok = True; q = {}
                    for U in comp:
                        if set(U) <= set(Dd):
                            if any(a*S[i] != 0 for i in U): ok = False; break
                            for i in U: q[i] = Fr(0)
                        else:
                            V = [i for i in U if i in Dd]
                            if V:
                                sub = default_pay(L, w, V, S, a, Fr(1))
                                for i, x in zip(V, sub): q[i] = x
                    if not ok: continue
                    for i in Dd: p[i] = q[i]
                else:
                    for i, x in zip(Dd, q): p[i] = x
                f = [S[i]+sum(L[j][i]*p[j]/w[j] for j in range(n)) for i in range(n)]
                if all((f[i] < w[i]) == (i in Dd) for i in range(n)) and min(p) >= 0: return False
        return True
    def components(L):
        n = len(L); seen = set(); out = []
        for i in range(n):
            if i in seen: continue
            st = [i]; U = {i}
            while st:
                u = st.pop()
                for v in range(n):
                    if (L[u][v] or L[v][u]) and v not in U: U.add(v); st.append(v)
            seen |= U; out.append(sorted(U))
        return out
    for it in range(N):
        L = rand_net(random.choice([2, 3, 4, 5]), maxc=3); w = [sum(r) for r in L]; n = len(w); comp = components(L)
        for a in (Fr(1), Fr(1, 7)):
            S = [Fr(0)]*n
            for U in comp: S[random.choice(U)] = Fr(1, 10**9)
            assert fps_full(L, a, S)
            S2 = list(S)
            for i in comp[0]: S2[i] = Fr(0)
            assert not fps_full(L, a, S2)
        S = [Fr(0)]*n
        for U in comp: j = min(U, key=lambda i: w[i]); S[j] = w[j]
        assert fps_full(L, Fr(0), S) and sum(S) <= sum(w)/2
        j = comp[0]; S3 = list(S)
        for i in j: S3[i] = w[i]*Fr(999999, 10**6)
        assert not fps_full(L, Fr(0), S3)
        # order limit at a=0: sum of first weights per component
        o = random.sample(range(n), n); A, h = order_lp(L, Fr(0), 1-Fr(1, 10**12), o)
        first = sum(w[next(i for i in o if i in U)] for U in comp)
        assert abs(float(sum(back(A, h))-first)) < 1e-3*float(sum(w)) or min(w) < Fr(1, 1000)
    say('E b=1 checks ok on', N, 'networks')

# ---------------------------------------------------------------- F. netting
def netted(n, m=6):
    for _ in range(200):
        L = np.zeros((n, n))
        for _ in range(random.randint(1, m)):
            v = random.sample(range(n), random.randint(3, n)); M = np.zeros((n, n))
            for i, j in zip(v, v[1:]+v[:1]): M[i, j] = 1
            if not ((L+M > 0) & (L+M > 0).T).any(): L += M*10**rng.uniform(-3, 0)
        if (L.sum(1) > 0).all(): return L/L.sum()
    return netted(n, m)

def cst(a, b): return (1-b*b)/(2*(1-b*b+a*b))
def Delta(a, b): return (1-b)**2*(a+b)/6 if a <= b else (1-b)*a*(1-b-b*(a-b))/(8*(1+b*(a-b)))
def V(t): return t*t/(1-t)**3+.625*((1-t)**-3-1)-.25*((1-t)**-2-1)

def group_law(L, which):
    """Exact law of the Section 6.2 random order, and per-grouping group labels."""
    n = len(L); w = L.sum(1); P = L/w[:, None]; mu = w
    M = P if which == 'P' else (mu[None, :]*P.T/mu[:, None])
    law = {}; groupings = []
    for coin in itertools.product((0, 1), repeat=n):        # 1 = anchor
        kids = [i for i in range(n) if not coin[i]]
        for par in itertools.product(*[np.flatnonzero(M[i]) for i in kids]):
            pr = 2.**-n*np.prod([M[i, j] for i, j in zip(kids, par)]) if kids else 2.**-n
            ch = {i: [] for i in range(n) if coin[i]}; lab = list(range(n)); single = []
            for i, j in zip(kids, par):
                if coin[j]: ch[j].append(i); lab[i] = int(j)
                else: single.append(i)
            groupings.append((pr, lab))
            blocks = [[(tuple(q)+(c,) if which == 'P' else (c,)+tuple(q)) for q in itertools.permutations(k)] for c, k in ch.items()]+[[(i,)] for i in single]
            opts = [o for ch_ in itertools.product(*blocks) for o in itertools.permutations(ch_)]
            for o in opts:
                key = tuple(x for g in o for x in g); law[key] = law.get(key, 0)+pr/len(opts)
    assert abs(sum(law.values())-1) < 1e-9
    return M, law, groupings

def netting():
    for a, b in itertools.product([.01, .2, .5, .9, 1], [.01, .3, .55, .8, .97]):  # closed form for D
        if abs(a-b) > 1e-9: assert abs(D(a, b)-(1-b)*(1-a-(1-b)**(a/b))/(a*(b-a))) < 1e-9
    assert abs(D(.4, 0)-(.4-1+math.exp(-.4))/.16) < 1e-11 and abs(D(0, 0)-.5) < 1e-12 and abs(D(1, .5)-.25) < 1e-10
    tri = lambda a, b: (1-b**3)/(3*(1-b**3+a*b*b))
    gap = min(cst(a, b)-Delta(a, b)-max(D(a, b), tri(a, b)) for a in np.linspace(0, 1, 41) for b in np.linspace(0, .995, 41))
    assert gap > -1e-12
    T = np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0.]])
    for a, b in itertools.product([0, .3, 1], [0, .4, .9]):
        for o in itertools.permutations(range(3)):
            f, _, P, w = fs(T[np.ix_(o, o)], a, b); assert (1-b)*(w@f)/3 >= tri(a, b)-1e-12
        assert abs(min((1-b)*(fs(T[np.ix_(o, o)], a, b)[0].sum())/3 for o in itertools.permutations(range(3)))-tri(a, b)) < 1e-12
    say(f'F1 D closed forms, triangle, consistency of (13) on grid ok (min gap {gap:.3g})')
    m1 = m2 = m3 = -9.; c62 = 0
    for it in range(160):
        n = random.choice([3, 4, 4, 5]); L = netted(n, 5); w = L.sum(1); P = L/w[:, None]
        for a, b in [(1, 0), (.07, .07), (0, .07), (.07, 0), (1, .5), (.5, .9), (.9, .5), (.3, .3), (random.random(), .98*random.random())]:
            cost = {o: (1-b)*(w[list(o)]@fs(L[np.ix_(o, o)], a, b)[0]) for o in itertools.permutations(range(n))}
            m1 = max(m1, np.mean(list(cost.values()))-(cst(a, b)-Delta(a, b)))      # 6.3 is a claim on the uniform average
            if max(a, b) < 1 and V(max(a, b)) <= .125: m2 = max(m2, min(cost.values())-D(a, b))
            if it < 60 and max(a, b) < 1:
                Rp = (w[:, None]*P**2).sum(); Ps = w[None, :]*P.T/w[:, None]; Rs = (w[:, None]*Ps**2).sum()
                wh = 'P' if Rp >= Rs else 'S'; R = max(Rp, Rs); M, law, gr = group_law(L, wh)
                m3 = max(m3, sum(p*cost[o] for o, p in law.items())-(D(a, b)+(1-b)*R*(V(max(a, b))-.125))); c62 += 1
        if it < 60:
            pos_ok(L, P, w, M, law, gr, R)
    assert max(m1, m2, m3) <= 1e-10
    say(f'F2 netted: 6.3 average excess {m1:.3g}; min-order minus D {m2:.3g}; 6.2 bound excess {m3:.3g} ({c62} exact order laws)')

def pos_ok(L, P, w, M, law, gr, R):
    n = len(w)
    e = sum(p*sum(w[i]*P[i, j] for i in range(n) for j in range(n) if o.index(j) < o.index(i)) for o, p in law.items())
    assert abs(e-(.5-R/8)) < 1e-10                          # time-one score exactly 1/2-R/8
    for k in (2, 3, 4, 5):                                  # (14) by path enumeration
        paths = [((i,), w[i]) for i in range(n)]
        for _ in range(k): paths = [(x+(j,), q*P[x[-1], j]) for x, q in paths for j in range(n) if P[x[-1], j] > 0]
        bad = 0.
        for x, q in paths:
            bad += q if len(set(x)) <= k else q*sum(p for p, lab in gr if len({lab[v] for v in x}) <= k)
        assert bad <= R*(math.comb(k-1, 2)+.625*math.comb(k+1, 2)-k/4)+1e-10

def tournaments():
    for n in (101, 401, 1201):
        L = np.zeros((n, n)); idx = np.arange(n)
        for j in range(1, (n-1)//2+1): L[idx, (idx+random.choice((j, -j))) % n] += 1
        P = L/L.sum(1)[0]; op = np.abs(np.fft.fft(P[0])[1:]).max()
        out = []
        for a, b in [(.07, .07), (1, 0), (1, .5), (.3, .8)]:
            orders = [idx, rng.permutation(n), np.argsort(np.sin(2*np.pi*idx*int(np.argmax(np.abs(np.fft.fft(P[0])[1:]))+1)/n))]
            v = [(1-b)*fvec(L[np.ix_(o, o)], a, b).mean() for o in orders]
            out.append(f'({a},{b}) D={D(a,b):.4f} got '+'/'.join(f'{x:.4f}' for x in v))
        say(f'F3 tournament n={n} op-norm {op:.3f}:', '; '.join(out))

def fvec(L, a, b):
    """O(n^3): build resolvent rows by bordering from the last index."""
    n = len(L); w = L.sum(1); P = L/w[:, None]; HT = np.zeros((n, n)); T = np.zeros((0, 0))
    for i in range(n-1, -1, -1):
        c = P[i+1:, i]; r = P[i, i+1:]; Tc = T@c; rT = r@T
        s = 1/(1-b*b*(r@Tc)); nT = np.empty((n-i, n-i))
        nT[0, 0] = s; nT[0, 1:] = b*s*rT; nT[1:, 0] = b*s*Tc; nT[1:, 1:] = T+b*b*s*np.outer(Tc, rT); T = nT
        HT[i:, i] = T@P[i:, i]
    return np.linalg.solve(np.eye(n)+a*HT, HT.sum(1))

def selfloop():
    a, b = .4, .6; s = (1-b)/(1-b+a)
    assert s > 2*cst(a, b)*.5; say(f'G self-loop single bank: B/W={s:.4f} > c={cst(a,b):.4f}; L_ii=0 is genuinely needed')

def four_cycle():
    """At (1,0) the uniform-average cost of a directed 4-cycle equals c-Delta = 3/8 exactly."""
    L = cycles_to_L(4, [(Fr(1), [0, 1, 2, 3])]); c = []
    for o in itertools.permutations(range(4)): A, h = order_lp(L, Fr(1), Fr(0), o); c.append(sum(back(A, h))/4)
    assert sum(c)/24 == Fr(3, 8); say('G2 4-cycle at (1,0): average', sum(c)/24, 'min', min(c))

def matmul_flags(N=4000):
    """Are the FP flags numpy raises in vector@matrix real? Compare with einsum on the very instances that raise."""
    import warnings
    flagged = 0; worst = 0.
    with np.errstate(all='warn'):
        for it in range(N):
            L = fnet(int(rng.integers(2, 14)) if it % 20 else 40, ['star', 'mix', 'long', 'bip'][it % 4]); w = L.sum(1); P = L/w[:, None]; mu = w/w.sum()
            with warnings.catch_warnings(record=True) as W_:
                warnings.simplefilter('always'); z = mu@P
            if W_: flagged += 1; worst = max(worst, np.abs(z-np.einsum('i,ij->j', mu, P)).max()); assert np.isfinite(z).all() and P.max() <= 1+1e-12
    say(f'G3 matmul flags raised on {flagged}/{N}; inputs all in [0,1]; max |matmul-einsum| on flagged = {worst:.1e}')

PARTS = dict(small=lambda: (symbolic(), selfloop(), four_cycle(), need_stationarity(), matmul_flags(), attack()),
             path=lambda: pathwise(20000), exact=lambda: exact(500), floats=lambda: floats(10000),
             b1=lambda: b_one(400), net=netting, tour=tournaments)
if __name__ == '__main__':
    # usage: verify_independent.py [part [seed]]; no arguments runs every part once.
    if len(sys.argv) > 2:
        random.seed(int(sys.argv[2])); rng = np.random.default_rng(int(sys.argv[2]))
    for part in (sys.argv[1:2] or list(PARTS)): PARTS[part](); say(part, 'PASSED')
