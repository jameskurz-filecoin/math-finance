"""140-bit Arb checks for the symmetric-law thresholds and the triangular law.

Requires python-flint 0.9.0 and NumPy. The Fourier modes below and the piecewise
linear nodes in scripts/ are candidate inputs. Every acceptance test uses Arb
enclosures or exact arithmetic, and no optimizer or saved log is read.
"""
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import numpy as np
from flint import arb as R, arb_series as Jet, acb, ctx

ctx.prec = 140
pi = R.pi()
ln2 = R(2).log()
L = R(3).log()/ln2
y1 = (R(13)/10).log()/ln2
unit = R(0, 1)
root = Path(__file__).resolve().parent / "scripts"

# (real, imaginary) numerators over 10^8, in order K = 7,...,100.
MODES = [
    (2590069, -4755938), (2223269, -4195911), (1988309, -3798596), (1826917, -3504454),
    (1710039, -3279015), (1621860, -3101277), (1553144, -2957846), (1498178, -2839832),
    (1453259, -2741129), (1415891, -2657419), (1384334, -2585567), (1357339, -2523246),
    (1333991, -2468697), (1313600, -2420562), (1295641, -2377784), (1279706, -2339520),
    (1265470, -2305098), (1252678, -2273969), (1241120, -2245686), (1230627, -2219877),
    (1221058, -2196233), (1212296, -2174494), (1204244, -2154439), (1196819, -2135881),
    (1189950, -2118659), (1183578, -2102634), (1177649, -2087685), (1172121, -2073710),
    (1166953, -2060614), (1162111, -2048319), (1157565, -2036754), (1153290, -2025854),
    (1149261, -2015566), (1145458, -2005838), (1141863, -1996626), (1138459, -1987890),
    (1135230, -1979595), (1132165, -1971708), (1129250, -1964200), (1126475, -1957043),
    (1123830, -1950215), (1121307, -1943692), (1118896, -1937455), (1116591, -1931486),
    (1114385, -1925767), (1112271, -1920284), (1110244, -1915021), (1108299, -1909967),
    (1106431, -1905108), (1104635, -1900434), (1102907, -1895935), (1101244, -1891600),
    (1099641, -1887421), (1098096, -1883390), (1096606, -1879499), (1095167, -1875741),
    (1093778, -1872109), (1092435, -1868597), (1091136, -1865198), (1089879, -1861909),
    (1088663, -1858723), (1087484, -1855636), (1086342, -1852642), (1085235, -1849739),
    (1084162, -1846922), (1083119, -1844187), (1082108, -1841530), (1081125, -1838949),
    (1080170, -1836440), (1079242, -1834000), (1078339, -1831627), (1077461, -1829317),
    (1076606, -1827068), (1075774, -1824878), (1074964, -1822745), (1074174, -1820666),
    (1073405, -1818639), (1072655, -1816663), (1071923, -1814735), (1071210, -1812853),
    (1070514, -1811017), (1069834, -1809224), (1069170, -1807473), (1068522, -1805763),
    (1067889, -1804092), (1067270, -1802458), (1066666, -1800861), (1066074, -1799299),
    (1065496, -1797772), (1064931, -1796277), (1064377, -1794815), (1063836, -1793383),
    (1063305, -1791981), (1062786, -1790609),
]


def require(condition, *info):
    if not condition:
        raise ArithmeticError(info)


def low(x):
    require(x.is_finite(), x)
    return x.lower()


def mag(x):
    require(x.is_finite(), x)
    return abs(x).upper()


def cells(n):
    for i in range(n):
        yield R(i).union(R(i+1))/n


def power(y):
    return (ln2*y).exp()


def sp(s, k):
    # s*p_K, using the half-angle to avoid subtraction at small s.
    a = s/R(k).sqrt()
    y = a.cos()
    return ((4*k-1)/R(k).sqrt())*a.sin()*y**(k-2)*(1-2*k*(a/2).sin()**2-y**(3*k))


def small(k, n, target):
    data = np.load(root / f"pl_{k}_{4*k-1}_{n}_2.npy", allow_pickle=False)
    require(data.shape == (2, n+1) and np.isfinite(data).all())
    rows = [[max(0, round(Fraction(float(v))*2**40)) for v in row] for row in data]
    h = pi*R(k).sqrt()/(2*n)
    start = next(i for i in range(n+1) if rows[0][i] or rows[1][i])-1
    require(start == (4 if k == 4 else 3) and h*start < 1, k, start)
    values = []
    for i in range(start, n+1):
        val = sp(h*i, k)/(h*i) if i < n else R(0)
        for d, row in enumerate(rows, 2):
            j, b = divmod(i, d)
            val += (R((d-b)*row[j]+b*row[j+1])/(d*d)-row[i])/2**40
        values.append(low(val))
    floor = R(1)
    for i, (a, b) in enumerate(zip(values, values[1:]), start):
        segments = (Jet([h*(i+t), 1], 3) for t in cells(8))
        curvature = max(mag(2*(sp(s, k)/s)[2]) for s in segments)
        floor = min(floor, low(min(a, b)-curvature*h*h/8))
    require(floor > R(target), k, floor)
    print("PL", k, "first checked cell", start, "lower", floor)


def phase(m):
    return acb(0, 2*pi*m*L).exp()-1


def finite(k, nums):
    q = acb(*nums)/10**8
    z = phase(1)*q
    A = pi*R(k).sqrt()/2
    require(A < 16)
    def partial(y, order, end):
        total = Jet([0], order)
        for j in range(-12, end+1):
            s = Jet([ln2*(y+j), ln2], order).exp()
            if s[0] > A:
                continue
            v = sp(s, k)
            if not s[0] < A:
                v = Jet([v[i].union(R(0)) for i in range(order)], order)
            total += v
        return total

    def residual(y, order):
        u = Jet([2*pi*y, 2*pi], order)
        return partial(y, order, 3)-2*(z.real*u.cos()-z.imag*u.sin())

    curvature = max(mag(2*residual(y, 3)[2]) for y in cells(160))
    grid = min(low(residual(R(i)/800, 1)[0]) for i in range(801))
    c = low(grid-curvature/(8*800**2))
    b = min(low(partial(y1-L*y, 1, 0)[0]-4*abs(q)) for y in cells(400))
    require(c > R("0.00058645") and b > R("0.06211"), k, c, b)
    return c, b


def check_finite():
    for k, target in enumerate(["0.0002538", "0.0025124", "0.0017533", "0.0017823"], 3):
        small(k, 960 if k == 3 else 480, target)
    require(len(MODES) == 94)
    results = [finite(k, pair) for k, pair in enumerate(MODES, 7)]
    require(results[0][0] > R("0.00224198"), results[0])
    print("K=7", results[0], "minima (bound, K)",
          [min((r[i], k) for k, r in enumerate(results, 7)) for i in range(2)])


def horner(coeffs, x, n, err):
    v = Jet([0], n)
    for c in reversed(coeffs):
        v = v*x+c
    return v + Jet([err]*n, n)


# Euler product of cos. Tail and its first two Taylor coefficients
# in x each bounded independently, including at x=0.
logcoef = [-(4**j-1)*R(2*j).zeta()/(j*pi**(2*j)) for j in range(1, 151)]
sinc = [R((-1)**j)/factorial(2*j+1) for j in range(40)]
cosc = [R((-1)**j)/factorial(2*j+2) for j in range(40)]
error = unit/10**28


def eta(s):
    r = s*s
    out = []
    for t in cells(4):
        x = Jet([t/101, 1], 3)
        z = x*r
        require(mag(z[0]) < R("0.64") and mag(r) < 65)
        a, b, c = (horner(seq, z, 3, error) for seq in (logcoef, sinc, cosc))
        v = (4-x)*b*((r*(1-2*x)*a).exp()*(1-r*c)-(r*(4-2*x)*a).exp())
        out.append(mag(v[2]))
    return max(out)


def p0(s):
    r = s*s
    return (4-2*r)*(-r/2).exp()-4*(-2*r).exp()


def d0(s):
    r = s*s
    a, b = (-r/2).exp(), (-2*r).exp()
    return 4*(a*((r-r*r/12)*(1-r/2)+r*r/24)-b*(r-r*r/3))-(1+2*r/3)*((1-r/2)*a-b)


def uniform():
    for m, target in enumerate(["0.62", "0.17", "0.15"]):
        v = sum(-a*comb(i, m)*factorial(m) for i, a in enumerate(logcoef))
        require(v + R("1e-40") < R(target), m, v)
    e = R(0)
    for y in cells(600):
        points = [power(y+j) for j in range(-6, 3)]
        e = max(e, mag(sum(mag(s)*eta(s) for s in points)))
    head = eta(R(0).union(R(1)/64))/32
    decay = R(49)/100
    tail = 33*8**11*(-decay*64).exp()/(1-2**11*(-3*decay*64).exp())
    e = mag(e+head+tail)
    require(e < R("3.772"), e)

    q = acb(47010, -126369)/10**6
    z = q*phase(1)
    m, d = R(9), R(0)
    for y in cells(16000):
        terms = [s*d0(s) for s in (power(y+j) for j in range(-12, 4))]
        m = min(m, low(sum(terms)-2*(z*acb(0, 2*pi*y).exp()).real))
        d = max(d, mag(sum(mag(t) for t in terms)))
    eps = mag(d0(R(0).union(R(1)/4096)))/1000 + R("1e-20")
    m, d = low(m-eps), mag(d+eps)
    require(m > R("0.07025") and d < R("2.166"), m, d)
    require(pi*pi/(2*ln2) > R("7.1194") and 4*pi*pi.sqrt()/ln2**2 < R("46.4"))
    w = 3*R("-7.1194").exp()
    qi = R("46.4")/2*w**3*(3-2*w)/(1-w)**2
    for i in [1, 2]:
        t = 2*pi*i/ln2
        qi += 4*t/ln2*(pi/(2*(pi*t/2).cosh())).sqrt()/abs(phase(i))
    q1 = 2*abs(q)
    require(qi < R("0.03902") and q1 < R("0.270"), qi, q1)
    sm = min(low(sum(s*p0(s) for s in (power(y1-L*y-j) for j in range(12))))
             for y in cells(600))
    c = low(m-e/101)
    b = low(sm-d/101-e/101**2-2*(qi+q1/101))
    require(sm > R("0.2813") and c > R("0.0329034") and b > R("0.176098"), sm, c, b)
    print("E, head, tail", e, head, tail)
    print("m, D, Qi, Q1, Sm", m, d, qi, q1, sm)
    print("uniform C/x, B", c, b)


def uniform_moment(n):
    return Fraction(2*sum((-1)**j*comb(n, j)*(n-2*j)**(n+1)
                          for j in range((n+1)//2)), 2**n*factorial(n+1))


def lower():
    tau = R(77)/10
    g = [R(1)]+[6*R(2*i).zeta()/(i*pi**(2*i)) for i in range(2, 402)]
    err = unit/10**25
    d = R(9)
    for y in cells(1500):
        t = Jet([tau*y, 1], 2)
        a, b = (horner(seq, t, 2, err) for seq in (g, g[1:]))
        der = (b.log()-a.log()-(a.sqrt()+1).log())[1]
        d = min(d, low(der))
    u2 = -2*(tau.sqrt().sin()/tau.sqrt()).log()
    require(d > R("0.02177679") and u2 > R("4.09264"), d, u2)
    beta = R(3).sqrt()/60
    root3 = R(3).sqrt()
    first = (pi/3).sqrt()*3/(12-R("2.112"))**2
    third = root3*(2/pi**5+1/(21*pi**21))
    tail = root3*beta*60*R(-8).exp()*(R(1)/2+R(1)/32)
    strength = pi.sqrt()/2*(R(5)/3+R(1)/2)
    require(first < R("0.0315") and third < R("0.0114") and tail < R("0.0006"))
    require(strength > R("1.920") and beta*R("1.920") > R("0.0554"))
    print("lower derivative, u^2, first, third, tail, strength", d, u2, first, third, tail, strength)
    for k in range(3, 61):
        m = 4*k-2
        for n in (1, 2):
            gap = m*(uniform_moment(n*k)-uniform_moment(n*(k-1)))-uniform_moment(n*m)
            require(gap < 0, k, n, gap)
            if n == 2:
                scaled = R(k).sqrt()*pi/2*R(gap.numerator)/gap.denominator
                require(scaled < R("-0.0119"))
            if k == 3:
                exact = (Fraction(-1163, 199584), Fraction(-514143048943631, 29028944415744000))
                require(gap == exact[n-1], n, gap)
                print("K=3, summands", n, "G", gap)


if __name__ == "__main__":
    require(ctx.prec == 140, ctx.prec)
    lower()
    uniform()
    check_finite()
    print("All 140-bit Arb certificate checks passed.")
