"""Checks of the examples, tables and Lean references printed in paper/rogers_veraart_bailouts.tex.

Uses explicit exceptions, not assert, so `python3 -O` cannot disable it.
"""
import math
import re
from fractions import Fraction as F
from pathlib import Path

from scipy.integrate import quad

import verify_unbalanced as vu

ROOT = Path(__file__).resolve().parent
TEX = ROOT.parent / 'paper.tex'


def check(ok, msg):
    if not ok:
        raise ValueError(msg)
    print('ok:', msg)


def c(a, b):
    return (1 - b * b) / (2 * (1 - b * b + a * b))


def triangle(a, b):
    return (1 - b**3) / (3 * (1 - b**3 + a * b * b))


def delta(a, b):
    if a <= b:
        return (1 - b)**2 * (a + b) / 6
    return (1 - b) * a * (1 - b - b * (a - b)) / (8 * (1 + b * (a - b)))


def D(a, b):
    a, b = float(a), float(b)
    def J(x):
        return x if b == 0 else math.log1p(b * x / (1 - b)) / b
    return (1 - b) * quad(lambda x: J(x) if a == 0 else -math.expm1(-a * J(x)) / a, 0, 1, epsabs=1e-13)[0]


def score(path, a, b, sign):
    """Record score of a finite path. sign=-1: weak running minima, sign=+1: weak running maxima."""
    best, seen, total = path[0], 0, F(0)
    for k in range(1, len(path)):
        if sign * path[k] >= sign * best:
            total += (b - a)**seen * b**(k - 1 - seen)
            seen, best = seen + 1, path[k]
    return total


def half_up(x, places):
    """Exact half-up rounding of a nonnegative Fraction, so that ties are not left to floating point."""
    return F(math.floor(x * 10**places + F(1, 2)), 10**places)


def phi(L, a, b, s, p):
    n = len(L)
    w = [sum(row) for row in L]
    inflow = [sum(L[j][i] * p[j] / w[j] for j in range(n)) for i in range(n)]
    return [w[i] if s[i] + inflow[i] >= w[i] else a * s[i] + b * inflow[i] for i in range(n)]


def examples():
    # Section 3: feasible for the order (1,2,3) at (a,b) = (1,0), but not clearing.
    L = [[F(0), F(1), F(1)], [F(1), F(0), F(0)], [F(1), F(0), F(0)]]
    s = [F(0), F(2), F(0)]
    Hs = [sum(L[j][i] / sum(L[j]) * s[j] for j in range(i, 3)) for i in range(3)]
    h = [sum(L[j][i] for j in range(i, 3)) for i in range(3)]
    check(all(s[i] + Hs[i] >= h[i] for i in range(3)) and phi(L, F(1), F(0), s, [F(0), F(1), F(0)])
          == [F(0), F(1), F(0)], 'feasible point that does not clear')

    a, b = F(1), F(1, 2)
    path = [2, 4, 1] + [2, 3] * 40
    s = score(path, a, b, -1), score(path, a, b, 1)
    check(s == (F(1, 2), F(1)), 'pathwise example: minus score 1/2, plus score 1')
    check(sum(s) == F(3, 2) and (1 + b) / (1 - b * (b - a)) == F(6, 5), 'pathwise example: 3/2 exceeds 6/5')

    a, b = F(2, 5), F(3, 5)
    check((1 - b) / (1 - b + a) == F(1, 2) and c(a, b) == F(4, 11), 'self-loop example: 1/2 exceeds 4/11')

    # Figure: path 4,6,3,5,7,2,4,7,1,3 at a = 1/5, b = 1/2, so r = 3/10.
    fig, a, b = [4, 6, 3, 5, 7, 2, 4, 7, 1, 3], F(1, 5), F(1, 2)
    r = b - a
    check(score(fig, a, b, -1) == b + r * b**3 + r**2 * b**5, 'figure: minus score')
    check(score(fig, a, b, 1) == 1 + r * b**2 + r**2 * b**4, 'figure: plus score')

    t = F(1, 10**9)     # a = theta (1-b), b -> 1
    for theta in (F(0), F(1), F(3)):
        check(abs(c(theta * t, 1 - t) - 1 / (2 + theta)) < F(1, 10**8), f'corner limit along theta={theta}')
    check(triangle(F(1), F(1, 2)) == F(7, 27) and abs(D(1, .5) - .25) < 1e-10, 'netting: 7/27 > 1/4 at (1,1/2)')


def tables(tex):
    for tag, funcs in (('ctable', None), ('nettable', (c, lambda a, b: c(a, b) - delta(a, b), D, triangle))):
        block = re.search(rf'% BEGIN {tag}\n(.*?)% END {tag}', tex, re.S)
        check(block is not None, f'{tag} found in the manuscript')
        body = re.sub(r'\\(top|mid|bottom)rule', '', block[1])
        rows = [[x.strip() for x in row.split('&')] for row in body.split('\\\\') if '&' in row]
        if funcs is None:
            bs = [F(x) for x in rows[0][1:]]
            pairs = [(F(row[0]), b, F(x)) for row in rows[1:] for b, x in zip(bs, row[1:])]
            good = all(half_up(c(a, b), 3) == x for a, b, x in pairs)
        else:
            pairs = [(F(row[0]), F(row[1]), [F(x) for x in row[2:6]]) for row in rows]
            good = all(half_up(F(f(a, b)), 4) == x for a, b, xs in pairs for f, x in zip(funcs, xs))
        check(good and len(pairs) == (25 if funcs is None else 10), f'{tag}: all {len(pairs)} rows or entries recomputed')


def open_networks(tex):
    """Check exact rounding even in the radical phase."""
    block = re.search(r'% BEGIN opentable\n(.*?)% END opentable', tex, re.S)
    check(block is not None, 'opentable found in the manuscript')
    rows = [[x.strip() for x in row.split('&')] for row in block[1].split('\\\\') if '&' in row]
    for sa, sb, ph, bal, sharp in rows:
        a, b = F(sa), F(sb)
        expected = 'edge' if b == 1 else vu.phase(a, b)
        balanced = c(a, b) if b < 1 else F(a == 0, 2)
        h = F(sharp)
        eps = F(1, 20000)
        check(ph == expected and half_up(balanced, 4) == F(bal)
              and vu.below_star(h-eps, a, b) and not vu.below_star(h+eps, a, b),
              f'opentable: ({sa}, {sb}) {ph}')
    check(len({tuple(row[:2]) for row in rows}) == len(rows) == 9, 'opentable: 9 distinct rows')
    a, b = F(2, 5), F(9, 10)
    C = vu.c_three(a, b)
    check(all(f'{float(half_up(100*h, 1)):.1f}\\%' in tex for h in (c(a, b), C)),
          'introduction: balanced and solvent percentages')

    ex = tex.split(r'\label{ex:clip}', 1)[1].split(r'\end{example}', 1)[0]
    small, large = vu.counterexample(True), vu.counterexample(False)
    numbers = re.findall(r'\\frac\{(\d+)\}\{(\d+)\}', ex)
    check(all(token in ex for token in ('(2/5,9/10)', '(1000,1250/1081)', 'w=1/1000',
                                       'u=1081/1250', 'q=9/20', 'Q=1/10', 'C=48/155'))
          and numbers == [(str(f.numerator), str(f.denominator)) for f in (small, C, large)]
          and small < C < large and ex.count('<') == 2 and ex.index('t=Q') < ex.index('t=q'),
          'positive-claim example: clipped and unclipped means from direct solves')

    a, b = F(2, 5), F(3, 4)
    m = vu.rate(F(0), a, b)

    def repeat_slack(t):
        return 1-b+(b-a)*vu.c_three(a, b)*(1+t)-(b-a)/b

    check(f'${repeat_slack(2*m)}$ at $t=2m$' in tex and f'${repeat_slack(m)}$ at $t=m$' in tex,
          'repeat diagnostic at both rate sums')

    table = re.search(r'% BEGIN bernstein\n(.*?)% END bernstein', tex, re.S)
    check(table is not None, 'Bernstein table found')
    rows = [[x.strip() for x in row.split('&')] for row in table[1].split('\\\\') if '&' in row]
    check([row[0] for row in rows] == [f'{i}{j}' for i in range(3) for j in range(3)]
          and all(len(row) == 17 for row in rows)
          and [int(v) for row in rows for v in row[1:]] == vu.certificate(),
          'all 144 scaled Bernstein entries in lexicographic order')
    check('minimum is $0$, the maximum $4608$ and the sum $327336$. Five entries vanish.' in tex
          and '460 orders, 180 bank means, 30 zero claims' in tex
          and '144 integer coefficients' in tex, 'certificate and clearing summaries')


def phase_figure(tex):
    def points(curve):
        return [tuple(map(float, p)) for p in re.findall(r'\(([\d.]+),([\d.]+)\)', curve)]

    for name, side in [('lowerphase', lambda a, b: vu.phase(a, b) == 'I'),
                       ('upperphase', lambda a, b: vu.phase(a, b) != 'III'),
                       ('clipline', lambda a, b: b*(b-a) <= 1-b)]:
        curve = re.search(r'\\def\\' + name + r'\{([^}]+)\}', tex)
        pts = points(curve[1])
        check(len(pts) == 41 and pts[-1] == (1, 1) and 'plot coordinates {\\' + name + '}' in tex
              and all(a == i/40 and side(a, b-1e-6) and not side(a, b+1e-6)
                      for i, (a, b) in enumerate(pts[:-1])), f'figure: {name} boundary')

    slices = re.findall(r'% slice a=([\d.]+)\s+\\draw[^\n]+plot coordinates \{([^}]+)\}', tex)
    check([F(a) for a, _ in slices] == [F(1, 5), F(1, 2), F(4, 5), F(1)], 'figure: four slices')
    for a, data in slices:
        pts = points(data)
        check(len(pts) >= 51 and pts[0] == (0, .5) and pts[-1][0] == 1
              and all(b < d for (b, _), (d, _) in zip(pts, pts[1:]))
              and all(abs(vu.c_star(float(a), b)-h) <= 1.1e-6 for b, h in pts),
              f'figure: c* at all plotted points for a={a}')


FULL_SQUARE = {'OpenNetwork.' + name for name in (
    'clippedRate', 'plackettLuceWeight', 'perBank_expectation_le',
    'bailoutCost_le_twoBankConst', 'isLUB_solvent_all',
)}


def lean_names(tex):
    declared = {}
    head = re.compile(r'(?:@\[[^]]+\]\s*)?(?:(?:noncomputable|protected|public)\s+)*'
                      r'(?:theorem|lemma|def|abbrev|structure)\s+([\w.]+)')
    for f in sorted((ROOT.parents[2] / 'lean' / 'rogers-veraart' / 'RogersVeraart').glob('*.lean')):
        spaces = []
        for line in f.read_text().splitlines():
            line = line.strip()
            if line.startswith('namespace '):
                spaces += line.split()[1].split('.')
            elif line.startswith('end ') and spaces:
                closing = line.split()[1].split('.')
                if spaces[-len(closing):] == closing:
                    del spaces[-len(closing):]
            elif head.match(line):
                name = head.match(line)[1]
                full = name[len('_root_.'):] if name.startswith('_root_.') else '.'.join(spaces + [name])
                declared[full] = f.name
    cited = set(re.findall(r'\\lean\{([^}]+)\}', tex))
    unknown = {x for x in cited if f'RogersVeraart.{x}' not in declared}
    check(FULL_SQUARE <= cited, 'all five FullSquare names cited')
    root = ROOT.parents[2] / 'lean' / 'rogers-veraart'
    source = root / 'RogersVeraart' / 'FullSquare.lean'
    built = root / '.lake' / 'build' / 'lib' / 'lean' / 'RogersVeraart' / 'FullSquare.olean'
    # During concurrent development only these five exact names may be pending.
    # Once the module has built, require all five just like earlier declarations.
    pending = set()
    if not built.exists() or (source.exists() and source.stat().st_mtime > built.stat().st_mtime):
        pending = unknown & FULL_SQUARE
    check(len(cited) >= 60 and not (unknown - pending),
          f'{len(cited-pending)} Lean names resolved, unexpected missing names {sorted(unknown-pending)}')
    opened = {x for x in cited if x.startswith('OpenNetwork') and x not in pending}
    check(len(opened) > 20 and all(declared[f'RogersVeraart.{x}'] ==
          ('FullSquare.lean' if x in FULL_SQUARE else 'Unbalanced.lean') for x in opened),
          f'{len(opened)} OpenNetwork names in the expected modules')
    if pending:
        print('pending FullSquare build:', ', '.join(sorted(pending)))


def hygiene(tex):
    check(tex.isascii(), 'the manuscript is pure ASCII')
    check(all(s in tex for s in (r'\author{James Kurz}', r'\email{james.kurz@gmail.com}',
          'https://orcid.org/0009-0005-1784-7675', 'https://doi.org/10.5281/zenodo.25570879'))
          and not re.search(r'\\(?:address|affiliation)\{', tex), 'author and archive metadata')
    check(not re.search(r'clocktest|prop:gap|linear.clock|'
                        r'\b(?:breakthrough|revolutionary|game-changing|next-generation)\b', tex, re.I),
          'no obsolete labels or promotional phrasing')
    labels = re.findall(r'\\label\{([^}]+)\}', tex)
    refs = set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}', tex))
    check(len(labels) == len(set(labels)) and refs <= set(labels), f'{len(refs)} references resolve')


if __name__ == '__main__':
    examples()
    source = TEX.read_text()
    tables(source)
    open_networks(source)
    phase_figure(source)
    lean_names(source)
    hygiene(source)
    print('paper_checks PASSED')
