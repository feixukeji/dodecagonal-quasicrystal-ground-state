"""Exact verification of the certificate for the inequality between stars
(Proposition "certificate principle" and Theorem "inequality between stars" of the paper).

Usage:  python verify_star_interaction.py [certificates/star_interaction.json]

Only rational numbers, exact zero tests in square-root towers (sqrt_tower.py) and Arb
intervals are used.  No floating-point solver and no code from generators/ is involved.

Notation as in the paper: a wavevector on the circle |k|=1 is "short", one on |k|=q is
"long", q = 2 cos(pi/12).  A decomposition s = k + k' into wavevectors on the circles has
a type SS, LL, SL+ (short vector on the left of s) or SL- (on the right).  Checked:

  (C3) for every zero-sum quadruple without two opposite vectors and not contained in one
       star, the values of its three pairings sum to 3:
         a. the three values listed for each quadruple of the certificate sum to 3, and
            the matrix entries they define (together with their mirror images) do not
            conflict.  A quadruple is determined by s and the two decomposition types,
            so every quadruple that reads one of these entries is a rotation or a mirror
            image of a listed one;
         b. every quadruple with two vectors in the same star reads only such entries
            (they are enumerated here, and their sums are recomputed).
       All other quadruples use only the general affine formulas, for which the sum is
       identically 3.
  (C2) g(|k+l|) + g(|k-l|) <= 3 - kappa, which reduces to d(t) + d(2R - t) <= 0 for the
       finitely many diagonal corrections d.
  (C1) G(s) is positive semidefinite: by interval LDL^T at the frequencies with modified
       entries, and at the endpoints of four intervals for all other frequencies.
"""
import sys, json, itertools, os
from fractions import Fraction
from flint import arb, fmpq
from sqrt_tower import X, sqrt, SQRT3

HALF = Fraction(1, 2)
Q2 = X.of(2) + SQRT3                       # q^2
QQ = sqrt(Q2)                              # q
RSQ = {'SS': (X.of(1), X.of(1)), 'LL': (Q2, Q2), 'SL': (X.of(1), Q2)}
RSUM = {'SS': X.of(2), 'LL': Q2 * 2, 'SL': Q2 + 1}       # r1^2 + r2^2
TYPES = ('SS', 'LL', 'SL+', 'SL-')


def fail(msg):
    raise SystemExit('REJECTED: ' + str(msg))


def check(cond, *msg):
    if not cond:
        fail(msg)


def family(t):
    return t[:2]


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[0], -a[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def norm2(a):
    return a[0] * a[0] + a[1] * a[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def vzero(a):
    return a[0].is_zero() and a[1].is_zero()


# D: the twelve short vectors zeta^j and the twelve long vectors zeta^j (1+zeta)
ZETA = (SQRT3 * HALF, X.of(HALF))
POW = [(X.of(1), X())]
for _ in range(11):
    POW.append(cmul(POW[-1], ZETA))
ONEZ = (X.of(1) + ZETA[0], ZETA[1])
D = POW + [cmul(p, ONEZ) for p in POW]


def is_short(v):
    n = norm2(v)
    if (n - 1).is_zero():
        return True
    check((n - Q2).is_zero(), 'vector not on the two circles')
    return False


def same_star(a, b):
    """True if b = a times some zeta^j or zeta^j (1+zeta)^(+-1)."""
    sa, sb = is_short(a), is_short(b)
    if not sa and sb:
        a, b = b, a
        sa, sb = sb, sa
    mults = POW if sa == sb else D[12:]
    ax, ay, bx, by = a[0].ball(), a[1].ball(), b[0].ball(), b[1].ball()
    for m in mults:
        mx, my = m[0].ball(), m[1].ball()
        dx = bx - (mx * ax - my * ay)
        dy = by - (mx * ay + my * ax)
        if dx > 0 or dx < 0 or dy > 0 or dy < 0:
            continue                      # proved unequal by intervals
        w = cmul(m, a)
        if vzero((b[0] - w[0], b[1] - w[1])):
            return True
    return False


def decompositions(s):
    """All decompositions s = k + k' as {type: (k, k')}.  For SS and LL, k is on the left
    of s; for SL, k is the short vector."""
    F = norm2(s)
    check(F.sign() > 0, 's = 0')
    iF = F.inv()
    out = {}
    for name in ('SS', 'LL', 'SL'):
        a2, b2 = RSQ[name]
        alpha = (F + a2 - b2) * iF * HALF
        h2 = a2 - alpha * alpha * F                  # squared height
        sg = h2.sign()
        if sg < 0:
            continue
        beta = sqrt(h2 * iF)
        base = (alpha * s[0], alpha * s[1])
        perp = (-s[1] * beta, s[0] * beta)
        k = add(base, perp)
        first = (k, add(s, neg(k)))
        if name != 'SL':
            out[name] = first
        else:
            out['SL+'] = first
            if sg > 0:
                k = add(base, neg(perp))
                out['SL-'] = (k, add(s, neg(k)))
    return out


def pair_type(s, x, y):
    """Type of the unordered pair {x, y} with x + y = s."""
    check(vzero((x[0] + y[0] - s[0], x[1] + y[1] - s[1])), 'pair does not sum to s')
    sx, sy = is_short(x), is_short(y)
    if sx and sy:
        return 'SS'
    if not sx and not sy:
        return 'LL'
    k = x if sx else y
    return 'SL+' if det(s, k).sign() >= 0 else 'SL-'


PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def mirror(t):
    return {'SS': 'SS', 'LL': 'LL', 'SL+': 'SL-', 'SL-': 'SL+'}[t]


_QCACHE = {}


def quadruple(label):
    """["Q", i, j, T]: k1 = D[i], k2 = D[j] and the decomposition of type T of -(k1+k2).
    ["E", Q, p, A, B]: with s = the sum of the first pair of pairing p of Q, the quadruple
    (-(decomposition A of s), decomposition B of s)."""
    key = json.dumps(label)
    if key in _QCACHE:
        return _QCACHE[key]
    if label[0] == 'Q':
        _, i, j, dec = label
        k1, k2 = D[i], D[j]
        k3, k4 = decompositions(neg(add(k1, k2)))[dec]
        M = (k1, k2, k3, k4)
    else:
        _, qlab, p, sa, sb = label
        base = quadruple(qlab)
        (a, b), _cd = PAIRINGS[p]
        s = add(base[a], base[b])
        d = decompositions(s)
        M = (neg(d[sa][0]), neg(d[sa][1]), d[sb][0], d[sb][1])
    _QCACHE[key] = M
    return M


class Frequencies:
    """Exact classification of the values of |s|^2."""

    def __init__(self):
        self.vals, self.balls = [], []

    def index(self, F):
        b = F.ball()
        for n, (v, vb) in enumerate(zip(self.vals, self.balls)):
            d = b - vb
            if d > 0 or d < 0:
                continue
            if F.eq(v):
                return n
        self.vals.append(F)
        self.balls.append(b)
        return len(self.vals) - 1


FQ = Frequencies()


def rat_ball(x):
    return arb(fmpq(x.numerator, x.denominator))


def positive_definite(M):
    """Interval LDL^T; True only if every pivot is proved positive."""
    n = len(M)
    A = [row[:] for row in M]
    for c in range(n):
        if not A[c][c] > 0:
            return False
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for k in range(c + 1, n):
                A[r][k] = A[r][k] - f * A[c][k]
    return True


def analyse(M):
    """For a zero-sum quadruple without opposite vectors and not inside one star, return
    (which pairings contain a same-star pair,
     for the other pairings the key (frequency index, type, type) of the matrix entry)."""
    total = add(add(M[0], M[1]), add(M[2], M[3]))
    check(vzero(total), 'quadruple does not sum to zero')
    sm = {}
    for a, b in itertools.combinations(range(4), 2):
        check(not vzero(add(M[a], M[b])), 'quadruple with opposite vectors')
        sm[(a, b)] = same_star(M[a], M[b])
    check(not all(sm[(0, i)] for i in (1, 2, 3)), 'all four vectors in one star')
    tied = [sm[p] or sm[r] for p, r in PAIRINGS]
    check(sum(tied) <= 1, 'two pairings contain same-star pairs')
    keys = []
    for p, ((a, b), (c, d)) in enumerate(PAIRINGS):
        if tied[p]:
            keys.append(None)
            continue
        s = add(M[a], M[b])
        ta = pair_type(s, neg(M[c]), neg(M[d]))
        tb = pair_type(s, M[a], M[b])
        check(ta != tb, 'equal types in one pairing')
        keys.append((FQ.index(norm2(s)), ta, tb))
    return tied, keys


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'certificates', 'star_interaction.json')
    C = json.load(open(path))
    kappa = Fraction(C['kappa'])
    check(kappa == Fraction(17, 20), 'the paper uses kappa = 17/20')
    P = {k: Fraction(v) for k, v in C['params'].items()}
    print('kappa =', kappa)
    print('parameters:', ', '.join('%s = %s' % (k, v) for k, v in P.items()))

    def general(f, t1, t2):
        """General affine formulas for the off-diagonal entries, in exact arithmetic."""
        t = FQ.vals[f]
        key = tuple(sorted((family(t1), family(t2))))
        g, a1 = P['g'], P['a1']
        if key == ('LL', 'SS'):
            return X.of(a1) + t * g
        if key == ('SL', 'SL'):
            return (X.of(3 - a1) - (Q2 * 2 + 2) * g) * HALF + t * g
        if key == ('SL', 'SS'):
            return X.of(1) + (t - (Q2 + 3) * Fraction(1, 3)) * P['g1']
        if key == ('LL', 'SL'):
            return X.of(1) + (t - (Q2 * 3 + 1) * Fraction(1, 3)) * P['g2']
        fail(key)

    # ---------- (C3a): listed quadruples ----------
    registry = {}
    Ms = []
    for n, item in enumerate(C['quadruples']):
        M = quadruple(item['label'])
        w = [Fraction(v) for v in item['shares']]
        check(sum(w) == 3, 'shares do not sum to 3', n)
        tied, keys = analyse(M)
        Ms.append(M)
        for p in range(3):
            if tied[p]:
                check(w[p] == 0, 'non-zero share on a same-star pairing', n)
                continue
            f, ta, tb = keys[p]
            for x, y in ((ta, tb), (mirror(ta), mirror(tb))):
                key = (f, frozenset((x, y)))
                if key in registry:
                    check(registry[key] == w[p], 'conflicting entries', n, p, registry[key], w[p])
                registry[key] = w[p]
    print('(C3a) listed quadruples: %d, modified matrix entries: %d' % (len(Ms), len(registry)))

    def pairing_sum(M):
        tied, keys = analyse(M)
        total = X()
        for p in range(3):
            if tied[p]:
                continue
            f, ta, tb = keys[p]
            key = (f, frozenset((ta, tb)))
            total = total + (X.of(registry[key]) if key in registry else general(f, ta, tb))
        return total

    # ---------- (C3b): every quadruple with two vectors in one star ----------
    count = 0
    special = set()
    for i in range(24):
        for j in range(24):
            u = add(D[i], D[j])
            if vzero(u):
                continue
            for dec, (k3, k4) in decompositions(neg(u)).items():
                if same_star(D[0], k3) and same_star(D[0], k4):
                    continue
                check(not same_star(D[0], k3) and not same_star(D[0], k4), 'three vectors in one star')
                M = (D[i], D[j], k3, k4)
                if any(vzero(add(M[a], M[b])) for a, b in itertools.combinations(range(4), 2)):
                    continue
                tied, keys = analyse(M)
                check(any(tied), 'expected a same-star pair')
                count += 1
                for p in range(3):
                    if tied[p]:
                        continue
                    f, ta, tb = keys[p]
                    check((f, frozenset((ta, tb))) in registry, 'quadruple not covered', i, j, dec, p)
                    special.add(f)
                check(pairing_sum(M).eq(X.of(3)), 'pairing values do not sum to 3', i, j, dec)
    print('(C3b) quadruples with a same-star pair: %d checked, %d frequencies' % (count, len(special)))

    # ---------- (C2): diagonal corrections ----------
    dg = {}
    for item in C['diag']:
        M = Ms[item['quadruple']]
        (a, b), _cd = PAIRINGS[item['slot']]
        F = norm2(add(M[a], M[b]))
        p = item['family']
        if item['partner']:
            F = RSUM[p] * 2 - F
        key = (FQ.index(F), p)
        check(key not in dg, 'duplicate diagonal correction', item)
        dg[key] = Fraction(item['value'])
    for (f, p), v in list(dg.items()):
        Ft = RSUM[p] * 2 - FQ.vals[f]
        other = 0
        if Ft.sign() > 0:
            other = dg.get((FQ.index(Ft), p), 0)
        check(v + other <= 0, 'diagonal constraint violated', f, p, v, other)
    print('(C2)  diagonal corrections: %d checked' % len(dg))

    # ---------- (C1): positivity ----------
    k_b = rat_ball(kappa)
    q2b = Q2.ball()

    def gdiag(p, f, t):
        v = (3 - k_b) / 2 + rat_ball(P['e' + p]) * (RSUM[p].ball() - t)
        if f is not None and (f, p) in dg:
            v = v + rat_ball(dg[(f, p)])
        return v

    def goff(t1, t2, t):
        key = tuple(sorted((family(t1), family(t2))))
        g = rat_ball(P['g'])
        a1 = rat_ball(P['a1'])
        if key == ('LL', 'SS'):
            return a1 + g * t
        if key == ('SL', 'SL'):
            return (3 - a1 - g * (2 + 2 * q2b)) / 2 + g * t
        if key == ('SL', 'SS'):
            return 1 + rat_ball(P['g1']) * (t - (3 + q2b) / 3)
        if key == ('LL', 'SL'):
            return 1 + rat_ball(P['g2']) * (t - (1 + 3 * q2b) / 3)
        fail(key)

    nmat = 0
    for f in sorted({f for f, _ in registry} | {f for f, _ in dg}):
        F = FQ.vals[f]
        dec = decompositions((sqrt(F), X()))
        cross = [t for t in TYPES if t in dec and not same_star(*dec[t])]
        if not cross:
            continue
        t = F.ball()
        M = []
        for a in cross:
            row = []
            for b in cross:
                if a == b:
                    row.append(gdiag(family(a), f, t))
                else:
                    key = (f, frozenset((a, b)))
                    row.append(rat_ball(registry[key]) if key in registry else goff(a, b, t))
            M.append(row)
        check(positive_definite(M), 'matrix not positive definite', float(t), cross)
        nmat += 1
    print('(C1)  frequencies with modified entries: %d matrices positive definite' % nmat)

    # all other frequencies: entries are affine in t = |s|^2, check the interval endpoints
    qb = QQ.ball()
    ends = [arb(0), (qb - 1) ** 2, arb(4), (qb + 1) ** 2, 4 * q2b]
    intervals = [('SS', 'LL'), ('SS', 'LL', 'SL'), ('LL', 'SL'), ('LL',)]
    r2 = arb(2).sqrt()
    for iv, types in enumerate(intervals):
        for t in (ends[iv], ends[iv + 1]):
            def ent(a, b):
                if a == b == 'SL':
                    return gdiag('SL', None, t) + goff('SL+', 'SL-', t)
                if a == b:
                    return gdiag(a, None, t)
                v = goff(a, b, t)
                return v * r2 if 'SL' in (a, b) else v
            M = [[ent(a, b) for b in types] for a in types]
            check(positive_definite(M), 'general matrix not positive definite', iv)
            if 'SL' in types:
                check(gdiag('SL', None, t) - goff('SL+', 'SL-', t) > 0, 'antisymmetric part', iv)
    print('(C1)  general frequencies: positive definite at the endpoints of all four intervals')
    print('ACCEPTED: the inequality between stars holds with kappa =', kappa)


if __name__ == '__main__':
    main()
