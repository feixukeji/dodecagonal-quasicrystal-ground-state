"""Finite computations used in the section on a finite penalty (standard library only,
exact arithmetic).

 1. Rank lemma: the matrices n(d) n(d)^T, d in D, span all symmetric 4x4 matrices, where
    n(d) are the coordinates of d in the basis 1, zeta, zeta^2, zeta^3.
 2. Planes spanned over Q by two vectors of D: at most three pairs +-d; three pairs form a
    triad; two pairs have no sum or difference in D.
 3. Frequency gaps: non-zero sums of at most six vectors of D have modulus >= 2 - sqrt3;
    sums of at most three vectors of D that are not in D stay at distance >= 0.03 from the
    two circles.
 4. The second-order coefficient e1(t) of the ground-state energy.
"""
from fractions import Fraction as F
import itertools, math, collections


def fail(msg):
    raise SystemExit('REJECTED: ' + str(msg))


def check(cond, *msg):
    if not cond:
        fail(msg)


def times_zeta(v):
    a, b, c, d = v
    return (-d, a, b + d, c)


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def neg(u):
    return tuple(-x for x in u)


def rotate(v, j):
    for _ in range(j % 12):
        v = times_zeta(v)
    return v


SHORT = [rotate((1, 0, 0, 0), j) for j in range(12)]
LONG = [rotate((1, 1, 0, 0), j) for j in range(12)]
D = SHORT + LONG
check(len(set(D)) == 24, 'D')


def rank(rows):
    rows = [[F(x) for x in r] for r in rows]
    r = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c] / rows[r][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


# ---------------- 1 ----------------
sym = lambda n: [n[i] * n[j] * (1 if i == j else 2) for i in range(4) for j in range(i, 4)]
check(rank([sym(d) for d in D]) == 10, 'rank lemma')
print('1. rank of {n(d) n(d)^T}: 10')

# ---------------- 2 ----------------
reps = [d for i, d in enumerate(D) if neg(d) not in D[:i]]
check(len(reps) == 12, 'representatives')
Dset = set(D)
planes = set()
for a, b in itertools.combinations(reps, 2):
    if rank([list(a), list(b)]) < 2:
        continue
    planes.add(frozenset(c for c in reps if rank([list(a), list(b), list(c)]) == 2))
stat = collections.Counter()
for P in planes:
    P = sorted(P)
    n = len(P)
    check(n in (2, 3), 'more than three pairs in a plane')
    triads = [(x, y, z) for x, y, z in itertools.combinations(P, 3) for sy in (1, -1) for sz in (1, -1)
              if add(add(x, tuple(sy * v for v in y)), tuple(sz * v for v in z)) == (0, 0, 0, 0)]
    sums = [add(x, tuple(s * v for v in y)) for x, y in itertools.combinations(P, 2) for s in (1, -1)]
    if n == 3:
        check(len(triads) == 1, 'three pairs without a triad')
    else:
        check(not any(w in Dset for w in sums), 'two pairs with a sum in D')
    stat[n] += 1
print('2. planes spanned by vectors of D: %d with three pairs, %d with two' % (stat[3], stat[2]))


# ---------------- Q(sqrt3) ----------------
def Q(a, b=0):
    return (F(a), F(b))


qa = lambda x, y: (x[0] + y[0], x[1] + y[1])
qm = lambda x, y: (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qinv(x):
    n = x[0] ** 2 - 3 * x[1] ** 2
    return (x[0] / n, -x[1] / n)


def qsign(x):
    a, b = x
    if a >= 0 and b >= 0:
        return 0 if a == b == 0 else 1
    if a <= 0 and b <= 0:
        return -1
    s = 1 if a * a > 3 * b * b else -1
    return s if a > 0 else -s


less = lambda x, y: qsign((y[0] - x[0], y[1] - x[1])) > 0
val = lambda x: float(x[0]) + float(x[1]) * math.sqrt(3)


def norm2(v):
    cs = {0: Q(1), 1: (F(0), F(1, 2)), 2: Q(F(1, 2)), 3: Q(0)}
    t = Q(0)
    for i in range(4):
        for j in range(4):
            t = qa(t, qm(Q(v[i] * v[j]), cs[abs(i - j)]))
    return t


q2 = Q(2, 1)
check(all(norm2(d) == Q(1) for d in SHORT) and all(norm2(d) == q2 for d in LONG), 'lengths')

# ---------------- 3 ----------------
level = {(0, 0, 0, 0)}
allsums = set(level)
small = Q(7, -4)                  # (2 - sqrt3)^2
for m in range(1, 7):
    level = {add(s, d) for s in level for d in D}
    allsums |= level
    check(all(s == (0, 0, 0, 0) or not less(norm2(s), small) for s in level), 'small sum')
    if m <= 3:
        for s in level:
            if s in Dset:
                continue
            n = norm2(s)
            for lo, hi in ((F(94, 100), F(107, 100)), (F(361, 100), F(386, 100))):
                check(less(n, Q(lo)) or less(Q(hi), n), 'sum close to a circle', s, val(n))
print('3. non-zero sums of <= 6 vectors have modulus >= 2 - sqrt3; sums of <= 3 vectors '
      'outside D have |s|^2 outside [0.94, 1.07] and [3.61, 3.86]')


# ---------------- 4 ----------------
def W(v):
    n = norm2(v)
    a = qa(Q(1), (-n[0], -n[1]))
    b = qa(q2, (-n[0], -n[1]))
    c = qm(a, b)
    return qm(c, c)


c2 = collections.Counter(add(a, b) for a in D for b in D)
c3 = collections.Counter()
for s, m in c2.items():
    for d in D:
        c3[add(s, d)] += m
e = {4: Q(0), 5: Q(0), 6: Q(0)}
for s in set(c2) | set(c3):
    if s in Dset:
        continue
    w = W(s)
    check(w != Q(0), 'W vanishes off D')
    iw = qinv(qm(Q(4), w))
    A, B = c2.get(s, 0), c3.get(s, 0)         # g_s = -3 t^2 A + 4 t^3 B
    for k, v in ((4, 9 * A * A), (5, -24 * A * B), (6, 16 * B * B)):
        e[k] = qa(e[k], qm(Q(v), iw))
check(e[4] == Q(51702, -29544) and e[5] == Q(-1905792, 1089024), 'coefficients quoted in the paper')
print('4. e1(t) = c4 t^4 + c5 t^5 + c6 t^6 with')
for k in (4, 5, 6):
    print('   c%d = (%s) + (%s) sqrt3  ~ %.6f' % (k, e[k][0], e[k][1], val(e[k])))
e1 = lambda t: tuple(sum(e[k][i] * t ** k for k in e) for i in range(2))
for t in (F(4, 141), F(5, 141)):
    print('   e1(%s) ~ %.6e' % (t, val(e1(t))))
# e1'(t) = t^3 (4 c4 + 5 c5 t + 6 c6 t^2): the quadratic has no real root and c4 > 0
disc = qa(qm(Q(25), qm(e[5], e[5])), qm(Q(-96), qm(e[4], e[6])))
check(qsign(disc) < 0 and qsign(e[4]) > 0, 'e1 is not increasing')
print('   e1 is increasing for all t > 0 (negative discriminant)')
t0 = F(4, 141)
a1 = val(e1(t0)) / (24 * float(t0) ** 2)
print('   a1 = e1(4/141) / (24 (4/141)^2) ~ %.8f' % a1)
print('ACCEPTED')
