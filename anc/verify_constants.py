"""Exact checks of three finite computations in the paper (rationals and Q(sqrt3),
standard library only).

 1. The condition -e(r) > (16/141 - r)^2 / (2 kappa) used in the proof of the main theorem,
    for r = 12t - 282t^2 with t in (4/141, 5/141] and kappa = 17/20.
 2. The example showing that the constant kappa in the inequality between stars cannot
    exceed 3/2.
 3. The Hessian of P_t at the dodecagonal field inside one star: positivity and spectrum.
"""
from fractions import Fraction as F
import itertools, collections


def fail(msg):
    raise SystemExit('REJECTED: ' + str(msg))


def check(cond, *msg):
    if not cond:
        fail(msg)


# ---------------- 1. reduction condition ----------------
kappa = F(17, 20)
t0, t1 = F(4, 141), F(5, 141)
r = lambda t: 12 * t - 282 * t * t
e = lambda t: 96 * t ** 3 - 3384 * t ** 4
delta = lambda t: F(16, 141) - r(t)
check(r(t0) == F(16, 141) and r(t1) == F(10, 141), 'endpoints')
# h(s) = 2 kappa 3384 (s+t0)^3 - s (282 s+4)^2 and -e - delta^2/(2 kappa) = s h(s)/(2 kappa), s = t - t0
c = 2 * kappa * 3384
h = [c * t0 ** 3, c * 3 * t0 ** 2 - 16, c * 3 * t0 - 2 * 282 * 4, c - 282 ** 2]
for k in range(1, 6):                      # two polynomials of degree 4 in s
    s = (t1 - t0) * F(k, 5)
    t = t0 + s
    check(-e(t) - delta(t) ** 2 / (2 * kappa) == s * sum(co * s ** i for i, co in enumerate(h)) / (2 * kappa),
          'factorisation')
check(h[1] < 0 and h[2] < 0 and h[3] < 0, 'h is not decreasing')
check(sum(co * (t1 - t0) ** i for i, co in enumerate(h)) > 0, 'h(1/141) <= 0')
print('1. reduction condition holds on (4/141, 5/141]; h(1/141) =',
      sum(co * (t1 - t0) ** i for i, co in enumerate(h)))

# ---------------- 2. upper bound kappa <= 3/2 ----------------
# phi = 2cos(x1) + eps (e^{ik.x} - e^{ik'.x} + c.c.), e1 = (1,0), k short with
# k_x = (sqrt3-3)/4, k' = k + 2 e1.  Elements of Q(sqrt3) are pairs (a, b) = a + b sqrt3.
q3 = lambda a, b=0: (F(a), F(b))
kx = q3(F(-3, 4), F(1, 4))
# |k'|^2 = |k|^2 + 4 k_x + 4 must equal q^2 = 2 + sqrt3
check((1 + 4 * kx[0] + 4, 4 * kx[1]) == q3(2, 1), "|k'| is not q")
# e1 and k are linearly independent (|k_x| < 1), so frequencies are integer combinations of them
amp = {'e1': (1, 0), '-e1': (1, 0), 'k': (1, 1), '-k': (1, 1), "k'": (-1, 1), "-k'": (-1, 1)}
vec = {'e1': (1, 0), '-e1': (-1, 0), 'k': (0, 1), '-k': (0, -1), "k'": (2, 1), "-k'": (-2, -1)}
star = {'e1': 0, '-e1': 0, 'k': 1, '-k': 1, "k'": 2, "-k'": 2}


def fourth_moment(names):
    out = collections.defaultdict(int)
    for quad in itertools.product(names, repeat=4):
        if all(sum(vec[n][i] for n in quad) == 0 for i in range(2)):
            coef, deg = 1, 0
            for n in quad:
                coef *= amp[n][0]
                deg += amp[n][1]
            out[deg] += coef
    return out


m4 = fourth_moment(list(amp))
m4s = collections.defaultdict(int)
for b in range(3):
    for d, v in fourth_moment([n for n in amp if star[n] == b]).items():
        m4s[d] += v
M = [collections.defaultdict(int) for _ in range(3)]
for n in amp:
    M[star[n]][2 * amp[n][1]] += amp[n][0] ** 2
cross = collections.defaultdict(int)
for i, j in itertools.permutations(range(3), 2):
    for d1, v1 in M[i].items():
        for d2, v2 in M[j].items():
            cross[d1 + d2] += v1 * v2
num = {d: m4[d] - m4s[d] for d in set(m4) | set(m4s) if m4[d] - m4s[d]}
check(min(num) == 2 and min(d for d in cross if cross[d]) == 2, 'leading order')
check(F(num[2], cross[2]) == F(3, 2), 'ratio')
print('2. the ratio tends to %d/%d = 3/2' % (num[2], cross[2]))


# ---------------- 3. Hessian in one star ----------------
def mz(v):
    a, b, c_, d = v
    return (-d, a, b + d, c_)


def zp(j):
    v = (1, 0, 0, 0)
    for _ in range(j % 12):
        v = mz(v)
    return v


add = lambda u, v: tuple(x + y for x, y in zip(u, v))
neg = lambda u: tuple(-x for x in u)
D = [zp(j) for j in range(12)] + [add(zp(j), zp(j + 1)) for j in range(12)]
IDX = {k: i for i, k in enumerate(D)}
NEG = [IDX[neg(k)] for k in D]
rep = list(range(6)) + list(range(12, 18))           # one vector of each pair +-d


def where(i):
    return (rep.index(i), 1) if i in rep else (rep.index(NEG[i]), -1)


pairs = collections.defaultdict(list)
for i in range(24):
    for j in range(24):
        pairs[add(D[i], D[j])].append((i, j))


def hessian(monomials):
    """Amplitude and phase Hessians at a = 1, with a_d = (1 + rho_d) exp(i theta_d)."""
    Hr = [[F(0)] * 12 for _ in range(12)]
    Hp = [[F(0)] * 12 for _ in range(12)]
    G = [F(0)] * 12
    for co, m in monomials:
        n = collections.Counter()
        sg = collections.Counter()
        for i in m:
            a, s_ = where(i)
            n[a] += 1
            sg[a] += s_
        for a in n:
            G[a] += co * n[a]
            for b in n:
                Hr[a][b] += co * (n[a] * n[b] - (n[a] if a == b else 0))
                Hp[a][b] -= co * sg[a] * sg[b]
    return Hr, Hp, G


M2 = [(1, (i, NEG[i])) for i in range(24)]
M3 = [(1, (i, j, k)) for k in range(24) for (i, j) in pairs.get(neg(D[k]), [])]
M4 = [(1, (i, j, k, l)) for s, L in pairs.items() for (i, j) in L for (k, l) in pairs[neg(s)]]
H2, H3, H4 = hessian(M2), hessian(M3), hessian(M4)
check((len(M2), len(M3), len(M4)) == (24, 192, 3384), 'moments of the dodecagonal field')


def P_hessian(t, part):
    return [[(12 - 282 * t) * H2[part][a][b] - H3[part][a][b] + t * H4[part][a][b]
             for b in range(12)] for a in range(12)]


for t in (t0, t1):
    G = [(12 - 282 * t) * H2[2][a] - H3[2][a] + t * H4[2][a] for a in range(12)]
    check(all(g == 0 for g in G), 'the dodecagonal field is not critical')

# spectrum: H(t) is affine in t; verify the minimal polynomial identity and the traces
spectra = {0: lambda t: {48 * (1 - 17 * t): 9, 48 * (2 - 13 * t): 2, 48 * (47 * t - 1): 1},
           1: lambda t: {72 * (1 - 12 * t): 8, F(0): 4}}


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(12)) for j in range(12)] for i in range(12)]


for part, spec in spectra.items():
    # prod_i (H(t) - lambda_i(t)) has degree <= 3 in t: checking four values of t suffices
    for t in (F(1, 29), F(1, 31), F(1, 33), F(1, 35)):
        H = P_hessian(t, part)
        prod = [[F(int(i == j)) for j in range(12)] for i in range(12)]
        for lam in spec(t):
            prod = mat_mul(prod, [[H[a][b] - (lam if a == b else 0) for b in range(12)] for a in range(12)])
        check(all(x == 0 for row in prod for x in row), 'spectrum', part)
        check(sum(H[a][a] for a in range(12)) == sum(lam * m for lam, m in spec(t).items()), 'trace')
        H_sq = mat_mul(H, H)
        check(sum(H_sq[a][a] for a in range(12)) == sum(lam * lam * m for lam, m in spec(t).items()), 'trace of square')
    for t in (t0, t1):
        check(all(lam > 0 or (part == 1 and lam == 0) for lam in spec(t)), 'sign')
print('3. Hessian eigenvalues (multiplicity): amplitudes 48(1-17t) (9), 48(2-13t) (2), '
      '48(47t-1) (1); phases 72(1-12t) (8), 0 (4)')
print('ACCEPTED')
