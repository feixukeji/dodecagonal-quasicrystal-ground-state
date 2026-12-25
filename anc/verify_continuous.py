"""Verification of the continuous sum-of-squares certificates (Theorem "continuous
certificate" of the paper).  Standard library and python-flint (Arb) only; no code from
generators/ is used.

Usage:  python verify_continuous.py [certificate ...]

A certificate fixes t and the coefficients y (in Q(sqrt3)) of six polynomials
h_A, h_B, h_D, g11, gqq, g1q and four constants beta, gamma, b1, bq.  Bases:
  h_A, g11 : T_k((tau-2)/2)
  h_B, gqq : T_k((tau-2q^2)/(2q^2))
  h_D, g1q : T_k(u/h) for even k and h T_k(u/h) for odd k,  u = tau-1-q^2,  h = 2q.
Checked (numbering as in the paper):
  (I1) h_A(tau1)+h_A(tau2)+h_A(tau3) = 3t on all zero-sum quadruples (1,1,1,q);
  (I2) h_B(tau1)+h_B(tau2)+h_B(tau3) = 3t on all zero-sum quadruples (1,q,q,q);
  (I3) g11(4)+2 g11(0) = 3t and gqq(4q^2)+2 gqq(0) = 3t;
  (I4) g1q - h_D vanishes at tau = (q-1)^2 and (q+1)^2;
  (P1) G(tau) >= 0 on the ranges of tau where its components occur, and delta >= 0;
  (P2) G(tau) - K_rho(tau) >= 0 (components 1, q) for 0 <= tau <= 1/20;
  (P3) K_n >= 0 and Y >= 0;
  (P4) at tau = 1 and q^2 the matrix [[g0, x^T], [x, G(tau)]] is positive semidefinite with
       one-dimensional kernel.
(I1)-(I4), (P3) and (P4) are checked in exact arithmetic over Q(sqrt3).  (P1) and (P2) are
proved by interval Cholesky factorisation on subintervals, after dividing out exactly the
double zeros at the finitely many points where the matrix is singular.
"""
import sys, json, os
from fractions import Fraction as F
from flint import arb, ctx, fmpq

ctx.prec = 600


def fail(msg):
    raise SystemExit('REJECTED: ' + str(msg))


def check(cond, msg):
    if not cond:
        fail(msg)


# ---------------- Q(sqrt3): (a, b) = a + b sqrt3 ----------------
def Q(a, b=0):
    return (F(a), F(b))


ZERO, ONE = Q(0), Q(1)
add = lambda x, y: (x[0] + y[0], x[1] + y[1])
sub = lambda x, y: (x[0] - y[0], x[1] - y[1])
neg = lambda x: (-x[0], -x[1])


def mul(x, y):
    a, b = x
    c, d = y
    if not b and not d:
        return (a * c, b)
    return (a * c + 3 * b * d, a * d + b * c)


def inv(x):
    a, b = x
    n = a * a - 3 * b * b
    return (a / n, -b / n)


def sign(x):
    a, b = x
    if a >= 0 and b >= 0:
        return 0 if a == b == 0 else 1
    if a <= 0 and b <= 0:
        return -1
    s = 1 if a * a > 3 * b * b else -1
    return s if a > 0 else -s


def iszero(x):
    return not x[0] and not x[1]


SQ3 = arb(3).sqrt()
ball = lambda x: arb(fmpq(x[0].numerator, x[0].denominator)) + arb(fmpq(x[1].numerator, x[1].denominator)) * SQ3
rball = lambda r: arb(fmpq(r.numerator, r.denominator))

q2 = Q(2, 1)                     # q^2
q4 = mul(q2, q2)
C_SL = add(ONE, q2)              # 1 + q^2
H2 = mul(Q(4), q2)               # h^2 = 4 q^2


# ---------------- polynomials with coefficients in Q(sqrt3) ----------------
def padd(a, b):
    n = max(len(a), len(b))
    return [add(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(n)]


def pscale(a, s):
    return [mul(x, s) for x in a]


def pmul(a, b):
    out = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if iszero(x):
            continue
        for j, y in enumerate(b):
            out[i + j] = add(out[i + j], mul(x, y))
    return out


def peval(a, x):
    s = ZERO
    for c in reversed(a):
        s = add(mul(s, x), c)
    return s


def trim(p):
    while len(p) > 1 and iszero(p[-1]):
        p = p[:-1]
    return p


def divide_linear(a, x0):
    """a(x) = (x - x0) b(x) + r, returns (b, r)."""
    n = len(a) - 1
    if n < 1:
        return [ZERO], a[0]
    b = [ZERO] * n
    acc = a[n]
    for i in range(n - 1, -1, -1):
        b[i] = acc
        acc = add(a[i], mul(acc, x0))
    return b, acc


def chebyshev_basis(x, K):
    """T_0(x), ..., T_K(x) for a linear polynomial x."""
    T = [[ONE], list(x)]
    for k in range(1, K):
        T.append(padd(pmul(pscale(x, Q(2)), T[k]), pscale(T[k - 1], Q(-1))))
    return T[:K + 1]


def scaled_basis(K):
    """T_k(u/h) (k even) and h T_k(u/h) (k odd), u = tau - 1 - q^2."""
    u = [neg(C_SL), ONE]
    U = [[ONE], u]
    ih2 = inv(H2)
    for k in range(1, K):
        factor = Q(2) if k % 2 == 0 else mul(Q(2), ih2)
        U.append(padd(pmul(pscale(u, factor), U[k]), pscale(U[k - 1], Q(-1))))
    return U[:K + 1]


def combine(coeffs, basis):
    out = [ZERO]
    for c, p in zip(coeffs, basis):
        out = padd(out, pscale(p, c))
    return trim(out)


# ---------------- exact semidefiniteness over Q(sqrt3) ----------------
def psd_rank(M):
    n = len(M)
    A = [row[:] for row in M]
    rank = 0
    for c in range(n):
        d = A[c][c]
        sg = sign(d)
        check(sg >= 0, 'negative pivot')
        if sg == 0:
            check(all(iszero(A[c][k]) for k in range(c, n)), 'zero pivot with non-zero row')
            continue
        rank += 1
        for r in range(c + 1, n):
            f = mul(A[r][c], inv(d))
            for k in range(c + 1, n):
                A[r][k] = sub(A[r][k], mul(f, A[c][k]))
    return rank


# ---------------- interval semidefiniteness ----------------
def taylor(p, m):
    c = list(p)
    n = len(c)
    for i in range(n - 1):
        for j in range(n - 2, i - 1, -1):
            c[j] = c[j] + m * c[j + 1]
    return c


def cholesky_positive(M):
    n = len(M)
    M = [row[:] for row in M]
    for k in range(n):
        piv = M[k][k]
        if not (piv > 0):
            return False
        for i in range(k + 1, n):
            f = M[i][k] / piv
            for j in range(k + 1, i + 1):
                M[i][j] = M[i][j] - f * M[j][k]
    return True


def positive_on(M, a, b, label, maxdepth=30):
    """Prove that the symmetric polynomial matrix M(tau) is positive definite on [a, b].
    On a subinterval with midpoint m, M(m+x) = T0 + x T1 + remainder; the remainder is
    bounded by a diagonal matrix, and the affine part is checked at both endpoints."""
    k = len(M)
    P = [[[ball(c) for c in M[i][j]] for j in range(i + 1)] for i in range(k)]
    stack = [(F(a), F(b), 0)]
    count = 0
    while stack:
        lo, hi, depth = stack.pop()
        m = (lo + hi) / 2
        r = rball((hi - lo) / 2)
        T = [[taylor(P[i][j], rball(m)) for j in range(i + 1)] for i in range(k)]
        rem = [[sum((abs(T[i][j][n]) * r ** n for n in range(2, len(T[i][j]))), arb(0))
                for j in range(i + 1)] for i in range(k)]
        shift = [sum((rem[max(i, j)][min(i, j)] for j in range(k)), arb(0)) for i in range(k)]
        ok = True
        for sgn in (1, -1):
            A = [[T[i][j][0] + (sgn * r * T[i][j][1] if len(T[i][j]) > 1 else 0)
                  for j in range(i + 1)] for i in range(k)]
            for i in range(k):
                A[i][i] = A[i][i] - shift[i]
            if not cholesky_positive(A):
                ok = False
                break
        if ok:
            count += 1
            continue
        check(depth < maxdepth, '%s: cannot prove positivity on [%.8f, %.8f]' % (label, float(lo), float(hi)))
        stack.append((lo, m, depth + 1))
        stack.append((m, hi, depth + 1))
    return count


# ---------------- the lattice Z[zeta12] and the dodecagonal field ----------------
def times_zeta(v):
    a, b, c, d = v
    return (-d, a, b + d, c)


def rotate(v, j):
    for _ in range(j % 12):
        v = times_zeta(v)
    return v


vadd = lambda u, v: tuple(x + y for x, y in zip(u, v))
SHORT = [rotate((1, 0, 0, 0), j) for j in range(12)]
LONG = [rotate((1, 1, 0, 0), j) for j in range(12)]
H = F(1, 2)
COS = [Q(1), Q(0, H), Q(H), Q(0)]       # cos(30 j degrees), j = 0..3
SIN = [Q(0), Q(H), Q(0, H), Q(1)]


def coords(v):
    re, im = ZERO, ZERO
    for j in range(4):
        re = add(re, mul(Q(v[j]), COS[j]))
        im = add(im, mul(Q(v[j]), SIN[j]))
    return re, im


def norm2(v):
    re, im = coords(v)
    return add(mul(re, re), mul(im, im))


def dodecagonal_B(s):
    """(B1, Bq, BSigma, B_plus - B_minus) of the field with all amplitudes 1 at frequency s."""
    B1 = sum(1 for a in SHORT for b in SHORT if vadd(a, b) == s)
    Bq = sum(1 for a in LONG for b in LONG if vadd(a, b) == s)
    Bs, asym = 0, 0
    sre, sim = coords(s)
    for a in SHORT:
        for b in LONG:
            if vadd(a, b) == s:
                Bs += 2                  # ordered pairs (a, b) and (b, a)
                kre, kim = coords(a)
                asym += 2 * sign(sub(mul(sre, kim), mul(sim, kre)))
    return (B1, Bq, Bs), asym


def single_star_points():
    """The values tau = |s|^2, s = d+d' != 0 not in D, with the vector (B1, Bq, BSigma)."""
    out = {}
    D = SHORT + LONG
    for a in D:
        for b in D:
            s = vadd(a, b)
            tau = norm2(s)
            if s == (0, 0, 0, 0) or s in D:
                continue
            v, asym = dodecagonal_B(s)
            if tau in out:
                check(out[tau][0] == v and (out[tau][1] == 0) == (asym == 0), 'single-star data')
            out[tau] = (v, asym)
    return sorted(out.items(), key=lambda kv: float(ball(kv[0])))


# ---------------- verification of one certificate ----------------
def verify(path):
    J = json.load(open(path))
    t = F(J['t'])
    K, Kg = J['deg_off'], J['deg_g']
    y = [(F(a), F(b)) for a, b in J['y']]
    check(len(y) == 3 * (K + 1) + 3 * (Kg + 1) + 4, 'number of coefficients')
    it = iter(y)
    take = lambda n: [next(it) for _ in range(n)]
    cA, cB, cD = take(K + 1), take(K + 1), take(K + 1)
    c11, cqq, c1q = take(Kg + 1), take(Kg + 1), take(Kg + 1)
    beta, gamma, b1, bq = take(4)
    print('certificate %s: t = %s, degrees %d and %d' % (os.path.basename(path), t, K, Kg))

    i2q2 = inv(mul(Q(2), q2))
    x1 = [Q(-1), Q(F(1, 2))]                # (tau-2)/2
    xq = [Q(-1), i2q2]                      # (tau-2q^2)/(2q^2)
    hA = combine(cA, chebyshev_basis(x1, K))
    hB = combine(cB, chebyshev_basis(xq, K))
    hD = combine(cD, scaled_basis(K))
    g11 = combine(c11, chebyshev_basis(x1, Kg))
    gqq = combine(cqq, chebyshev_basis(xq, Kg))
    g1q = combine(c1q, scaled_basis(Kg))
    three_t = Q(3 * t)

    # (I1), (I2): sum_i T_k(c_i) over the three roots c_i of X^3 - E X^2 + e2 X - e3,
    # where e3 = (E^2-1)/2 - e2 is forced by the closing condition; identity in e2.
    for name, coeffs, E in (('I1', cA, mul(sub(q2, Q(3)), Q(F(1, 2)))),
                            ('I2', cB, mul(sub(inv(q2), Q(3)), Q(F(1, 2))))):
        e2 = [ZERO, ONE]
        e3 = [mul(sub(mul(E, E), ONE), Q(F(1, 2))), Q(-1)]
        Z, I = [ZERO], [ONE]
        comp = [[Z, Z, e3], [I, Z, pscale(e2, Q(-1))], [Z, I, [E]]]
        T_prev = [[I if i == j else Z for j in range(3)] for i in range(3)]
        T_cur = comp
        total = [ZERO]
        for k in range(len(coeffs)):
            Tk = T_prev if k == 0 else T_cur
            trace = padd(padd(Tk[0][0], Tk[1][1]), Tk[2][2])
            total = padd(total, pscale(trace, coeffs[k]))
            if k >= 1:
                prod = [[padd(padd(pmul(comp[i][0], T_cur[0][j]), pmul(comp[i][1], T_cur[1][j])),
                              pmul(comp[i][2], T_cur[2][j])) for j in range(3)] for i in range(3)]
                T_prev, T_cur = T_cur, [[trim(padd(pscale(prod[i][j], Q(2)), pscale(T_prev[i][j], Q(-1))))
                                         for j in range(3)] for i in range(3)]
        total = padd(total, [neg(three_t)])
        check(all(iszero(c) for c in total), name)
    # (I3)
    check(add(peval(g11, Q(4)), mul(Q(2), peval(g11, ZERO))) == three_t, 'I3 short')
    check(add(peval(gqq, mul(Q(4), q2)), mul(Q(2), peval(gqq, ZERO))) == three_t, 'I3 long')
    # (I4) and delta = (g1q - h_D)/(2 kappa^2) with kappa^2 = -((tau-1-q^2)^2 - h^2)/4
    num = trim(padd(g1q, pscale(hD, Q(-1))))
    den = [sub(mul(C_SL, C_SL), H2), mul(Q(-2), C_SL), ONE]
    quo = [ZERO] * max(1, len(num) - 2)
    rem = list(num) + [ZERO, ZERO]
    for i in range(len(num) - 1, 1, -1):
        lead = rem[i]
        quo[i - 2] = lead
        for j in range(3):
            rem[i - 2 + j] = sub(rem[i - 2 + j], mul(lead, den[j]))
    check(iszero(rem[0]) and iszero(rem[1]), 'I4')
    delta = pscale(quo, Q(-2))
    print('  (I1)-(I4) identities hold exactly')

    # h_C(tau) = 3t - h_D((a+b)^2) - h_D((b-a)^2), a^2 = 1-tau/4, b^2 = q^2-tau/4.
    # (a+-b)^2 - 1 - q^2 = -tau/2 +- w with w^2 = (4-tau)(4q^2-tau)/4.
    R = pscale(pmul([Q(4), Q(-1)], [mul(Q(4), q2), Q(-1)]), Q(F(1, 4)))
    u = ([ZERO, Q(F(-1, 2))], [ONE])                 # P0 + P1 w
    rmul = lambda a, b: (padd(pmul(a[0], b[0]), pmul(pmul(a[1], b[1]), R)),
                         padd(pmul(a[0], b[1]), pmul(a[1], b[0])))
    U = [([ONE], [ZERO]), u]
    ih2 = inv(H2)
    for k in range(1, K):
        factor = Q(2) if k % 2 == 0 else mul(Q(2), ih2)
        m = rmul(u, U[k])
        U.append((padd(pscale(m[0], factor), pscale(U[k - 1][0], Q(-1))),
                  padd(pscale(m[1], factor), pscale(U[k - 1][1], Q(-1)))))
    hC = [three_t]
    for k in range(K + 1):
        hC = padd(hC, pscale(U[k][0], mul(Q(-2), cD[k])))
    hC = trim(hC)

    mid = pscale(padd(g1q, hD), Q(F(1, 2)))
    G = [[g11, hC, hA], [hC, gqq, hB], [hA, hB, mid]]        # components 1, q, Sigma

    # (P1)
    qf = (2 + 3 ** .5) ** .5
    ext = F(1, 1000)
    lo_sl = F(int(((qf - 1) ** 2 - 0.001) * 10 ** 6), 10 ** 6)
    hi_sl = F(int(((qf + 1) ** 2 + 0.001) * 10 ** 6) + 1, 10 ** 6)
    top = F(int(4 * qf * qf * 10 ** 6) + 1, 10 ** 6) + ext
    q_ball = ball(q2).sqrt()
    check(rball(lo_sl) < (q_ball - 1) ** 2 and rball(hi_sl) > (q_ball + 1) ** 2 and rball(top) > 4 * ball(q2),
          'interval endpoints')
    segments = [(F(0), lo_sl, [0, 1]), (lo_sl, 4 + ext, [0, 1, 2]), (4 + ext, hi_sl, [1, 2]), (hi_sl, top, [1])]
    special = single_star_points()
    total = 0
    for lo, hi, idx in segments:
        M = [[G[a][b] for b in idx] for a in idx]
        cur = lo
        for tau, (v, asym) in special:
            if not float(lo) <= float(ball(tau)) <= float(hi):
                continue
            x = F(int(round(float(ball(tau)) * 10 ** 6)), 10 ** 6)
            a, b = max(lo, x - F(1, 25)), min(hi, x + F(1, 25))
            check(a >= cur, 'neighbourhoods overlap')
            if a > cur:
                total += positive_on(M, cur, a, 'G')
            w = [v[i] for i in idx]
            if not any(w):
                total += positive_on(M, a, b, 'G near %.4f' % float(x))
            else:
                # congruence: first basis vector w; divide the double zero at tau
                piv = max(range(len(w)), key=lambda i: abs(w[i]))
                Tm = [w] + [[int(i == j) for i in range(len(w))] for j in range(len(w)) if j != piv]
                n = len(w)
                N = [[[ZERO] for _ in range(n)] for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        acc = [ZERO]
                        for a_ in range(n):
                            for b_ in range(n):
                                if Tm[i][a_] and Tm[j][b_]:
                                    acc = padd(acc, pscale(M[a_][b_], Q(Tm[i][a_] * Tm[j][b_])))
                        N[i][j] = acc
                for j in range(n):
                    p, r1 = divide_linear(N[0][j], tau)
                    check(iszero(r1), 'kernel at tau = %.4f' % float(x))
                    if j == 0:
                        p, r2 = divide_linear(p, tau)
                        check(iszero(r2), 'double zero at tau = %.4f' % float(x))
                    N[0][j] = p
                    N[j][0] = p
                total += positive_on(N, a, b, 'reduced G near %.4f' % float(x))
            cur = b
        if hi > cur:
            total += positive_on(M, cur, hi, 'G')
    n_delta = 0
    cur = lo_sl
    for tau, (v, asym) in special:
        if asym == 0:
            continue
        x = F(int(round(float(ball(tau)) * 10 ** 6)), 10 ** 6)
        a, b = x - F(1, 25), x + F(1, 25)
        n_delta += positive_on([[delta]], cur, a, 'delta')
        p, r1 = divide_linear(delta, tau)
        check(iszero(r1), 'delta: zero')
        p, r2 = divide_linear(p, tau)
        check(iszero(r2), 'delta: double zero')
        n_delta += positive_on([[p]], a, b, 'reduced delta near %.4f' % float(x))
        cur = b
    n_delta += positive_on([[delta]], cur, hi_sl, 'delta')
    print('  (P1) G >= 0 (%d subintervals), delta >= 0 (%d subintervals)' % (total, n_delta))

    # (P2)
    pS = [ONE, Q(F(-1, 4))]
    pL = [ONE, neg(mul(Q(F(1, 4)), inv(q2)))]

    def ppow(p, m):
        out = [ONE]
        for _ in range(m):
            out = pmul(out, p)
        return out

    K11, K1q, Kqq = [ZERO], [ZERO], [ZERO]
    Kn = []
    for n in range(2, Kg + 1, 2):
        k11, k1q, kqq = mul(Q(-2), c11[n]), mul(Q(-2), c1q[n]), mul(Q(-2), cqq[n])
        Kn.append((n, [[k11, k1q], [k1q, kqq]]))
        h_ = n // 2
        K11 = padd(K11, pscale(ppow(pS, n), k11))
        K1q = padd(K1q, pscale(pmul(ppow(pS, h_), ppow(pL, h_)), k1q))
        Kqq = padd(Kqq, pscale(ppow(pL, n), kqq))
    M = [[padd(g11, pscale(K11, Q(-1))), padd(hC, pscale(K1q, Q(-1)))],
         [padd(hC, pscale(K1q, Q(-1))), padd(gqq, pscale(Kqq, Q(-1)))]]
    Hbar = lambda g: sub(three_t, mul(Q(2), g))
    H11, H1q, Hqq = Hbar(c11[0]), Hbar(c1q[0]), Hbar(cqq[0])
    check((M[0][0][0], M[0][1][0], M[1][1][0]) == (H11, H1q, Hqq), 'G(0) - K_rho(0) = H')
    tmax = F(1, 20)
    c0 = 3384 * t - 96
    if c0 == 0:
        # M(0) has the kernel (1,1): in the basis (1,1), (1,-1) divide by tau
        a = padd(padd(M[0][0], M[1][1]), pscale(M[0][1], Q(2)))
        b = padd(M[0][0], pscale(M[1][1], Q(-1)))
        d = padd(padd(M[0][0], M[1][1]), pscale(M[0][1], Q(-2)))
        a1, ra = divide_linear(a, ZERO)
        b1_, rb = divide_linear(b, ZERO)
        check(iszero(ra) and iszero(rb), 'zero at tau = 0')
        # [[tau a1, tau b1], [tau b1, d]] >= 0 for tau <= 1/20 follows from [[a1, b1/3], [b1/3, d]] > 0
        third = pscale(b1_, Q(F(1, 3)))
        n_ = positive_on([[a1, third], [third, d]], F(0), tmax, 'small tau (reduced)')
    else:
        n_ = positive_on(M, F(0), tmax, 'small tau')
    print('  (P2) G - K_rho >= 0 on [0, 1/20] (%d subintervals)' % n_)

    # (P3)
    for n, Km in Kn:
        psd_rank(Km)
    Y = [[Q(c0), b1, bq], [b1, H11, H1q], [bq, H1q, Hqq]]
    rankY = psd_rank(Y)
    print('  (P3) %d matrices K_n >= 0; Y >= 0 with rank %d' % (len(Kn), rankY))

    # (P4)
    half = Q(F(-1, 2))
    x_short = [half, sub(Q(F(-3, 2)), mul(Q(2), gamma)), beta]
    x_long = [sub(Q(F(-3, 2)), mul(Q(2), beta)), half, gamma]
    for label, tau, x, b_, s in (('|s| = 1', ONE, x_short, b1, SHORT[0]), ('|s| = q', q2, x_long, bq, LONG[0])):
        g0 = sub(Q(12 - 282 * t), mul(Q(2), b_))
        check(sign(g0) > 0, 'g0 > 0')
        w, asym = dodecagonal_B(s)
        check(asym == 0, 'symmetry')
        full = [[g0] + x] + [[x[i]] + [peval(G[i][j], tau) for j in range(3)] for i in range(3)]
        v = [ONE] + [Q(c) for c in w]
        for row in full:
            acc = ZERO
            for a_, b2 in zip(row, v):
                acc = add(acc, mul(a_, b2))
            check(iszero(acc), 'kernel of the block at ' + label)
        check(psd_rank(full) == 3, 'rank of the block at ' + label)
    print('  (P4) both blocks with a linear component are >= 0 with one-dimensional kernel')
    return t


if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    paths = sys.argv[1:] or [os.path.join(here, 'certificates', 'continuous_t_4_141.json'),
                             os.path.join(here, 'certificates', 'continuous_t_22_705.json')]
    values = [verify(p) for p in paths]
    if not sys.argv[1:]:
        check(values == [F(4, 141), F(22, 705)], 'values of t')
    print('ACCEPTED: certificates verified for t =', ', '.join(str(v) for v in values))
