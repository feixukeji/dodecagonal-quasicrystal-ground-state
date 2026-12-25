"""Model of the continuous certificate used by generate_continuous.py (coefficients in
Q(sqrt3)).  The verifier ../verify_continuous.py does not import this file.

Unknowns: coefficients of h_A, h_B, h_D, g11, gqq, g1q (names below: A, B, D, gSS, gLL,
gSL) and the constants beta, gamma (name: delta), b1, bq (names: bS, bL).
Bases:
  A, gSS : T_k((tau-2)/2)
  B, gLL : T_k((tau-2q^2)/(2q^2))
  D, gSL : u = tau-(1+q^2), h = 2q;  phi_k = T_k(u/h) (k even), h*T_k(u/h) (k odd)
"""
from fractions import Fraction as F

# ---------------- Q(sqrt3) ----------------
ZERO = (F(0), F(0))
ONE = (F(1), F(0))
def Q(a, b=0): return (F(a), F(b))
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def neg(x): return (-x[0], -x[1])
def mul(x, y):
    a, b = x; c, d = y
    if not b and not d: return (a * c, b)
    return (a * c + 3 * b * d, a * d + b * c)
def inv(x):
    a, b = x
    n = a * a - 3 * b * b
    return (a / n, -b / n)
def iszero(x): return not x[0] and not x[1]
def fl(x): return float(x[0]) + float(x[1]) * 3 ** 0.5

q2 = Q(2, 1)                       # q^2
C_SL = add(ONE, q2)                # 1+q^2
H2 = mul(Q(4), q2)                 # h^2 = 4 q^2
q4 = mul(q2, q2)

# ---------------- polynomials over Q(sqrt3) ----------------
def padd(a, b):
    n = max(len(a), len(b))
    return [add(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(n)]
def pscale(a, s): return [mul(x, s) for x in a]
def pmul(a, b):
    out = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if iszero(x): continue
        for j, y in enumerate(b):
            out[i + j] = add(out[i + j], mul(x, y))
    return out
def peval(a, x):
    s = ZERO
    for c in reversed(a): s = add(mul(s, x), c)
    return s
def pder(a): return [mul(a[i], Q(i)) for i in range(1, len(a))] or [ZERO]
def pdivlin(a, x0):
    """a(x) = (x-x0) b(x) + r ; returns (b, r)."""
    n = len(a) - 1
    if n < 1: return [ZERO], a[0]
    b = [ZERO] * n
    acc = a[n]
    for i in range(n - 1, -1, -1):
        b[i] = acc
        acc = add(a[i], mul(acc, x0))
    return b, acc

# ---------------- basis functions ----------------
def cheb_basis(x_lin, K):
    """T_0..T_K(x), x = x_lin[0] + x_lin[1]*tau."""
    T = [[ONE], list(x_lin)]
    for k in range(1, K):
        T.append(padd(pmul(pscale(x_lin, Q(2)), T[k]), pscale(T[k - 1], Q(-1))))
    return T[:K + 1]
def scaled_basis(K):
    u = [neg(C_SL), ONE]
    U = [[ONE], u]
    ih2 = inv(H2)
    for k in range(1, K):
        fac = Q(2) if k % 2 == 0 else mul(Q(2), ih2)
        U.append(padd(pmul(pscale(u, fac), U[k]), pscale(U[k - 1], Q(-1))))
    return U[:K + 1]

NAMES = ['A', 'B', 'D', 'gSS', 'gLL', 'gSL']
EXTRA = ['beta', 'delta', 'bS', 'bL']

class Model:
    def __init__(self, t, deg_off, deg_g):
        """t: Fraction; deg_off: degree of A, B, D; deg_g: degree of the diagonal functions."""
        self.t = F(t)
        self.deg = {'A': deg_off, 'B': deg_off, 'D': deg_off,
                    'gSS': deg_g, 'gLL': deg_g, 'gSL': deg_g}
        self.off = {}; n = 0
        for f in NAMES:
            self.off[f] = n; n += self.deg[f] + 1
        for f in EXTRA:
            self.off[f] = n; n += 1
        self.n = n
        i2q2 = inv(mul(Q(2), q2))
        xA = [Q(-1), Q(F(1, 2))]
        xB = [Q(-1), i2q2]
        self.basis = {'A': cheb_basis(xA, deg_off), 'gSS': cheb_basis(xA, deg_g),
                      'B': cheb_basis(xB, deg_off), 'gLL': cheb_basis(xB, deg_g),
                      'D': scaled_basis(deg_off), 'gSL': scaled_basis(deg_g)}
        self.c0 = 3384 * self.t - 96
        self._C = None

    # ---- affine polynomials: dict {variable index or 'c': polynomial} ----
    def fpoly(self, f):
        return {self.off[f] + k: self.basis[f][k] for k in range(self.deg[f] + 1)}
    def const(self, c): return {'c': [c]} if not iszero(c) else {}
    def var(self, name, coef=ONE): return {self.off[name]: [coef]}
    @staticmethod
    def asum(*terms):
        """terms: (coefficient, affine polynomial)."""
        out = {}
        for s, a in terms:
            for k, p in a.items():
                out[k] = padd(out.get(k, [ZERO]), pscale(p, s))
        return out

    def C_poly(self):
        """hC(x) = 3t - hD((a+b)^2) - hD((b-a)^2), a^2=1-x/4, b^2=q^2-x/4.
        (a+-b)^2 - (1+q^2) = -x/2 +- w, w^2 = 4 a^2 b^2 = (4-x)(4q^2-x)/4."""
        if self._C is not None: return self._C
        K = self.deg['D']
        R = pmul([Q(4), Q(-1)], [mul(Q(4), q2), Q(-1)])
        R = pscale(R, Q(F(1, 4)))
        u = ([ZERO, Q(F(-1, 2))], [ONE])            # P0 + P1*w
        def rmul(a, b):
            return (padd(pmul(a[0], b[0]), pmul(pmul(a[1], b[1]), R)),
                    padd(pmul(a[0], b[1]), pmul(a[1], b[0])))
        U = [([ONE], [ZERO]), u]
        ih2 = inv(H2)
        for k in range(1, K):
            fac = Q(2) if k % 2 == 0 else mul(Q(2), ih2)
            m = rmul(u, U[k])
            U.append((padd(pscale(m[0], fac), pscale(U[k - 1][0], Q(-1))),
                      padd(pscale(m[1], fac), pscale(U[k - 1][1], Q(-1)))))
        out = {'c': [Q(3 * self.t)]}
        for k in range(K + 1):
            out[self.off['D'] + k] = pscale(U[k][0], Q(-2))
        self._C = out
        return out

    # ---- matrix entries ----
    def entry_pair(self, a, b):
        """Entries in the coordinates (SS, LL, SL+, SL-)."""
        order = {'SS': 0, 'LL': 1, 'SLp': 2, 'SLm': 3}
        a, b = sorted([a, b], key=order.get)
        if a == b: return self.fpoly('g' + a[:2])
        if (a, b) == ('SS', 'LL'): return self.C_poly()
        if a == 'SS': return self.fpoly('A')
        if a == 'LL': return self.fpoly('B')
        return self.fpoly('D')
    def entry_lin(self, which, a, b):
        """Entries of the blocks with a linear component L0 at |s|=1 ('S') or q ('L')."""
        t = self.t
        if a == 'L0' and b == 'L0':
            return self.asum((ONE, self.const(Q(12 - 282 * t))), (ONE, self.var('b' + which, Q(-2))))
        if b == 'L0': a, b = b, a
        if a != 'L0': return self.entry_pair(a, b)
        half = Q(F(-1, 2))
        gam = self.asum((ONE, self.const(Q(F(-3, 2)))), (ONE, self.var('beta', Q(-2))))
        eps = self.asum((ONE, self.const(Q(F(-3, 2)))), (ONE, self.var('delta', Q(-2))))
        if which == 'S':
            return {'SS': self.const(half), 'LL': eps,
                    'SLp': self.var('beta'), 'SLm': self.var('beta')}[b]
        return {'SS': gam, 'LL': self.const(half),
                'SLp': self.var('delta'), 'SLm': self.var('delta')}[b]

    def sumdiff(self):
        """The 3x3 block in the coordinates (SS, LL, Sum = B_+ + B_-)."""
        A, B, C = self.fpoly('A'), self.fpoly('B'), self.C_poly()
        half = Q(F(1, 2))
        mid = self.asum((half, self.fpoly('gSL')), (half, self.fpoly('D')))
        M = {('SS', 'SS'): self.fpoly('gSS'), ('LL', 'LL'): self.fpoly('gLL'),
             ('SS', 'LL'): C, ('SS', 'SL'): A, ('LL', 'SL'): B, ('SL', 'SL'): mid}
        return M
    def diff_num(self):
        return self.asum((ONE, self.fpoly('gSL')), (Q(-1), self.fpoly('D')))
    def end_poly(self):
        """(tau-c)^2 - h^2"""
        return [sub(mul(C_SL, C_SL), H2), mul(Q(-2), C_SL), ONE]

# ---------------- single-star data ----------------
def block_vectors():
    """[(tau, types, v, linear)] with v the monomial values at unit amplitudes."""
    def mz(v): a, b, c, d = v; return (-d, a, b + d, c)
    def rot(v, j):
        for _ in range(j % 12): v = mz(v)
        return v
    def conj(v): a, b, c, d = v; return (a + c, b, -c, -b - d)
    vadd = lambda u, v: tuple(x + y for x, y in zip(u, v))
    S = [rot((1, 0, 0, 0), j) for j in range(12)]
    L = [rot((1, 1, 0, 0), j) for j in range(12)]
    D = S + L; typ = ['S'] * 12 + ['L'] * 12
    def norm2(v):
        cs = {0: ONE, 1: (F(0), F(1, 2)), 2: Q(F(1, 2)), 3: ZERO}
        t = ZERO
        for i in range(4):
            for j in range(4): t = add(t, mul(Q(v[i] * v[j]), cs[abs(i - j)]))
        return t
    import cmath, math
    z = cmath.exp(1j * math.pi / 6)
    cval = lambda v: sum(x * z ** j for j, x in enumerate(v))
    orbit = lambda s: {rot(w, j) for w in (s, conj(s)) for j in range(12)}
    reps = []; seen = set()
    sums = [vadd(D[i], D[j]) for i in range(24) for j in range(i, 24)] + [D[0], D[12]]
    for s in sums:
        if s == (0, 0, 0, 0) or s in seen: continue
        seen |= orbit(s); reps.append(s)
    out = []
    for s in reps:
        tau = norm2(s)
        lin = s in D
        entries = {}
        for i in range(24):
            for j in range(i, 24):
                if vadd(D[i], D[j]) != s: continue
                val = 1 if i == j else 2
                ty = typ[i] + typ[j]
                if ty in ('SS', 'LL'):
                    entries[ty] = entries.get(ty, 0) + val
                else:
                    k = D[i] if typ[i] == 'S' else D[j]
                    side = (cval(k) * cval(s).conjugate()).imag
                    if abs(side) < 1e-9:
                        entries['SLp'] = entries.get('SLp', 0) + F(val, 2)
                        entries['SLm'] = entries.get('SLm', 0) + F(val, 2)
                    else:
                        nm = 'SLp' if side > 0 else 'SLm'
                        entries[nm] = entries.get(nm, 0) + val
        t = fl(tau); q = (fl(q2)) ** .5
        types = []
        if lin: types.append('L0')
        if t <= 4 + 1e-9: types.append('SS')
        if t <= 4 * q * q + 1e-9: types.append('LL')
        if (q - 1) ** 2 - 1e-9 <= t <= (q + 1) ** 2 + 1e-9: types += ['SLp', 'SLm']
        assert set(entries) <= set(types)
        v = [1 if x == 'L0' else entries.get(x, 0) for x in types]
        out.append((tau, types, v, ('S' if norm2(s) == ONE else 'L') if lin else None))
    return out

def reflect(types, v):
    w = list(v)
    if 'SLp' in types:
        i, j = types.index('SLp'), types.index('SLm')
        w[i], w[j] = v[j], v[i]
    return w

# ---------------- quadrilateral families: sum_i T_k(c_i) as a polynomial in e2 ----------------
def e2_range(E):
    """Range of e2 (rational approximation, only used to choose a basis)."""
    import numpy as np
    e = fl(E); vals = []
    for c in np.linspace(-1, 1, 4001):
        p = e - c
        if 1 + c < 1e-9: continue
        pr = (p * p - 1 + c * c) / (2 * (1 + c)); disc = p * p - 4 * pr
        if disc < 0: continue
        d = disc ** .5
        if max(abs((p + d) / 2), abs((p - d) / 2)) > 1 + 1e-9: continue
        vals.append(c * p + pr)
    lo, hi = min(vals), max(vals)
    return F(round((lo + hi) * 500), 1000), F(max(1, round((hi - lo) * 500)), 1000)

def trace_cheb(E, K):
    """c_i are the roots of X^3 - E X^2 + e2 X - e3 = 0, e3 = (E^2-1)/2 - e2.
    Returns polynomials in xi, where e2 = mid + rad*xi."""
    Z = [ZERO]; I = [ONE]
    mid, rad = e2_range(E)
    e2 = [Q(mid), Q(rad)]
    e3 = [sub(mul(sub(mul(E, E), ONE), Q(F(1, 2))), Q(mid)), Q(-rad)]
    M = [[Z, Z, e3], [I, Z, pscale(e2, Q(-1))], [Z, I, [E]]]
    def mm(A, B):
        return [[padd(padd(pmul(A[i][0], B[0][j]), pmul(A[i][1], B[1][j])), pmul(A[i][2], B[2][j]))
                 for j in range(3)] for i in range(3)]
    Ts = [[[I if i == j else Z for j in range(3)] for i in range(3)], M]
    def trim(p):
        while len(p) > 1 and iszero(p[-1]): p.pop()
        return p
    for k in range(2, K + 1):
        MT = mm(M, Ts[-1])
        Ts.append([[trim(padd(pscale(MT[i][j], Q(2)), pscale(Ts[-2][i][j], Q(-1)))) for j in range(3)] for i in range(3)])
    return [padd(padd(T[0][0], T[1][1]), T[2][2]) for T in Ts]

E_A = mul(sub(q2, Q(3)), Q(F(1, 2)))            # (q^2-3)/2
E_B = mul(sub(inv(q2), Q(3)), Q(F(1, 2)))       # (q^-2-3)/2

# ---------------- all linear equations ----------------
def to_cheb(p):
    """Monomial coefficients -> Chebyshev coefficients (exact, Horner)."""
    out = [ZERO]
    for c in reversed(p):
        # out <- xi*out + c ;  xi*T_0 = T_1, xi*T_n = (T_{n+1}+T_{n-1})/2
        new = [ZERO] * (len(out) + 1)
        for n, a in enumerate(out):
            if iszero(a): continue
            if n == 0:
                new[1] = add(new[1], a)
            else:
                h = mul(a, Q(F(1, 2)))
                new[n + 1] = add(new[n + 1], h); new[n - 1] = add(new[n - 1], h)
        new[0] = add(new[0], c)
        out = new
    return out

def linear_equations(md):
    """[(name, row {variable: Q3}, right-hand side)]."""
    eqs = []
    def emit(name, lin):
        row = {k: v for k, v in lin.items() if k != 'c' and not iszero(v)}
        rhs = neg(lin.get('c', ZERO))
        if row or not iszero(rhs): eqs.append((name, row, rhs))
    def at(a, x): return {k: peval(p, x) for k, p in a.items()}
    def lc(*terms):
        out = {}
        for s, d in terms:
            for k, v in d.items():
                out[k] = add(out.get(k, ZERO), mul(s, v))
        return out
    t = md.t
    # 1. identities on the quadrilaterals SSSL, SLLL
    for f, E in (('A', E_A), ('B', E_B)):
        tr = [to_cheb(p) for p in trace_cheb(E, md.deg[f])]
        for m in range(max(len(x) for x in tr)):
            lin = {}
            for k in range(md.deg[f] + 1):
                if m < len(tr[k]): lin[md.off[f] + k] = tr[k][m]
            if m == 0: lin['c'] = Q(-3 * t)
            emit('quad_%s_%d' % (f, m), lin)
    # 2. single-star kernel and first-order conditions
    for n, (tau, types, v, linw) in enumerate(block_vectors()):
        vr = reflect(types, v)
        W = [v] if vr == v else [v, vr]
        def ent(a, b):
            return md.entry_lin(linw, a, b) if linw else md.entry_pair(a, b)
        G = [[ent(a, b) for b in types] for a in types]
        for c, w in enumerate(W):
            for i in range(len(types)):
                emit('kern_%d_%d_%d' % (n, c, i), lc(*[(Q(w[j]), at(G[i][j], tau)) for j in range(len(types))]))
        if not linw:
            dG = [[{k: pder(p) for k, p in G[i][j].items()} for j in range(len(types))] for i in range(len(types))]
            for c in range(len(W)):
                for d in range(c, len(W)):
                    emit('der_%d_%d%d' % (n, c, d),
                         lc(*[(Q(W[c][i] * W[d][j]), at(dG[i][j], tau))
                              for i in range(len(types)) for j in range(len(types)) if W[c][i] * W[d][j]]))
    # 3. endpoints: gSL - hD divisible by (tau-c)^2-h^2
    dn = md.diff_num()
    ep = md.end_poly()
    rem = {}
    for k, p in dn.items():
        p = list(p)
        for i in range(len(p) - 1, 1, -1):
            lead = p[i]
            if iszero(lead): continue
            for j in range(3):
                p[i - 2 + j] = sub(p[i - 2 + j], mul(lead, ep[j]))
        rem[k] = (p[0], p[1] if len(p) > 1 else ZERO)
    emit('end0', {k: v[0] for k, v in rem.items()})
    emit('end1', {k: v[1] for k, v in rem.items()})
    # 4. coincident pairs
    for sig, R4 in (('SS', Q(4)), ('LL', mul(Q(4), q2))):
        g = md.fpoly('g' + sig)
        lin = lc((ONE, at(g, R4)), (Q(2), at(g, ZERO)))
        lin['c'] = add(lin.get('c', ZERO), Q(-3 * t))
        emit('coinc_' + sig, lin)
    # 5. s=0: Hbar = 3t - 2 g_0, K_n = -2 g_n
    g = lambda sig, n: md.off['g' + sig] + n
    b = lambda x: md.off[x]
    emit('zeroS', {b('bS'): ONE, g('SS', 0): Q(-24), g('SL', 0): Q(-24), 'c': Q(72 * t)})
    emit('zeroL', {b('bL'): ONE, g('SL', 0): Q(-24), g('LL', 0): Q(-24), 'c': Q(72 * t)})
    emit('zeroC', {b('bS'): Q(-12), b('bL'): Q(-12), 'c': Q(-md.c0)})
    if md.c0 == 0:
        emit('zeroBS', {b('bS'): ONE}); emit('zeroBL', {b('bL'): ONE})
    for n in range(12, md.deg['gSS'] + 1, 12):
        s = Q((-1) ** (n // 12))
        emit('mode%d_S' % n, {g('SS', n): ONE, g('SL', n): s})
        emit('mode%d_L' % n, {g('SL', n): ONE, g('LL', n): s})
    return eqs
