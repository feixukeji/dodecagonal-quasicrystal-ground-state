"""Search for the single-star certificates
    P_t(a) = (12-282t) m2 - m3 + t m4 + 3384 t - 96 = sum_s v_s^* G_s v_s,  G_s >= 0 rational,
at t = 4/141 and 5/141.

Usage: python generate_single_star.py [output directory]

The certificates are checked independently by ../verify_single_star.py.  Needs numpy and
cvxpy with the Clarabel solver."""
import json, os, sys, itertools, collections
from fractions import Fraction
import numpy as np, cvxpy as cp

def mz(v): a, b, c, d = v; return (-d, a, b+d, c)          # Z[zeta12], z^4=z^2-1
def zp(j):
    v = (1, 0, 0, 0)
    for _ in range(j % 12): v = mz(v)
    return v
add = lambda u, v: tuple(x+y for x, y in zip(u, v))
neg = lambda u: tuple(-x for x in u)
D = [zp(j) for j in range(12)]+[add(zp(j), zp(j+1)) for j in range(12)]
IDX = {k: i for i, k in enumerate(D)}
NEG = [IDX[neg(k)] for k in D]
ZERO = (0, 0, 0, 0)
def conj4(v):   # complex conjugation: zeta -> zeta^{-1}
    r = ZERO
    for j, c in enumerate(v):
        p = zp(-j % 12); r = add(r, tuple(c*x for x in p))
    return r
def rot(v, j):
    for _ in range(j % 12): v = mz(v)
    return v
SYM = []
for j in range(12):
    for refl in (False, True):
        f = lambda v, j=j, refl=refl: rot(conj4(v) if refl else v, j)
        SYM.append([IDX[f(k)] for k in D])

V = collections.defaultdict(list)
V[ZERO].append(())
for i in range(24): V[D[i]].append((i,))
for i in range(24):
    for j in range(i, 24):
        s = add(D[i], D[j])
        if s != ZERO: V[s].append((i, j))
for i in range(24):
    if i < NEG[i]: V[ZERO].append(tuple(sorted((i, NEG[i]))))

def act_m(g, m): return tuple(sorted(g[i] for i in m))
def freq(m):
    s = ZERO
    for i in m: s = add(s, D[i])
    return s
def act_s(g, s):
    return freq(act_m(g, V[s][0])) if s != ZERO else ZERO

def target(t):
    T = collections.defaultdict(Fraction)
    for i in range(24): T[tuple(sorted((i, NEG[i])))] += 12-282*t
    for i in range(24):
        for j in range(24):
            s = add(D[i], D[j]); k = IDX.get(neg(s))
            if k is not None: T[tuple(sorted((i, j, k)))] -= 1
    Pr = collections.defaultdict(list)
    for i in range(24):
        for j in range(24): Pr[add(D[i], D[j])].append((i, j))
    for s, L in Pr.items():
        for (i, j) in L:
            for (k, l) in Pr[neg(s)]:
                T[tuple(sorted((i, j, k, l)))] += t
    T[()] += 3384*t-96
    return T

def run(t, two_kernels, name):
    # orbit representatives
    reps = []; where = {}
    for s in V:
        if s in where: continue
        n = len(reps); reps.append(s)
        for g in SYM:
            u = act_s(g, s)
            if u not in where: where[u] = (n, g)     # u = g(rep)
    # kernel of each representative block and a rational basis of its complement
    bases = []
    for s in reps:
        n = len(V[s])
        K = [[1]*n]
        if s == ZERO and two_kernels: K = [[1]+[0]*(n-1), [0]+[1]*(n-1)]
        # basis (rows) orthogonal to K
        if s == ZERO and two_kernels:
            B = [[0]+[1 if a == 0 else (-1 if a == b else 0) for a in range(n-1)] for b in range(1, n-1)]
        else:
            B = [[1 if a == 0 else (-1 if a == b else 0) for a in range(n)] for b in range(1, n)]
        bases.append(np.array(B, float).reshape(len(B), n))
        for k in K:
            for b in B: assert sum(x*y for x, y in zip(k, b)) == 0
    H = []; cons = []; eps = cp.Variable()
    for B in bases:
        r = B.shape[0]
        if r == 0: H.append(None); continue
        h = cp.Variable((r, r), symmetric=True); H.append(h); cons.append(h-eps*np.eye(r) >> 0)
    G = [None if h is None else B.T @ h @ B for h, B in zip(H, bases)]
    # orbits of monomials
    T = target(t)
    coef = collections.defaultdict(lambda: collections.defaultdict(int))   # mono -> {(rep,a,b): count}
    for s in V:
        n, g = where[s]
        rs = reps[n]
        imgs = [act_m(g, m) for m in V[rs]]
        assert sorted(imgs) == sorted(V[s]), 'inconsistent symmetry action'
        for a, ma in enumerate(imgs):
            for b, mb in enumerate(imgs):
                mono = tuple(sorted([NEG[i] for i in ma]+list(mb)))
                coef[mono][(n, min(a, b), max(a, b))] += 1
    monos = set(coef) | set(T)
    seen = set(); eqs = []
    for m in monos:
        if m in seen: continue
        orb = {act_m(g, m) for g in SYM}; seen |= orb
        row = collections.defaultdict(Fraction)
        for u in orb:
            for key, c in coef.get(u, {}).items(): row[key] += c
        rhs = sum((T.get(u, Fraction(0)) for u in orb), Fraction(0))
        eqs.append((dict(row), rhs))
    for row, rhs in eqs:
        terms = [float(c)*G[n][a, b] for (n, a, b), c in row.items() if G[n] is not None]
        if terms: cons.append(sum(terms) == float(rhs))
        else: assert rhs == 0, ('unmatched monomial', row, rhs)
    pr = cp.Problem(cp.Maximize(eps), cons+[eps <= 1])
    pr.solve(solver=cp.CLARABEL, tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12)
    print(name, 't =', t, pr.status, 'eigenvalue margin', eps.value, ' orbits', len(reps), ' equations', len(eqs))
    assert eps.value > 1e-7
    # ---------- exact correction of the rounded solution ----------
    var = []; vid = {}
    for n, B in enumerate(bases):
        for i in range(B.shape[0]):
            for j in range(i, B.shape[0]):
                vid[(n, i, j)] = len(var); var.append((n, i, j))
    Bq = [[[int(x) for x in row] for row in B] for B in bases]
    A = []; bvec = []
    for row, rhs in eqs:
        line = collections.defaultdict(Fraction)
        for (n, a, b), c in row.items():
            B = Bq[n]
            for i in range(len(B)):
                for j in range(len(B)):
                    x = B[i][a]*B[j][b]
                    if x: line[vid[(n, min(i, j), max(i, j))]] += c*x
        A.append({k: v for k, v in line.items() if v}); bvec.append(rhs)
    DEN = 10**7
    h0 = [Fraction(int(round(float(H[n].value[i, j])*DEN)), DEN) for n, i, j in var]
    res = [b-sum(c*h0[k] for k, c in line.items()) for line, b in zip(A, bvec)]
    # minimal-norm correction: (A A^T) y = res, dh = A^T y
    m = len(A)
    M = [[sum(v*A[j].get(k, 0) for k, v in A[i].items()) for j in range(m)]+[res[i]] for i in range(m)]
    piv = []; r = 0
    for c in range(m):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        inv = 1/M[r][c]; M[r] = [x*inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x-f*y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    for i in range(r, m): assert M[i][m] == 0, 'inconsistent equations'
    y = [Fraction(0)]*m
    for i, c in enumerate(piv): y[c] = M[i][m]
    h = h0[:]
    for i in range(m):
        for k, v in A[i].items(): h[k] += v*y[i]
    for line, b in zip(A, bvec): assert sum(c*h[k] for k, c in line.items()) == b
    Gq = []
    for n, B in enumerate(Bq):
        sz = len(V[reps[n]]); r_ = len(B)
        g = [[Fraction(0)]*sz for _ in range(sz)]
        for i in range(r_):
            for j in range(r_):
                x = h[vid[(n, min(i, j), max(i, j))]]
                for a in range(sz):
                    if B[i][a] == 0: continue
                    for b in range(sz):
                        if B[j][b]: g[a][b] += B[i][a]*x*B[j][b]
        Gq.append(g)
    # symmetrise: average over all group elements mapping the representative to u
    blocks = []
    for s in V:
        n, _ = where[s]
        rs = reps[n]
        mons = V[s]; pos = {m: i for i, m in enumerate(mons)}
        gs = [g for g in SYM if act_s(g, rs) == s]
        acc = [[Fraction(0)]*len(mons) for _ in mons]
        for g in gs:
            p = [pos[act_m(g, mm)] for mm in V[rs]]
            for a in range(len(mons)):
                for b in range(len(mons)):
                    acc[p[a]][p[b]] += Gq[n][a][b]
        blocks.append({'freq': s, 'monomials': mons, 'gram': [[str(x/len(gs)) for x in row] for row in acc]})
    out = os.path.join(sys.argv[1] if len(sys.argv) > 1 else '.', name)
    json.dump({'t': str(t), 'blocks': blocks}, open(out, 'w'), separators=(',', ':'))
    print('written', out)

if __name__ == '__main__':
    run(Fraction(4, 141), True, 'single_star_t_4_141.json')
    run(Fraction(5, 141), False, 'single_star_t_5_141.json')
