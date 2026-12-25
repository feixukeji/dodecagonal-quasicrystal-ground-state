"""Search for a continuous certificate.

Usage: python generate_continuous.py T deg_off deg_g output.json [time limit in seconds]
where t = T/141.  The certificates of the paper were produced with
    python generate_continuous.py 4 17 17 continuous_t_4_141.json 30
    python generate_continuous.py 4.4 29 23 continuous_t_22_705.json 60

Steps: (1) exact elimination of all linear equations over Q(sqrt3); (2) high-precision
orthonormalisation of the null space; (3) semidefinite programming with constraint
generation (Clarabel), maximising the margin; (4) back-substitution in high precision and
exact solution for the pivot variables.  The result is checked independently by
../verify_continuous.py.  Needs numpy, scipy, cvxpy, mpmath and python-flint."""
import sys, json, time
from fractions import Fraction as F
import numpy as np, cvxpy as cp, mpmath as mm
from flint import fmpq, fmpq_mat
import continuous_model as cm

T0 = time.time()
t141 = F(sys.argv[1]); do = int(sys.argv[2]); dg = int(sys.argv[3]); out = sys.argv[4]
TMAX = float(sys.argv[5]) if len(sys.argv) > 5 else 80
md = cm.Model(t141 / 141, do, dg)
n = md.n; t = float(md.t)
q = (2 + 3 ** .5) ** .5; q2 = q * q; h = 2 * q; c_sl = 1 + q2

# ---------------- (1) exact elimination ----------------
eqs = cm.linear_equations(md)
fq = lambda x: fmpq(x.numerator, x.denominator)
m = len(eqs)
# column order by pivoted numerical QR; rref then takes the leftmost independent columns
from scipy.linalg import qr as _qr
An = np.zeros((m, n))
for i, (_, row, _) in enumerate(eqs):
    for k, v in row.items(): An[i, k] = cm.fl(v)
An = An / np.maximum(np.linalg.norm(An, axis=1), 1e-300)[:, None]
order = [int(k) for k in _qr(An, pivoting=True, mode='economic')[2]]
pos = {k: j for j, k in enumerate(order)}
Md = fmpq_mat(2 * m, 2 * n + 1)
for i, (_, row, b) in enumerate(eqs):
    for k, v in row.items():       # column 2j: rational part, 2j+1: sqrt3 part
        j = pos[k]
        Md[2 * i, 2 * j] = fq(v[0]); Md[2 * i, 2 * j + 1] = fq(3 * v[1])
        Md[2 * i + 1, 2 * j] = fq(v[1]); Md[2 * i + 1, 2 * j + 1] = fq(v[0])
    Md[2 * i, 2 * n] = fq(b[0]); Md[2 * i + 1, 2 * n] = fq(b[1])
R, rk = Md.rref()
piv = []; c = 0
for i in range(rk):
    while R[i, c] == 0: c += 1
    piv.append(c); c += 1
assert piv[-1] < 2 * n, 'inconsistent equations'
assert rk % 2 == 0 and all(piv[2 * j] % 2 == 0 and piv[2 * j + 1] == piv[2 * j] + 1 for j in range(rk // 2))
pivots = [order[piv[2 * j] // 2] for j in range(rk // 2)]
free = [k for k in range(n) if k not in set(pivots)]
fr = lambda x: F(int(x.p), int(x.q))
# y_piv = p - sum_f Ff * y_f   (Q(sqrt3))
P0 = {}; PF = {}
for j, k in enumerate(pivots):
    P0[k] = (fr(R[2 * j, 2 * n]), fr(R[2 * j + 1, 2 * n]))
    PF[k] = {}
    for f in free:
        v = (fr(R[2 * j, 2 * pos[f]]), fr(R[2 * j + 1, 2 * pos[f]]))
        if v[0] or v[1]: PF[k][f] = v
print('unknowns', n, 'equations', m, 'exact rank', rk // 2, 'free', len(free), 't=%.0f' % (time.time() - T0), flush=True)

# ---------------- (2) orthonormalisation ----------------
mm.mp.dps = 80
s3 = mm.sqrt(3)
hp = lambda x: mm.mpf(x[0].numerator) / x[0].denominator + s3 * (mm.mpf(x[1].numerator) / x[1].denominator)
yp = [mm.mpf(0)] * n
for k in pivots: yp[k] = hp(P0[k])
cols = []
for f in free:
    v = [mm.mpf(0)] * n; v[f] = mm.mpf(1)
    for k in pivots:
        if f in PF[k]: v[k] = -hp(PF[k][f])
    cols.append(v)
Qb = []
for v in cols:
    for _ in range(2):
        for u in Qb:
            d = mm.fdot(u, v); v = [a - d * b for a, b in zip(v, u)]
    nv = mm.sqrt(mm.fdot(v, v)); Qb.append([a / nv for a in v])
for u in Qb:                      # particular solution orthogonal to the null space
    d = mm.fdot(u, yp); yp = [a - d * b for a, b in zip(yp, u)]
N0 = np.array([[float(a) for a in u] for u in Qb]).T
y0 = np.array([float(a) for a in yp])
print('orthonormalised |y0|=%.3g t=%.0f' % (np.abs(y0).max(), time.time() - T0), flush=True)

# ---------------- numerical basis functions ----------------
def cheb(x, K):
    T = [1.0, x]
    for k in range(1, K): T.append(2 * x * T[k] - T[k - 1])
    return np.array(T[:K + 1])
def basis(f, tau):
    K = md.deg[f]
    if f in ('A', 'gSS'): return cheb((tau - 2) / 2, K)
    if f in ('B', 'gLL'): return cheb((tau - 2 * q2) / (2 * q2), K)
    T = cheb((tau - c_sl) / h, K); T[1::2] *= h
    return T
def lin(f, tau):                  # length n+1 (last entry: constant term)
    r = np.zeros(n + 1); r[md.off[f]:md.off[f] + md.deg[f] + 1] = basis(f, tau); return r
def var(name, coef=1.0, const=0.0):
    r = np.zeros(n + 1); r[md.off[name]] = coef; r[-1] = const; return r
def const(c): r = np.zeros(n + 1); r[-1] = c; return r
def Cent(x):
    a = max(1 - x / 4, 0) ** .5; b = max(q2 - x / 4, 0) ** .5
    r = -lin('D', (a + b) ** 2) - lin('D', (b - a) ** 2); r[-1] += 3 * t; return r
def ent(a, b, tau, linw=None):
    order = {'L0': 0, 'SS': 1, 'LL': 2, 'SLp': 3, 'SLm': 4}
    a, b = sorted([a, b], key=order.get)
    if a == 'L0':
        if b == 'L0': return var('b' + linw, -2.0, 12 - 282 * t)
        if linw == 'S':
            return {'SS': const(-.5), 'LL': var('delta', -2.0, -1.5), 'SLp': var('beta'), 'SLm': var('beta')}[b]
        return {'SS': var('beta', -2.0, -1.5), 'LL': const(-.5), 'SLp': var('delta'), 'SLm': var('delta')}[b]
    if a == b: return lin('g' + a[:2], tau)
    if (a, b) == ('SS', 'LL'): return Cent(tau)
    if a == 'SS': return lin('A', tau)
    if a == 'LL': return lin('B', tau)
    return lin('D', tau)
def pair_types(tau):
    out = []
    if tau <= 4.001: out.append('SS')
    if tau <= 4 * q2 + .001: out.append('LL')
    if (q - 1) ** 2 - .0015 <= tau <= (q + 1) ** 2 + .0015: out.append('SL')   # SL = B_+ + B_-
    return out
def sent(a, b, tau):
    order = {'SS': 0, 'LL': 1, 'SL': 2}
    a, b = sorted([a, b], key=order.get)
    if a == b: return lin('g' + a, tau) if a != 'SL' else .5 * (lin('gSL', tau) + lin('D', tau))
    if (a, b) == ('SS', 'LL'): return Cent(tau)
    return lin('A' if a == 'SS' else 'B', tau)
def tensor(tau, types):
    return np.array([[sent(a, b, tau) for b in types] for a in types])
def delta_entry(tau):             # -2 (gSL-hD)/((tau-c)^2-h^2)
    den = (tau - c_sl) ** 2 - h * h
    if abs(den) < 1e-3:
        e = 1e-4; return (delta_entry(tau - e if tau > c_sl else tau + e))
    return -2 * (lin('gSL', tau) - lin('D', tau)) / den
def ltensor(tau, types, linw):
    return np.array([[ent(a, b, tau, linw) for b in types] for a in types])

blocks = cm.block_vectors()
special = [(cm.fl(tau), types, v, linw) for tau, types, v, linw in blocks]

# constraint blocks (G:(k,k,n+1), weight)
def deflate(G, W):
    Uk = np.linalg.svd(W.T)[2][W.shape[1]:].T
    return np.einsum('ia,ijk,jb->abk', Uk, G, Uk)
raw = []
def addb(G, W, wt):
    if W is not None: G = deflate(G, W)
    if G.shape[0]: raw.append(((G + G.transpose(1, 0, 2)) / 2, wt))
kern_delta = []
for tau, types, v, linw in special:
    vr = cm.reflect(types, v)
    if linw:
        U_, s_, _ = np.linalg.svd(np.array([v, vr], float).T, full_matrices=False)
        addb(ltensor(tau, types, linw), U_[:, s_ > 1e-8], 0.3)
        continue
    st = pair_types(tau)
    w = np.array([v[types.index(x)] if x != 'SL' else (v[types.index('SLp')] + v[types.index('SLm')]) for x in st], float)
    addb(tensor(tau, st), w[:, None] / np.linalg.norm(w) if np.any(w) else None, 0.3)
    if 'SL' in st:
        asym = v[types.index('SLp')] != v[types.index('SLm')]
        if asym: kern_delta.append(tau)
        else: addb(delta_entry(tau)[None, None, :], None, 0.3)
# near kernel points: reduced matrix D T^T G T D (D divides the kernel direction by tau-tau0)
for tau, types, v, linw in special:
    if linw: continue
    offs = (-3e-3, -1e-4, 1e-4, 1.0e-3) if abs(tau - 4) < 1e-6 or abs(tau - 4 * q2) < 1e-6 else (-3e-3, -1e-4, 1e-4, 3e-3)
    d_ = dict(zip(types, v))
    for e in offs:
        st = pair_types(tau + e)
        wk = np.array([d_.get(x, 0) if x != 'SL' else d_.get('SLp', 0) + d_.get('SLm', 0) for x in st], float)
        if np.any(wk):
            piv_ = int(np.argmax(np.abs(wk)))
            Tm = np.array([wk] + [np.eye(len(st))[j] for j in range(len(st)) if j != piv_])
            G = np.einsum('ia,abk,jb->ijk', Tm, tensor(tau + e, st), Tm)
            D_ = np.ones(len(st)); D_[0] = 1 / e
            G = G * D_[:, None, None] * D_[None, :, None]
            addb(G, None, 0.3)
    if d_.get('SLp', 0) != d_.get('SLm', 0):
        for e in (-3e-3, -1e-4, 1e-4, 3e-3):
            addb(delta_entry(tau + e)[None, None, :] / e ** 2, None, 0.3)
kpts = [s[0] for s in special if s[3] is None]
def weight(tau): return min(1.0, min(abs(tau - a) for a in kpts) ** 2)
edges = (0, (q - 1) ** 2, 1, 4, q2, (q + 1) ** 2, 4 * q2)
fine = np.unique(np.r_[np.linspace(0, 4 * q2, 2500),
    np.concatenate([np.r_[a + np.logspace(-2.3, -1, 12), a - np.logspace(-2.3, -1, 12)] for a in kpts] +
                   [np.r_[e + np.logspace(-5, -1, 20), e - np.logspace(-5, -1, 20)] for e in edges]),
    [(q - 1) ** 2 - .001, (q + 1) ** 2 + .001, 4.001, 4 * q2 + .001]])
fine = fine[(fine >= 0) & (fine <= 4 * q2 + .001)]
for tau in fine:
    if min(abs(tau - a) for a in kpts) < 4e-3: continue
    st = pair_types(tau)
    addb(tensor(tau, st), None, weight(tau))
    if 'SL' in st:
        addb(delta_entry(tau)[None, None, :], None, min([1.0] + [(tau - a) ** 2 for a in kern_delta]))
# s=0
gc = lambda sig, k: (lambda r: (r.__setitem__(md.off['g' + sig] + k, 1.0), r)[1])(np.zeros(n + 1))
for k in range(2, dg + 1, 2):
    Km = -2 * np.array([[gc('SS', k), gc('SL', k)], [gc('SL', k), gc('LL', k)]])
    addb(Km, np.array([[1.0], [(-1.0) ** (k // 12)]]) / 2 ** .5 if k % 12 == 0 else None, 0.0)
Hb = {sig: const(3 * t) - 2 * gc(sig, 0) for sig in ('SS', 'LL', 'SL')}
Y = np.array([[const(3384 * t - 96), var('bS'), var('bL')], [var('bS'), Hb['SS'], Hb['SL']], [var('bL'), Hb['SL'], Hb['LL']]])
u = np.array([[1.0], [12], [12]])
u = np.linalg.qr(np.array([[1.0, 0, 0], [1, 12, 12]]).T)[0] if md.c0 == 0 else u / np.linalg.norm(u)
addb(Y, u, 0.0)
# small |s|: G(tau) - K_rho(tau) >= 0
def Krho(tau):
    a_, b_ = 1 - tau / 4, 1 - tau / (4 * q2)
    out = {k: np.zeros(n + 1) for k in ('SS', 'SL', 'LL')}
    for k in range(2, dg + 1, 2):
        h_ = k // 2
        out['SS'] += -2 * gc('SS', k) * a_ ** k
        out['SL'] += -2 * gc('SL', k) * (a_ * b_) ** h_
        out['LL'] += -2 * gc('LL', k) * b_ ** k
    return np.array([[out['SS'], out['SL']], [out['SL'], out['LL']]])
for tau in np.linspace(0, 0.05, 11):
    G = tensor(tau, ['SS', 'LL']) - Krho(tau)
    addb(G, np.array([[1.0], [1.0]]) / 2 ** .5 if (md.c0 == 0 and tau == 0) else None, 0.0)

# ---------------- (3) preconditioning and SDP ----------------
J = np.vstack([(G[:, :, :-1] @ N0).reshape(-1, N0.shape[1]) / t for G, wt in raw[::7]])
_, sv, vt = np.linalg.svd(J, full_matrices=False)
keep = sv > 1e-9 * sv[0]
P = vt[keep].T / (sv[keep] / 10.0)
print('preconditioning: directions', int(keep.sum()), '/', len(sv), flush=True)
N1 = N0 @ P
nw = N1.shape[1]
BL = []
for G, wt in raw:
    G = G / t
    M = G[:, :, :-1] @ N1; C = G[:, :, :-1] @ y0 + G[:, :, -1]
    if wt == 0.0:
        sc = max(np.abs(M).max() * (M.shape[-1]) ** .5 * 3, np.abs(C).max(), 1e-12); M = M / sc; C = C / sc; wt = 1e-3
    BL.append((M, C, wt))
wv = cp.Variable(nw); mv = cp.Variable()
def con(M, C, wt):
    k = C.shape[0]
    X = cp.reshape(M.reshape(k * k, nw) @ wv + C.reshape(k * k), (k, k), order='C')
    return (X + X.T) / 2 - mv * wt * np.eye(k) >> 0
sel = set(range(0, len(BL), max(1, len(BL) // 260)))
sel |= {i for i, (M, C, wt) in enumerate(BL) if wt in (1e-3, 0.3)}
best = None
for it in range(60):
    pr = cp.Problem(cp.Maximize(mv), [mv <= 0.05, cp.abs(wv) <= 100] + [con(*BL[i]) for i in sorted(sel)])
    pr.solve(solver=cp.CLARABEL)
    if wv.value is None: print('no solution', pr.status); break
    w_ = wv.value
    vals = []
    for i, (M, C, wt) in enumerate(BL):
        X = M @ w_ + C; lam = np.linalg.eigvalsh((X + X.T) / 2)[0]
        vals.append((lam / wt, i))
    vals.sort()
    if best is None or vals[0][0] > best[0]: best = (vals[0][0], w_.copy())
    print('it', it, pr.status, 'model %.3g actual %.3g' % (mv.value, vals[0][0]), 'blocks', len(sel), 't=%.0f' % (time.time() - T0), flush=True)
    if vals[0][0] > 0.25 * mv.value > 0 or mv.value < -2e-3 or time.time() - T0 > TMAX: break
    add = []
    for v_, i in vals:
        if v_ >= 0.5 * mv.value: break
        if i not in sel and all(abs(i - j) > 6 for j in add): add.append(i)
        if len(add) >= 40: break
    if not add: break
    sel |= set(add)
margin, w_ = best
print('best margin', margin)

# ---------------- (4) back-substitution ----------------
wN = P @ w_
yhp = [yp[k] + mm.fsum(Qb[j][k] * mm.mpf(float(wN[j])) for j in range(len(Qb))) for k in range(n)]
DEN = 10 ** 50
y = [None] * n
for f in free: y[f] = (F(int(mm.nint(yhp[f] * DEN)), DEN), F(0))
for k in pivots:
    s = P0[k]
    for f, v in PF[k].items(): s = cm.sub(s, cm.mul(v, y[f]))
    y[k] = s
print('largest change after back-substitution', max(abs(float(hp(y[k]) - yhp[k])) for k in range(n)))
json.dump({'t': str(md.t), 'deg_off': do, 'deg_g': dg, 'margin_numeric': float(margin),
           'y': [[str(a), str(b)] for a, b in y]}, open(out, 'w'))
print('written', out, 't=%.0f' % (time.time() - T0))
