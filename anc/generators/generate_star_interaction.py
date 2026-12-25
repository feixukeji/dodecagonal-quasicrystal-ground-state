"""Search for the certificate of the inequality between stars (semidefinite programming
in floating point, then rounding to rationals).

Usage: python generate_star_interaction.py [kappa=17/20] [output]

This program only *finds* a certificate.  Its correctness is checked independently, in
exact and interval arithmetic, by ../verify_star_interaction.py.  Needs numpy and cvxpy
with the Clarabel solver.  In the code, a "block" is a star and a "cross" pair is a pair
of wavevectors in different stars."""
import sys, json, itertools, collections
from fractions import Fraction
import numpy as np, cvxpy as cp

z = np.exp(1j*np.pi/6); q = abs(1+z); Q = q*q
D = [z**j for j in range(12)] + [z**j*(1+z) for j in range(12)]
TYPES = ('SS', 'LL', 'SL+', 'SL-')
RAD = {'SS': (1, 1), 'LL': (q, q), 'SL': (1, q)}
R = {'SS': 2.0, 'LL': 2*Q, 'SL': 1+Q}

def fam(t): return t[:2]
def det(a, b): return a.real*b.imag - a.imag*b.real

def decomps(s):
    """All decompositions s = k+k' as {type: (k,k')}; SS/LL: k left of s; SL: k short."""
    L = abs(s); out = {}
    for name in ('SS', 'LL', 'SL'):
        r1, r2 = RAD[name]
        if L < abs(r1-r2)-1e-9 or L > r1+r2+1e-9: continue
        c = (L*L+r1*r1-r2*r2)/(2*L); h2 = r1*r1-c*c; u = s/L
        h = np.sqrt(h2) if h2 > 1e-10 else 0.0
        if name != 'SL':
            k = (c+1j*h)*u; out[name] = (k, s-k)
        elif h == 0.0:
            k = c*u; out['SL+'] = (k, s-k)          # collinear: a single SL decomposition
        else:
            for sg, nm in ((1, 'SL+'), (-1, 'SL-')):
                k = (c+1j*sg*h)*u; out[nm] = (k, s-k)
    return out

def block(v):
    """Angle of the star containing v (degrees, mod 30)."""
    a = np.degrees(np.angle(v)) - (15 if abs(abs(v)-q) < 1e-7 else 0)
    return a % 30
def same(a, b):
    d = (block(a)-block(b)) % 30
    return min(d, 30-d) < 1e-6

def quad_from_label(lab):
    if lab[0] == 'Q':
        _, i, j, dec = lab
        k1, k2 = D[i], D[j]; k3, k4 = decomps(-(k1+k2))[dec]
        return (k1, k2, k3, k4)
    _, qlab, slot, sa, sb = lab
    s = slot_sum(quad_from_label(qlab), slot)
    d = decomps(s); a = d[sa]; b = d[sb]
    return (-a[0], -a[1], b[0], b[1])

SLOTS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
def slot_sum(M, slot):
    (a, b), _ = SLOTS[slot]; return M[a]+M[b]
def tied(M, slot):
    (a, b), (c, d) = SLOTS[slot]
    return same(M[a], M[b]) or same(M[c], M[d])

def pair_type(s, x, y):
    for t, (a, b) in decomps(s).items():
        if (abs(a-x) < 1e-6 and abs(b-y) < 1e-6) or (abs(a-y) < 1e-6 and abs(b-x) < 1e-6):
            return t
    raise RuntimeError('pair not found')

def slot_key(M, slot):
    """Pairing -> (frequency, type a, type b).  For {12|34}: s = k1+k2, decompositions {-k3,-k4} and {k1,k2}."""
    (a, b), (c, d) = SLOTS[slot]
    s = M[a]+M[b]
    return s, pair_type(s, -M[c], -M[d]), pair_type(s, M[a], M[b])

def is_S(M):
    """Does M have two vectors in one star?"""
    return any(tied(M, p) for p in range(3))
def one_block(M): return all(same(M[0], M[i]) for i in range(1, 4))
def has_opposite(M): return any(abs(M[a]+M[b]) < 1e-8 for a, b in itertools.combinations(range(4), 2))

def congr_key(M):
    best = None
    for i in range(4):
        rot = np.conj(M[i])/abs(M[i])
        for refl in (False, True):
            t = tuple(sorted((round((rot*v).real, 5)+0.0, round((np.conj(rot*v) if refl else rot*v).imag, 5)+0.0) for v in M))
            if best is None or t < best: best = t
    return best

# ---------- frequencies ----------
freqs = []   # representatives (positive moduli)
def fid(L):
    for n, x in enumerate(freqs):
        if abs(x-L) < 1e-6: return n
    freqs.append(L); return len(freqs)-1

def enumerate_S():
    out = []; seen = set()
    for i in range(24):
        for j in range(i, 24):
            u = D[i]+D[j]
            if abs(u) < 1e-9: continue
            for dec, (k3, k4) in decomps(-u).items():
                if same(k3, D[0]) and same(k4, D[0]): continue
                M = (D[i], D[j], k3, k4)
                k = congr_key(M)
                if k not in seen:
                    seen.add(k); out.append(('Q', i, j, dec))
    return out

def mirror(t): return {'SS': 'SS', 'LL': 'LL', 'SL+': 'SL-', 'SL-': 'SL+'}[t]
def cross_types(L):
    d = decomps(complex(L, 0))
    return [t for t in TYPES if t in d and not same(*d[t])]

def build_M_list():
    Ms = []; seen = {}
    def add(lab):
        M = quad_from_label(lab)
        assert not one_block(M) and not has_opposite(M), lab
        k = congr_key(M)
        if k not in seen:
            seen[k] = len(Ms); Ms.append((lab, M))
    S = enumerate_S()
    for lab in S: add(lab)
    special = {}     # frequencies of pairings next to a same-star pair
    for lab in S:
        M = quad_from_label(lab)
        for p in range(3):
            if not tied(M, p):
                special.setdefault(fid(abs(slot_sum(M, p))), (lab, p))
    for n, (lab, p) in sorted(special.items()):
        ct = cross_types(freqs[n])
        for sa, sb in itertools.combinations(ct, 2):
            add(('E', lab, p, sa, sb))
    return S, Ms, special

def main():
    kappa = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(17, 20)
    out = sys.argv[2] if len(sys.argv) > 2 else 'star_interaction.json'
    k = float(kappa)
    S, Ms, special = build_M_list()
    print('same-star orbits', len(S), ' quadruples with free shares', len(Ms), ' special frequencies', len(special), flush=True)
    e = {p: cp.Variable() for p in R}; g1, g2, g, a1, slack = [cp.Variable() for _ in range(5)]
    a2 = (3-a1-g*(2+2*Q))/2
    def w(t1, t2, t):
        key = tuple(sorted((fam(t1), fam(t2))))
        if key == ('LL', 'SS'): return a1+g*t
        if key == ('SL', 'SL'): return a2+g*t
        if key == ('SL', 'SS'): return 1+g1*(t-(3+Q)/3)
        if key == ('LL', 'SL'): return 1+g2*(t-(1+3*Q)/3)
        raise RuntimeError(key)
    def gbase(p, t): return (3-k)/2+e[p]*(R[p]-t)
    cons = []; W = []; over = {}
    for n, (lab, M) in enumerate(Ms):
        v = cp.Variable(3); W.append(v); cons.append(cp.sum(v) == 3)
        for p in range(3):
            if tied(M, p): cons.append(v[p] == 0); continue
            s, ta, tb = slot_key(M, p); f = fid(abs(s))
            for x, y in ((ta, tb), (mirror(ta), mirror(tb))):
                key = (f, frozenset((x, y)))
                if key in over:
                    m2, p2 = over[key]
                    if (m2, p2) != (n, p): cons.append(W[m2][p2] == v[p])
                else: over[key] = (n, p)
    # diagonal corrections only at frequencies carrying free shares and their partners
    used = sorted({f for f, _ in over})
    def partner(f, p):
        t2 = 2*R[p]-freqs[f]**2
        return None if t2 < 1e-9 else fid(np.sqrt(t2))
    dgfreq = {}      # (f, family) -> (quadruple, pairing, partner frequency?)
    for n, (lab, M) in enumerate(Ms):
        for p in range(3):
            if tied(M, p): continue
            f = fid(abs(slot_sum(M, p)))
            for t in cross_types(freqs[f]): dgfreq.setdefault((f, fam(t)), (n, p, False))
    for (f, p), (n, sl, _) in list(dgfreq.items()):
        h = partner(f, p)
        if h is not None and (h, p) not in dgfreq: dgfreq[(h, p)] = (n, sl, True)
    dg = {key: cp.Variable() for key in dgfreq}
    for (f, p), var in dg.items():
        h = partner(f, p)
        if h is None: cons.append(var <= 0)
        elif (h, p) in dg: cons.append(var+dg[(h, p)] <= 0)
        else: cons.append(var <= 0)
    allf = sorted(set(used) | {f for f, _ in dg})
    for f in allf:
        L = freqs[f]; t = L*L; ct = cross_types(L); n = len(ct)
        if n == 0: continue
        M_ = [[None]*n for _ in range(n)]
        for a in range(n):
            for b in range(n):
                if a == b:
                    M_[a][b] = gbase(fam(ct[a]), t)+dg.get((f, fam(ct[a])), 0)
                else:
                    key = (f, frozenset((ct[a], ct[b])))
                    M_[a][b] = W[over[key][0]][over[key][1]] if key in over else w(ct[a], ct[b], t)
        Mx = cp.bmat(M_); cons.append((Mx+Mx.T)/2-slack*np.eye(n) >> 0)
    E = np.eye(3); s2 = np.sqrt(2)
    for lo, hi, idx, anti in [(0, (q-1)**2, [0, 1], False), ((q-1)**2, 4, [0, 1, 2], True),
                             (4, (q+1)**2, [1, 2], True), ((q+1)**2, 4*Q, [1], False)]:
        for t in (lo, hi):
            sym = cp.bmat([[gbase('SS', t), w('SS', 'LL', t), s2*w('SS', 'SL', t)],
                           [w('SS', 'LL', t), gbase('LL', t), s2*w('LL', 'SL', t)],
                           [s2*w('SS', 'SL', t), s2*w('LL', 'SL', t), gbase('SL', t)+w('SL', 'SL', t)]])
            P = E[idx]; cons.append(P @ sym @ P.T - slack*np.eye(len(idx)) >> 0)
            if anti: cons.append(gbase('SL', t)-w('SL', 'SL', t) >= slack)
    pr = cp.Problem(cp.Maximize(slack), cons+[slack <= 1])
    pr.solve(solver=cp.CLARABEL, tol_gap_abs=1e-11, tol_gap_rel=1e-11, tol_feas=1e-11)
    print(pr.status, 'kappa', kappa, 'slack', slack.value, ' matrices', len(allf), flush=True)
    assert slack.value > 1e-4
    # second step: keep half of the slack and make the diagonal corrections sparse
    target = float(slack.value)/2
    l1 = cp.sum(cp.hstack([cp.abs(v) for v in dg.values()]))
    pr2 = cp.Problem(cp.Minimize(l1), cons+[slack >= target])
    pr2.solve(solver=cp.CLARABEL, tol_gap_abs=1e-11, tol_gap_rel=1e-11, tol_feas=1e-11)
    print(pr2.status, 'slack after sparsification', slack.value, ' sum|dg|', l1.value, flush=True)
    # ---------- rounding to rationals ----------
    DEN = 10**8
    def rat(x): return Fraction(int(round(float(x)*DEN)), DEN)
    par = {'eSS': rat(e['SS'].value), 'eLL': rat(e['LL'].value), 'eSL': rat(e['SL'].value),
           'g1': rat(g1.value), 'g2': rat(g2.value), 'g': rat(g.value), 'a1': rat(a1.value)}
    # shares: equality constraints handled by union-find
    parent = {}
    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for n, (lab, M) in enumerate(Ms):
        for p in range(3):
            if tied(M, p): continue
            s, ta, tb = slot_key(M, p); f = fid(abs(s))
            for x, y in ((ta, tb), (mirror(ta), mirror(tb))):
                a = find((n, p)); b = find(over[(f, frozenset((x, y)))])
                if a != b: parent[a] = b
    shares = []
    val = {}
    for n, (lab, M) in enumerate(Ms):
        good = [p for p in range(3) if not tied(M, p)]
        roots = [find((n, p)) for p in good]
        vec = [Fraction(0)]*3
        unknown = [p for p, r in zip(good, roots) if r not in val]
        known = sum(val[r] for r in roots if r in val)
        if unknown:
            for p, r in zip(good, roots):
                if r not in val and r != find((n, unknown[-1])):
                    val[r] = rat(W[n].value[p])
            last = find((n, unknown[-1]))
            mult = sum(1 for r in roots if r == last)
            val[last] = (3-sum((val[r] for r in roots if r != last), Fraction(0)))/mult
        for p, r in zip(good, roots): vec[p] = val[r]
        assert sum(vec) == 3, (lab, vec)
        shares.append(vec)
    dgr = {}
    for key, var in dg.items():
        x = rat(var.value)
        if abs(x) < Fraction(1, 10**6): x = Fraction(0)
        dgr[key] = x
    for (f, p) in sorted(dgr):
        h = partner(f, p)
        if h is not None and (h, p) in dgr:
            if dgr[(f, p)]+dgr[(h, p)] > 0: dgr[(h, p)] = -dgr[(f, p)]
        elif dgr[(f, p)] > 0: dgr[(f, p)] = Fraction(0)
    cert = {'kappa': str(kappa), 'params': {a: str(b) for a, b in par.items()},
            'quadruples': [{'label': lab, 'shares': [str(x) for x in vec]} for (lab, M), vec in zip(Ms, shares)],
            'diag': [{'quadruple': dgfreq[key][0], 'slot': dgfreq[key][1], 'partner': dgfreq[key][2], 'family': key[1], 'value': str(v)}
                     for key, v in sorted(dgr.items()) if v != 0]}
    json.dump(cert, open(out, 'w'), indent=0)
    print('written', out, ' diagonal corrections', len(cert['diag']))

if __name__ == '__main__':
    main()
