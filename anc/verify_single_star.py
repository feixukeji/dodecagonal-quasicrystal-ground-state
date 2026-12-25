"""Exact verification of the single-star certificates (Theorem "single star").
Integers and rational numbers only; standard library.

Usage:  python verify_single_star.py [certificate_t_4_141 certificate_t_5_141]

Unknowns: 24 amplitudes a_d, d in D, with a_{-d} = conj(a_d).  For t = 4/141 and 5/141
the certificate lists, for 169 frequencies s, a vector v_s of monomials of frequency s and
a rational symmetric matrix G_s.  Checked:
  1. P_t(a) = sum_s v_s^* G_s v_s as polynomials, where
     P_t = (12-282t) m2 - m3 + t m4 + 3384 t - 96 and m_j is the mean of psi_a^j;
  2. every G_s is positive semidefinite (exact LDL^T) with the stated kernel: for s != 0
     the constant vector; for s = 0 (monomials 1, |a_d|^2) the constant vector at
     t = 5/141, and the span of (1,0,...,0), (0,1,...,1) at t = 4/141;
  3. the monomial equalities forced by the kernels generate a sublattice of Z^24 whose
     quotient is free of rank 4, so that unimodular solutions are a_d = exp(i lambda(d))
     with lambda in Hom(Z[zeta12], R/2 pi Z).
"""
import json, os, sys, itertools, collections
from fractions import Fraction


def fail(msg):
    raise SystemExit('REJECTED: ' + str(msg))


def check(cond, *msg):
    if not cond:
        fail(msg)


# Z[zeta12] in the basis 1, z, z^2, z^3, with z^4 = z^2 - 1
def mz(v):
    a, b, c, d = v
    return (-d, a, b + d, c)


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
ZERO = (0, 0, 0, 0)
REPS = [i for i in range(24) if i < NEG[i]]


def freq(m):
    s = ZERO
    for i in m:
        s = add(s, D[i])
    return s


def target(t):
    """Coefficients of P_t, expanded from the definition."""
    T = collections.defaultdict(Fraction)
    for i in range(24):
        T[tuple(sorted((i, NEG[i])))] += 12 - 282 * t
    pairs = collections.defaultdict(list)
    for i in range(24):
        for j in range(24):
            pairs[add(D[i], D[j])].append((i, j))
    for k in range(24):
        for (i, j) in pairs.get(neg(D[k]), []):
            T[tuple(sorted((i, j, k)))] -= 1
    for s, L in pairs.items():
        for (i, j) in L:
            for (k, l) in pairs[neg(s)]:
                T[tuple(sorted((i, j, k, l)))] += t
    T[()] += 3384 * t - 96
    return T


def ldl_rank(G):
    """Exact test of positive semidefiniteness; returns the rank."""
    n = len(G)
    A = [row[:] for row in G]
    rank = 0
    for c in range(n):
        d = A[c][c]
        check(d >= 0, 'negative pivot')
        if d == 0:
            check(all(A[c][k] == 0 for k in range(c, n)), 'zero pivot with non-zero row')
            continue
        rank += 1
        for r in range(c + 1, n):
            f = A[r][c] / d
            for k in range(c + 1, n):
                A[r][k] -= f * A[c][k]
    return rank


def quotient_invariants(rows, n):
    """Smith normal form of Z^n / <rows>: (free rank, invariant factors other than 1)."""
    M = [list(r) for r in rows if any(r)]
    diag = []
    col = 0
    while M and col < n:
        while True:
            nz = [(abs(M[i][j]), i, j) for i in range(len(M)) for j in range(col, n) if M[i][j]]
            if not nz:
                M = []
                break
            _, i, j = min(nz)
            M[0], M[i] = M[i], M[0]
            for r in M:
                r[col], r[j] = r[j], r[col]
            p = M[0][col]
            dirty = False
            for i in range(1, len(M)):
                f = M[i][col] // p
                if f:
                    M[i] = [a - f * b for a, b in zip(M[i], M[0])]
                if M[i][col]:
                    dirty = True
            for j in range(col + 1, n):
                f = M[0][j] // p
                if f:
                    for r in M:
                        r[j] -= f * r[col]
                if M[0][j]:
                    dirty = True
            if dirty:
                continue
            bad = next((i for i in range(1, len(M)) if any(x % p for x in M[i])), None)
            if bad is None:
                diag.append(abs(p))
                M = [r for r in M[1:] if any(r)]
                break
            M[0] = [a + b for a, b in zip(M[0], M[bad])]
        col += 1
    return n - len(diag), [d for d in diag if d != 1]


def verify(path, t_expected):
    C = json.load(open(path))
    t = Fraction(C['t'])
    check(t == t_expected, 'wrong value of t')
    total = collections.defaultdict(Fraction)
    seen = set()
    relations = []
    for blk in C['blocks']:
        s = tuple(blk['freq'])
        check(s not in seen, 'frequency listed twice')
        seen.add(s)
        mons = [tuple(m) for m in blk['monomials']]
        check(len(set(mons)) == len(mons), 'repeated monomial')
        check(all(freq(m) == s for m in mons), 'monomial of wrong frequency')
        G = [[Fraction(x) for x in row] for row in blk['gram']]
        n = len(mons)
        check(len(G) == n and all(len(r) == n for r in G), 'matrix size')
        check(all(G[a][b] == G[b][a] for a in range(n) for b in range(n)), 'matrix not symmetric')
        rank = ldl_rank(G)
        row_sums = [sum(row) for row in G]
        if s == ZERO:
            check(mons[0] == () and sorted(mons[1:]) == sorted(tuple(sorted((i, NEG[i]))) for i in REPS),
                  'monomials at frequency zero')
            if t == Fraction(4, 141):
                check(all(row[0] == 0 for row in G), '(1,0,...,0) is not in the kernel')
                check(all(x == 0 for x in row_sums) and rank == n - 2, 'kernel at frequency zero')
            else:
                check(all(x == 0 for x in row_sums) and rank == n - 1, 'kernel at frequency zero')
        else:
            check(all(x == 0 for x in row_sums), 'constant vector not in the kernel', s)
            check(rank == n - 1, 'kernel too large', s, rank, n)
            for m in mons[1:]:
                row = [0] * 24
                for i in m:
                    row[i] += 1
                for i in mons[0]:
                    row[i] -= 1
                relations.append(row)
        for a in range(n):
            for b in range(n):
                if G[a][b]:
                    mono = tuple(sorted([NEG[i] for i in mons[a]] + list(mons[b])))
                    total[mono] += G[a][b]
    T = target(t)
    for m in set(total) | set(T):
        check(total.get(m, 0) == T.get(m, 0), 'identity fails at monomial', m)
    for i in range(24):
        row = [0] * 24
        row[i] += 1
        row[NEG[i]] += 1
        relations.append(row)
    free, torsion = quotient_invariants(relations, 24)
    check(free == 4 and not torsion, 'equality set', free, torsion)
    check(sum(T.values()) == 0, 'the dodecagonal field is not a zero of P_t')
    print('t = %s: %d frequencies; identity, semidefiniteness, kernels and lattice verified'
          % (t, len(C['blocks'])))


if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    args = sys.argv[1:] or [os.path.join(here, 'certificates', 'single_star_t_4_141.json'),
                            os.path.join(here, 'certificates', 'single_star_t_5_141.json')]
    check(len(args) == 2, 'two certificates expected')
    verify(args[0], Fraction(4, 141))
    verify(args[1], Fraction(5, 141))
    print('ACCEPTED: P_t >= 0 for t = 4/141 and 5/141, hence for all t in between')
