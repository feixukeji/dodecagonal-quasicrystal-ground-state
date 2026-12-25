"""Floating-point sanity check, NOT part of any proof: evaluate the formula for Sigma_t
as written in the paper on random trigonometric polynomials with wavevectors on the two
circles and compare with P_t.  On such fields the two must agree (up to rounding).
Needs numpy and mpmath.

Usage:  python check_continuous_formula.py [certificate ...]
"""
import sys, os, json
from fractions import Fraction as F
import numpy as np
import mpmath as mp

mp.mp.dps = 60
q = (2 + 3 ** .5) ** .5
q2 = q * q
S3 = mp.sqrt(3)


def load(path):
    J = json.load(open(path))
    t = F(J['t'])
    K, Kg = J['deg_off'], J['deg_g']
    y = [mp.mpf(F(a).numerator) / F(a).denominator + S3 * mp.mpf(F(b).numerator) / F(b).denominator
         for a, b in J['y']]
    it = iter(y)
    take = lambda n: [next(it) for _ in range(n)]
    d = {}
    for name, n in (('hA', K), ('hB', K), ('hD', K), ('g11', Kg), ('gqq', Kg), ('g1q', Kg)):
        d[name] = take(n + 1)
    d['beta'], d['gamma'], d['b1'], d['bq'] = take(4)
    return float(t), d


def evaluate(name, c, tau):
    Q2 = 2 + S3
    tau = mp.mpf(tau)
    if name in ('hA', 'g11'):
        x, h = (tau - 2) / 2, None
    elif name in ('hB', 'gqq'):
        x, h = (tau - 2 * Q2) / (2 * Q2), None
    else:
        h = 2 * mp.sqrt(Q2)
        x = (tau - 1 - Q2) / h
    T = [mp.mpf(1), x]
    for k in range(1, len(c) - 1):
        T.append(2 * x * T[k] - T[k - 1])
    s = mp.mpf(0)
    for k in range(len(c)):
        s += c[k] * T[k] * (h if h is not None and k % 2 else 1)
    return s


def run(path):
    t, d = load(path)
    cache = {}

    def f(name, tau):
        key = (name, round(tau, 9))
        if key not in cache:
            cache[key] = float(evaluate(name, d[name], tau))
        return cache[key]

    beta, gamma, b1, bq = (float(d[k]) for k in ('beta', 'gamma', 'b1', 'bq'))

    def G(tau):
        a2, b2_ = max(1 - tau / 4, 0), max(q2 - tau / 4, 0)
        w = (a2 * b2_) ** .5
        hC = 3 * t - f('hD', a2 + b2_ + 2 * w) - f('hD', a2 + b2_ - 2 * w)
        mid = 0.5 * (f('g1q', tau) + f('hD', tau))
        return np.array([[f('g11', tau), hC, f('hA', tau)], [hC, f('gqq', tau), f('hB', tau)],
                         [f('hA', tau), f('hB', tau), mid]])

    def delta(tau):
        k2 = -((tau - 1 - q2) ** 2 - 4 * q2) / 4
        if abs(k2) < 1e-4:
            tau += 1e-3 if tau < 1 + q2 else -1e-3
            k2 = -((tau - 1 - q2) ** 2 - 4 * q2) / 4
        return (f('g1q', tau) - f('hD', tau)) / (2 * k2)

    degrees = range(2, len(d['g11']), 2)
    Kn = {n: -2 * np.array([[float(d['g11'][n]), float(d['g1q'][n])], [float(d['g1q'][n]), float(d['gqq'][n])]])
          for n in degrees}

    def chi0(tau):
        u = min(max((tau - 1 / 40) / (1 / 40), 0.0), 1.0)
        return 1 - u * u * u * (10 - 15 * u + 6 * u * u)

    R = {1: 1.0, 2: q}

    def check_field(vectors, label, rng):
        K, ty, a = [], [], []
        for k, s in vectors:
            c = (rng.normal() + 1j * rng.normal()) * 0.3
            K += [k, -k]
            ty += [s, s]
            a += [c, np.conj(c)]
        K, a = np.array(K), np.array(a)
        n = len(K)
        key = lambda s: (round(s.real, 6) + 0.0, round(s.imag, 6) + 0.0)
        freq = {}
        for i in range(n):
            for j in range(n):
                s = K[i] + K[j]
                freq.setdefault(key(s), [s, []])[1].append((i, j))
        single = {key(K[i]): i for i in range(n)}
        m2 = sum(abs(a) ** 2)
        m3 = m4 = 0
        for kk, (s, pairs) in freq.items():
            b = sum(a[i] * a[j] for i, j in pairs)
            mk = key(-s)
            if mk in freq:
                m4 += (b * sum(a[i] * a[j] for i, j in freq[mk][1])).real
            if mk in single:
                m3 += (b * a[single[mk]]).real
        P = (12 - 282 * t) * m2 - m3 + t * m4 + 3384 * t - 96

        M = {s: sum(abs(a[i]) ** 2 for i in range(n) if ty[i] == s) for s in (1, 2)}
        sigma = 3384 * t - 96 + 2 * (b1 * M[1] + bq * M[2])
        sigma += (12 - 282 * t - 2 * b1) * M[1] + (12 - 282 * t - 2 * bq) * M[2]
        x = {1: np.array([-0.5, -1.5 - 2 * gamma, beta]), 2: np.array([-1.5 - 2 * beta, -0.5, gamma])}
        for kk, (s, pairs) in freq.items():
            tau = abs(s) ** 2
            if tau < 1e-9:
                tau = 0.0
            B = np.zeros(3, complex)
            J = 0j
            Z = {m: np.zeros(2, complex) for m in Kn}
            chi = chi0(tau)
            for i, j in pairs:
                p = a[i] * a[j]
                if ty[i] == ty[j]:
                    B[ty[i] - 1] += p
                    if chi > 0:
                        w = (K[i] - K[j]) / (2 * R[ty[i]])
                        for m in Kn:
                            Z[m][ty[i] - 1] += chi * w ** m * p
                else:
                    B[2] += p
                    if ty[i] == 1:       # J = d1 psi1 d2 psiq - d2 psi1 d1 psiq
                        J -= (K[i].real * K[j].imag - K[i].imag * K[j].real) * p
            Gt = G(tau)
            if chi > 0:
                rho = [max(1 - tau / 4, 0) ** .5, (1 - tau / (4 * q2)) ** .5]
                Krho = sum(Kn[m] * np.outer([rho[0] ** m, rho[1] ** m], [rho[0] ** m, rho[1] ** m]) for m in Kn)
                Gt = Gt.copy()
                Gt[:2, :2] -= chi ** 2 * Krho
                sigma += sum(np.real(np.conj(Z[m]) @ Kn[m] @ Z[m]) for m in Kn)
            sigma += np.real(np.conj(B) @ Gt @ B)
            if (q - 1) ** 2 - 1e-6 <= tau <= (q + 1) ** 2 + 1e-6:
                sigma += 4 * delta(tau) * abs(J) ** 2
            if kk in single:
                i = single[kk]
                sigma += 2 * np.real(np.conj(a[i]) * (x[ty[i]] @ B))
        rel = abs(P - sigma) / max(1.0, abs(P))
        print('  %-14s %3d wavevectors  P_t = %.10f  Sigma_t = %.10f  difference %.1e'
              % (label, n, P, sigma, rel))
        return rel

    rng = np.random.default_rng(1)
    z = np.exp(1j * np.pi / 6)
    S0 = [(z ** j, 1) for j in range(6)]
    L0 = [(z ** j * (1 + z), 2) for j in range(6)]
    print(os.path.basename(path), 't = %.6f' % t)
    worst = 0
    for _ in range(2):
        vecs = [(np.exp(1j * rng.uniform(0, np.pi)), 1) for _ in range(4)] + \
               [(q * np.exp(1j * rng.uniform(0, np.pi)), 2) for _ in range(4)]
        worst = max(worst, check_field(vecs, 'generic', rng))
    worst = max(worst, check_field(S0 + L0, 'one star', rng))
    w = np.exp(0.3j)
    worst = max(worst, check_field(S0[:3] + L0[:3] + [(k * w, s) for k, s in S0[:3] + L0[:3]], 'two stars', rng))
    for _ in range(2):           # nearly opposite wavevectors: small non-zero |s|
        th = rng.uniform(0, np.pi)
        vecs = [(np.exp(1j * th), 1), (-np.exp(1j * (th + 0.11)), 1), (-np.exp(1j * (th - 0.19)), 1),
                (q * np.exp(1j * (th + 0.7)), 2), (-q * np.exp(1j * (th + 0.75)), 2),
                (-q * np.exp(1j * (th + 0.62)), 2), (np.exp(1j * (th + 1.9)), 1)]
        worst = max(worst, check_field(vecs, 'near-opposite', rng))
    print('  largest relative difference %.1e' % worst)
    if worst > 1e-7:
        raise SystemExit('MISMATCH')


if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    for p in sys.argv[1:] or [os.path.join(here, 'certificates', 'continuous_t_4_141.json'),
                              os.path.join(here, 'certificates', 'continuous_t_22_705.json')]:
        run(p)
