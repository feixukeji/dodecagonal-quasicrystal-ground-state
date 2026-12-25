"""Negative tests: change numbers in the certificates so that a condition fails and check
that the verification programs reject the result.  (A small change that keeps every
condition true is still a valid certificate and is accepted.)

Usage:  python test_rejection.py [interaction] [single] [continuous]
With no argument all three groups are run.
"""
import copy, json, os, subprocess, sys, tempfile, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, 'certificates')


def load(name):
    with open(os.path.join(CERT, name)) as f:
        return json.load(f)


def bump(s, amount):
    return str(Fraction(s) + Fraction(amount))


def cases_interaction():
    base = load('star_interaction.json')

    def shares_sum(C):                  # one share changed: the row no longer sums to 3
        row = C['quadruples'][20]['shares']
        i = next(k for k in range(3) if Fraction(row[k]) != 0)
        row[i] = bump(row[i], '1/1000000')

    def shares_positivity(C):           # row sum kept, but the matrices lose positivity
        row = C['quadruples'][20]['shares']
        i, j = [k for k in range(3) if Fraction(row[k]) != 0][:2]
        row[i], row[j] = bump(row[i], '5'), bump(row[j], '-5')

    def parameter(C):
        C['params']['eSS'] = bump(C['params']['eSS'], '1/2')

    def diagonal(C):
        C['diag'][0]['value'] = bump(C['diag'][0]['value'], '1')

    for label, change in (('one share', shares_sum), ('two shares, same sum', shares_positivity),
                          ('the parameter e_SS', parameter), ('one diagonal correction', diagonal)):
        C = copy.deepcopy(base)
        change(C)
        yield 'interaction: ' + label, 'verify_star_interaction.py', [C]


def cases_single():
    a, b = load('single_star_t_4_141.json'), load('single_star_t_5_141.json')
    C = copy.deepcopy(b)
    g = C['blocks'][0]['gram']
    g[1][1] = bump(g[1][1], '1/1000000')
    yield 'single star: one diagonal entry', 'verify_single_star.py', [a, C]
    C = copy.deepcopy(a)
    g = C['blocks'][3]['gram']
    g[0][0] = bump(g[0][0], '-1')
    yield 'single star: sign of a block', 'verify_single_star.py', [C, b]


def cases_continuous():
    base = load('continuous_t_4_141.json')
    n = base['deg_off'] + 1
    m = base['deg_g'] + 1
    for label, index, amount in (('one coefficient of h_A', 0, '1/1000000'),
                                 ('one coefficient of g11', 3 * n + 2, '1/10'),
                                 ('the constant b1', 3 * n + 3 * m + 2, '1/1000')):
        C = copy.deepcopy(base)
        C['y'][index][0] = bump(C['y'][index][0], amount)
        yield 'continuous: ' + label, 'verify_continuous.py', [C]


GROUPS = {'interaction': cases_interaction, 'single': cases_single, 'continuous': cases_continuous}


def main():
    ok = True
    for group in sys.argv[1:] or list(GROUPS):
        for label, program, certificates in GROUPS[group]():
            with tempfile.TemporaryDirectory() as tmp:
                paths = []
                for k, C in enumerate(certificates):
                    paths.append(os.path.join(tmp, 'certificate%d.json' % k))
                    with open(paths[-1], 'w') as f:
                        json.dump(C, f)
                start = time.time()
                run = subprocess.run([sys.executable, '-B', os.path.join(HERE, program)] + paths,
                                     capture_output=True, text=True)
                seconds = time.time() - start
            rejected = run.returncode != 0 and 'REJECTED' in run.stderr
            ok = ok and rejected
            reason = run.stderr.strip().split('\n')[-1][:90] if run.stderr.strip() else ''
            print('%-42s %6.1f s  %s  %s' % (label, seconds, 'rejected' if rejected else 'NOT REJECTED', reason))
    print('ALL TAMPERED CERTIFICATES REJECTED' if ok else 'TEST FAILED')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
