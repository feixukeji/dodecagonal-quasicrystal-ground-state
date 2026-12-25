"""Run all verification programs and compare their output with reference_output/.

Usage:  python replay.py
The floating-point sanity check (check_continuous_formula.py) is not part of any proof and
is not run here.
"""
import os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
STEPS = ['verify_star_interaction', 'verify_single_star', 'verify_constants',
         'verify_continuous', 'verify_finite_penalty']


def main():
    ok = True
    for name in STEPS:
        start = time.time()
        run = subprocess.run([sys.executable, '-B', os.path.join(HERE, name + '.py')],
                             capture_output=True, text=True)
        seconds = time.time() - start
        with open(os.path.join(HERE, 'reference_output', name + '.log')) as f:
            expected = f.read()
        status = 'ok'
        if run.returncode != 0:
            status = 'FAILED (exit code %d)' % run.returncode
        elif run.stdout != expected:
            status = 'output differs from reference'
        ok = ok and status == 'ok'
        print('%-28s %6.1f s  %s' % (name, seconds, status))
        if status != 'ok':
            print(run.stdout)
            print(run.stderr)
    print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
