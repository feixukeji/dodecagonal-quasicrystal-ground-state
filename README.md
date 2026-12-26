# Dodecagonal quasicrystals are exact ground states of a two-wavelength Landau theory

Xulei Sun (Yale University) and Ruiyang Hu (Shanghai Jiao Tong University)

**Setting.** The Lifshitz-Petrich free energy of a real field on the plane has two preferred wavenumbers, 1 and q = 2 cos(pi/12). After rescaling it reads E_{r,C}(phi) = mean of [ C (L phi)^2 + r phi^2 - phi^3 + phi^4 ], with L = (Delta + 1)(Delta + q^2). The minimization runs over all stationary fields: periodic, quasiperiodic, almost periodic or random.

**Results.**

- Sharp limit (L phi = 0, Theorem 1.1): for 10/141 <= r < 16/141, that is -128/1269 < eps/alpha^2 <= -80/1269 in the original parameters, the ground states are exactly the dodecagonal quasicrystals. At r = 16/141 they coexist with the uniform state, and for r > 16/141 only the uniform state minimizes.
- Large finite penalty C (Theorem 1.2): no periodic field with periods up to a constant times C^(1/10) is a ground state; ground states approach dodecagonal quasicrystals locally as C grows; the energy and the transition point are estimated to order 1/C.
- One wavelength (Theorem 1.4): the complete phase diagram (uniform, hexagonal, striped).

The paper is [main.pdf](main.pdf) (source [main.tex](main.tex)). Table 1 of the paper records which written proofs use a computer verification. All numbered statements are also proved in Lean 4, see [anc/lean/](anc/lean/README.md).

## Layout

| Path | Contents |
| --- | --- |
| `main.tex`, `main.pdf`, `figures/` | The paper |
| `anc/certificates/` | The certificates (exact rational or Q(sqrt 3) data) |
| `anc/lean/` | The Lean 4 formalization of all numbered statements |
| `anc/verify_*.py`, `anc/sqrt_tower.py` | The verification programs |
| `anc/reference_output/` | Their output |
| `anc/replay.py`, `anc/test_rejection.py` | Run all checks; negative tests |
| `anc/check_continuous_formula.py` | Floating-point sanity check, not part of any proof |
| `anc/generators/` | Semidefinite programming searches that produced the certificates, not part of any proof |

## Verification programs

Python 3 with [`python-flint`](https://pypi.org/project/python-flint/) is all that the written proofs need (reference run: Python 3.11.11, python-flint 0.9.0).

```sh
cd anc
python3 replay.py
```

The reference run on one core of an AMD EPYC 9575F took 13 seconds:

| Program | Paper | Certificate files | Time |
| --- | --- | --- | --- |
| `verify_star_interaction.py` | Theorem 4.1 (inequality between stars), Proposition 4.2 (C1)-(C3) | `star_interaction.json` | 10 s |
| `verify_single_star.py` | Theorem 5.1 | `single_star_t_4_141.json`, `single_star_t_5_141.json` | < 1 s |
| `verify_constants.py` | Section 6 inequality, Proposition 4.3 example, Remark 5.3 | none | < 1 s |
| `verify_continuous.py` | Section 8, conditions (I1)-(I4), (P1)-(P4) | `continuous_t_4_141.json`, `continuous_t_22_705.json` | 1 s |
| `verify_finite_penalty.py` | Lemma 9.2, rank and gap statements of Section 9.6, the coefficient e_1 | none | 1-2 s |

Each program prints `ACCEPTED` on success and exits with a non-zero status, printing `REJECTED`, otherwise. `replay.py` also compares the output with `reference_output/`.

### Negative tests

```sh
python3 test_rejection.py
```

This changes numbers in copies of the certificates so that a condition fails, and checks that each program rejects them (nine cases, about 15 seconds). A change small enough to keep every condition true is still a valid certificate and is accepted.

### Certificate formats

- `star_interaction.json`: the constant kappa, the parameters of the affine formulas, the list of quadruples with the three values of their splittings (the labels are explained in the function `quadruple` of the verifier), and the diagonal corrections.
- `single_star_*.json`: for each of 169 frequencies the list of monomials and a rational Gram matrix. Indices 0-11 are the vectors zeta^j and 12-23 the vectors zeta^j (1 + zeta), where zeta = exp(i pi/6).
- `continuous_*.json`: the value of t, the degrees, and the coefficients as pairs (a, b) meaning a + b sqrt(3), in the order h_A, h_B, h_D, g11, gqq, g1q, beta, gamma, b1, bq (bases as in Section 8.1 of the paper).

### Sanity check and certificate search

`check_continuous_formula.py` needs `numpy` and `mpmath`. It evaluates the formula for Sigma_t as written in the paper on random trigonometric polynomials and compares it with the energy.

The programs in `generators/` need `numpy`, `scipy`, `cvxpy` with the Clarabel solver, `mpmath` and `python-flint` (used here: numpy 2.3.5, scipy 1.17.1, cvxpy 1.9.4, Clarabel 0.11.1, mpmath 1.3.0). Each runs in under two minutes on one core. They find certificates numerically and round them; the output may differ from the files provided in the last digits, and is checked by the same verifiers, for example

```sh
cd anc/generators
python3 generate_continuous.py 4 17 17 continuous.json 30
python3 ../verify_continuous.py continuous.json
```

## Lean

```sh
cd anc/lean
lake exe cache get
lake build
lake env lean Audit.lean
```

This needs the Lean toolchain manager (elan) and network access for the Mathlib cache. With the prebuilt Mathlib cache the build took 20 minutes on three cores. The project has no `sorry` and does not use `native_decide`; its theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The certificates are part of the Lean source and are checked by the kernel, independently of the Python programs. [anc/lean/README.md](anc/lean/README.md) gives the Lean name of every numbered statement and lists the differences from the paper.

## Changes in version 2

- Added the Lean formalization (`anc/lean/`) and Section 10.2 of the paper, which describes it.
- Ruiyang Hu joined as an author. Theorems and written proofs are unchanged.

## License

Copyright 2026 Xulei Sun and Ruiyang Hu.

- The code and data under `anc/` are licensed under the [Apache License 2.0](LICENSE).
- The paper (`main.tex`, `main.pdf`, `figures/`) is licensed under [CC BY 4.0](LICENSE-paper.md).
