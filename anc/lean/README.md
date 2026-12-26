# Dodecagonal quasicrystals are exact ground states: Lean 4 formalization

This directory contains a formalization in Lean 4 with Mathlib of the paper

> Xulei Sun and Ruiyang Hu, *Dodecagonal quasicrystals are exact ground states of a two-wavelength Landau theory* ([main.pdf](../../main.pdf)).

Every numbered theorem, proposition, lemma, corollary and remark of the paper has a Lean counterpart; the table below lists them.
In a few places the formal statement differs from the printed one. These places are listed under [Differences from the paper](#differences-from-the-paper).

There is no `sorry`, no added axiom and no `native_decide`. The certificates are checked by the Lean kernel (`decide +kernel`), not by the Python programs in [`anc/`](..).

## Building

Lean 4.37.0 and Mathlib v4.37.0 are pinned in `lean-toolchain` and `lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed:

```sh
cd anc/lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`import Dodecagonal` loads the whole library (169 modules). `Audit.lean` prints the axioms behind the theorems listed under [Coverage](#coverage); its output is in `axioms.txt`. With the prebuilt Mathlib cache the build took 20 minutes on three cores.

## The main definitions

The plane is `ℂ`. All names are in the namespace `Dodecagonal`.

| Paper | Lean | File |
| --- | --- | --- |
| stationary field `φ` with `𝔼φ⁴ < ∞` | a function `f : Ω → ℝ` with `MemLp f 4 P` on a probability space `(Ω, P)` with a measurable, measure preserving action of `ℂ`; the sample at `ω` is `x ↦ f (x +ᵥ ω)` | (Mathlib) |
| ergodic field | `ErgodicVAdd ℂ Ω P` | (Mathlib) |
| spectral measure | `IsSpectral P f μ`; it exists and is unique | `Fields` |
| `Lφ = 0` | `SharpField P f`: the spectral measure is carried by the two circles | `Fields` |
| `(Δ+1)φ = 0` | `CircleField P f` | `OneField` |
| `E_r(φ)` | `energyF P r f` | `Fields` |
| `𝔼(Lφ)²` | `elast P f`, in `[0,∞]` | `Finite` |
| `E_{r,C}(φ)` | `energyC P r C f`, equal to `+∞` if `𝔼(Lφ)² = ∞` | `Finite` |
| `min E_{r,C}` | `Emin r C`; `Emin_le` says that it bounds the energy of every stationary field from below | `Exist` |
| `D`, stars | `Dc : Fin 24 → ℂ` | `Basic`, `Star` |
| `Ψ_{θ,λ}` | `Psi w l`, with `w = e^{iθ}` and `l` a homomorphism from the lattice to `ℝ/2πℤ` | `QC` |
| quasicrystal of amplitude `t`, fixed `θ`, uniform `λ` | `IsQCField P t f`; the model is `qcField t w` | `QCEq`, `QC` |
| `r = 12t - 282t²`, `e(r) = t³(96 - 3384t)`, `t(r)` | `rOf t`, `eOf t`, `tOf r` | `Star`, `Main` |

## Coverage

| Paper | Lean | File |
| --- | --- | --- |
| **Theorem 1.1** (a), (b), (c) | `theorem_1_1_a`, `theorem_1_1_b`, `theorem_1_1_c` (all fields), `theorem_1_1_a_ergodic`, `theorem_1_1_b_ergodic`, `theorem_1_1_existence` | `Main` |
| **Theorem 1.2**, minimum is attained | `exists_ground_state` | `Exist` |
| (a) periodic fields | `theorem_1_2_a`, `theorem_1_2_a_periodic` | `Periodic`, `LP` |
| (b) limit `C → ∞` | `theorem_1_2_b_energy`, `theorem_1_2_b` | `Exist` |
| (c) energy to order `1/C` | `theorem_1_2_c_upper`, `theorem_1_2_c_lower`, `e1_pos` | `Upper`, `BoundedThm` |
| (d) transition | `theorem_1_2_d`, `theorem_1_2_d_above`, `theorem_1_2_d_jump`, `a1_approx` | `Transition` |
| **Corollary 1.3** | `corollary_1_3_periodic`, `corollary_1_3_limit` | `LP` |
| **Theorem 1.4**, the five rows | `theorem_1_4_zero`, `theorem_1_4_fifteenth`, `theorem_1_4_hexagons`, `theorem_1_4_coexistence`, `theorem_1_4_stripes`; attained: `theorem_1_4_hex_attained`, `theorem_1_4_stripe_attained` | `OneMain` |
| **Lemma 2.1** | `lemma_2_1` | `Numbered` |
| **Lemma 3.1** | `lemma_3_1` | `Tau9` |
| **Lemma 3.2** (a), (b), (c) | `lemma_3_2_a`, `lemma_3_2_b`, `lemma_3_2_c` | `Tau9` |
| **Theorem 4.1** | `theorem_4_1`; for trigonometric polynomials `between_stars` | `Tau9`, `Between` |
| **Proposition 4.2** | `proposition_4_2` | `Principle` |
| **Proposition 4.3** | `Kappa.proposition_4_3`, `Kappa.proposition_4_3_upper`, `Kappa.proposition_4_3_ergodic` | `Kappa`, `KappaErg` |
| **Theorem 5.1**, **Corollary 5.2** | `theorem_5_1`, `corollary_5_2` | `Numbered` |
| **Remark 5.3** | `OneStar.remark_5_3`, `OneStar.remark_5_3_kernel` | `Hessian` |
| **Proposition 6.1** | `proposition_6_1` | `Numbered` |
| **Lemma 7.1** | `lemma_7_1` | `Numbered` |
| **Theorem 8.1** | `theorem_8_1`; conditions (I1)-(I4), (P1)-(P4): `P81.cond_t`; consequences `theorem_8_1_c`, `theorem_8_1_lower` | `Theorem81`, `Paper81Good` |
| **Lemma 8.2** | `lemma_8_2`, `lemma_8_2_triples` | `Division` |
| **Lemma 8.3** | `lemma_8_3` | `Extend` |
| **Proposition 9.1** | `theorem_1_2_c_upper` | `Upper` |
| **Lemma 9.2** | `lemma_9_2`, `lemma_9_2_count` | `Numbered` |
| **Proposition 9.3** | `proposition_9_3` | `Numbered` |
| **Theorem 9.4** | `theorem_9_4` | `BoundedSigma` |
| **Theorem 9.5** | `theorem_9_5` | `ModThm` |
| **Lemma 9.6** | `lemma_9_6` | `ModThm` |
| **Theorem 9.7** | `theorem_9_7`, general form `theorem_9_7'` | `Hess3` |

## Differences from the paper

**Statements that are phrased differently**

- *Theorem 1.2 (a), Corollary 1.3.* "Periodic" is formalized in two ways: `theorem_1_2_a` is for ergodic fields with two independent periods, `theorem_1_2_a_periodic` for a periodic function `ψ : ℂ → ℝ` averaged over its translates. The constant is `K = 10¹⁴`. `corollary_1_3_periodic` uses the first form.
- *Theorem 1.2 (b).* Stated with `ε` and `δ`, uniformly in the field, instead of for a family `φ_C`.
- *Theorem 1.2 (d).* The lower bound for `𝔼φ²` holds without the restriction `r ≥ 16/141 - 1/1000`.
- *Theorem 5.1, Corollary 5.2, Proposition 9.3.* The polynomials are written with the sums `M2`, `M3`, `M4` over pairs, triples and quadruples of wave vectors with zero sum.
- *Lemma 7.1.* Proved for every ergodic field with `(Δ+1)φ = 0`, not only for one hexagon.
- *Theorem 8.1.* The bilinear multipliers `J` and `Z_n` are written with derivatives (the binomial expansion of the multiplier), and the functions `x^ρ` are polynomials of degree at most two.
- *Lemma 8.2.* Rotation invariance of `m` is not assumed. The `m_i` are not claimed to be rotation invariant.
- *Lemma 8.3.* Only assumes that `G` is twice continuously differentiable at the point.
- *Theorem 9.4.* The hypothesis `E_{r,C}(φ) ≤ e(r) + 1` is replaced by the weaker `𝔼(Lφ)² < ∞`, and the error term is `(K/C) 𝔼φ²`, which is at most `K M²/C`.
- *Theorem 9.5, Lemma 9.6.* The class `𝒲_M` consists of measurable functions bounded everywhere by `M`; every field that is bounded almost surely agrees almost surely with such a function (`exists_bdd`). The constant of Lemma 9.6 depends on `M` and on a lower bound `t₁ > 4/141` for the amplitude.
- *Universe levels.* `Emin` is an infimum over laws on one fixed path space (`Path`), and `Emin_le` transfers the bound to all probability spaces. The infimum over `𝒲_M` in Theorem 9.5 is over probability spaces in universe 0; its lower bound and the statement on near minimizers hold in every universe. Theorems with constants that are uniform over all fields quantify over the probability spaces of one arbitrary universe.

**Proofs that are different**

- *Theorem 4.1.* The certificate uses other, smaller rational weights than `anc/certificates/star_interaction.json`.
- *Theorem 8.1.* The estimate (b) comes from an algebraic argument in an ideal and not from Lemma 8.2. Lemma 8.2 is proved separately, by an explicit factorization instead of the Morse lemma.
- *Theorem 1.2 (c), (d) and Theorem 9.7.* These use a version of `Σ_t` with a polynomial cut-off (`Cont`, `theorem_9_4_poly`) instead of `χ₀`. `theorem_9_4` is the version with the paper's `Σ_t`, for every admissible `χ₀` and every radial cut-off `χ`.
- *Lemma 9.6.* Proved by an algebraic argument in a quotient ring instead of the pointwise argument with gradients of the phases.

**Not stated separately**

- The sentence after Theorem 1.1 about individual almost periodic functions.
- The remark that `e₁` is increasing on `[4/141, 5/141]`, and the numerical value of `e₁(4/141)`. The Lean proofs use `e1_pos` and `a1_approx` (`|a₁ - 0.0050366| < 10⁻⁷`).
- The programs in `anc` themselves. The facts they verify are proved again in Lean where a theorem needs them.

## Certificate data

| Lean file | Source |
| --- | --- |
| `OneStarData` | `anc/certificates/single_star_t_4_141.json`, `single_star_t_5_141.json` |
| `CData1`, `CData2` | `anc/certificates/continuous_t_4_141.json`, `continuous_t_22_705.json` |
| `BetweenData` | made for this formalization |

How the numbers were found or converted plays no role in the proofs: Lean checks the inequalities and identities for the numbers in these files.

## Checks

- `lake build` completes for all 169 modules.
- A traversal of all constants of the library finds only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- Each module was checked again in the kernel with `lake env leanchecker <module>`. This needs up to about 6 GB of memory for the largest certificate modules, so run them one at a time.

## License

[Apache License 2.0](../../LICENSE). `OneStarData`, `CData1` and `CData2` are conversions of the files in `anc/certificates/` into Lean, with the rational numbers brought to a common denominator.
