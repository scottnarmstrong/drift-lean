# Quantitative homogenization of a diffusion in a small isotropic drift, in Lean

[![Build and verify](https://github.com/scottnarmstrong/drift-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/drift-lean/actions/workflows/build.yml)
[![Comparators](https://github.com/scottnarmstrong/drift-lean/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/drift-lean/actions/workflows/comparators.yml)

**Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi and Amélie Loher**

A complete Lean 4 and Mathlib formalization of

> S. Armstrong, A. Bou-Rabee, B. Fehrman, T. Kuusi and A. Loher, *Quantitative homogenization of a diffusion in a
> small isotropic drift in dimensions larger than two*, 2026 ([PDF](doc/paper.pdf)).

A particle in $\mathbb R^d$, $d\ge3$, diffuses in a random environment which does not change in time. Its generator is

$$\nabla\cdot\mathbf a\nabla-\mathbf b\cdot\nabla,$$

where $\mathbf a$ is a stationary random coefficient field close to a multiple of the identity, and $\mathbf b$ is a
small stationary random drift, isotropic in law, which may have long-range dependence. The drift need be neither
divergence free nor a gradient, so the invariant measure of the diffusion is not known in advance, and in rare regions
the drift traps the particle. The paper proves that at large scales the particle still behaves like a Brownian motion,
and gives a rate. This repository proves its theorems in Lean:

- **Theorem A** (`quantitative_dirichlet_homogenization`). Above a random minimal scale, the solution of
  $-\nabla\cdot\mathbf a\nabla u+\mathbf b\cdot\nabla u=f$ in a cube of side $3^m$ is close to the solution of
  $-\bar{\mathbf a}\Delta\bar u=f$ with the same boundary data, where $\bar{\mathbf a}$ is a positive constant. The
  relative error is at most $C3^{-\gamma m}$. The probability that the minimal scale exceeds $R$ is at most
  $C\exp(-c(\log R)^2)$ if $f=0$, and at most $CR^{-10^4d}$ in general.
- **Theorem B** (`operator_at_large_scales`). At each large scale the equation, multiplied by a suitable positive
  density, is in divergence form up to a small remaining drift. These densities converge to an invariant density, a
  positive solution of the adjoint equation $\nabla\cdot(\mathbf a^t\nabla\rho+\rho\mathbf b)=0$.

The theorems assume only the hypotheses (A1)–(A4) of the paper. Every result which the proof takes from the literature
is proved, here or in the libraries on which this one builds. The library contains no `sorry` and uses only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). It has about 460,000 lines of code in 3,600 files.

## Main results

| Result | Lean theorem |
|---|---|
| Theorem A: homogenization of the Dirichlet problem | [`quantitative_dirichlet_homogenization`](IsotropicDrift/Frozen/TheoremA.lean) |
| Theorem A with the explicit exponent (1.9), and for sources in $H^1$ | [`quantitative_dirichlet_homogenization_explicit`](IsotropicDrift/Frozen/TheoremAExplicit.lean) |
| Theorem B: the operator at large scales and the invariant density | [`operator_at_large_scales`](IsotropicDrift/Frozen/TheoremB.lean) |
| Theorem 3.2: the induction on scales | [`induction`](IsotropicDrift/Proofs/Final/Induction.lean) |
| Theorem 4.1: contraction for the coefficient field | [`contraction`](IsotropicDrift/Proofs/Contraction/Contraction.lean) |
| Theorem 4.7: Harnack inequality in perforated domains | [`harnack`](IsotropicDrift/Proofs/CloseExtension/Harnack.lean) |
| Theorem 4.10: Dirichlet comparison at a finite stage | [`dirichlet_comparison`](IsotropicDrift/Proofs/Dirichlet/Main.lean) |
| Theorem 8.11: gradient estimates off the holes | [`t_gradient`](IsotropicDrift/Proofs/CloseHarmonic/Gradient.lean) |
| Theorem 11.4: signed means of a forced solution | [`t_constitutive`](IsotropicDrift/Proofs/Constitutive/Theorem.lean) |

The documentation has three parts:

- **[The main theorems in Lean](doc/statements.md)**: the formal statements of Theorems A and B, with an explanation
  in words.
- **[Correspondence with the paper](doc/correspondence.md)**: the Lean counterpart of each theorem and proposition of
  Part I, and of the statements of Part II which have one.
- **[Differences from the paper](doc/deviations.md)**: each place where a formal statement departs from the printed
  one.

## What is formalized

The whole proof is formalized, along the lines of the paper:

- **The induction on scales** (Sections 3–5). The density is built one scale at a time, together with the family of
  holes left by the regions where the drift was too strong.
- **Analysis around the holes** (Sections 7–9): the geometry of the holes, solution operators and gradient estimates
  in perforated domains, and the Harnack inequality.
- **One step of the construction** (Sections 10–13): contraction of the coarse-grained matrices, the update of the
  density, the effect of a change of density, and the repair of the traps.
- **Probability** (Section 14): the probability of the good events, and the moments of the density.
- **The conclusion** (Section 15): the minimal scales, Theorem B and the comparison which gives Theorem A.

The analysis and probability which the proof uses and Mathlib does not have are in
[`IsotropicDrift/Foundations`](IsotropicDrift/Foundations). They include Newton and Riesz potentials, the Bogovskii and
de Rham operators, Sobolev extension, good-λ and Harnack estimates, and the theory of coarse-grained matrices.

The formalization was carried out on an earlier version of the paper, with the same main theorems and the same proof.
The included version divides the proofs of Part II differently into lemmas, so these lemmas do not all have a formal
counterpart of their own.

## Timeline

![Lines of Lean code over time](doc/loc-growth.svg)

Lines of Lean code, without comments, blank lines and dependencies, on 30 November and 1 December 2026 (UTC). The
library grew to about 459,000 lines in 11 hours. The jump in the first hour is about 54,000 lines of background
analysis carried over from an earlier project.

## Verification

Besides the build, three checks can be repeated:

- **Sources.** `scripts/check-sources.py` checks that the code contains no `sorry`, no custom axiom and no option
  which bypasses the kernel.
- **Axioms.** `scripts/check-axioms.py` checks that each theorem of the table depends only on the three standard
  axioms.
- **Comparator.** [`Comparator`](Comparator) restates Theorem A, its explicit form and Theorem B, each in one file
  (`Challenge.lean`) which imports only Mathlib and contains every definition it needs. Its one `sorry`, in place of
  the proof, is intentional. `Solution.lean` proves the same statement from the library. Lean's comparator checks that
  the two statements agree, and replays the proof in Lean's kernel and in two independent kernels (NanoDa and con-ron).

Lean checks the proofs. That the formal statements express those of the paper was checked by AI agents who read both
texts; it is not a machine check.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain `leanprover/lean4:v4.35.0-rc2` is selected by
`lean-toolchain`. Mathlib, [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) and
[EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) are pinned in `lakefile.lean`.

```bash
git clone https://github.com/scottnarmstrong/drift-lean && cd drift-lean
lake exe cache get                    # Mathlib build artifacts
lake build IsotropicDrift Comparator  # the library and the comparator files
```

Then the checks:

```bash
python3 scripts/check-sources.py
python3 scripts/check-axioms.py
scripts/verify-comparator.sh          # needs bubblewrap and about 10 GB of memory
```

On a 20-core machine, with the dependencies already built, the build takes less than an hour and the comparators take
about 45 minutes. Allow several hours on a laptop.

## Repository layout

- [`IsotropicDrift/Frozen/`](IsotropicDrift/Frozen): the statements of the main theorems, and the definitions they use
  (`Defs/`), one per file. They were fixed before the proofs were written.
- [`IsotropicDrift/Provider/`](IsotropicDrift/Provider): the proofs of the main theorems, assembled from the results
  below.
- [`IsotropicDrift/Construction/`](IsotropicDrift/Construction): the definitions of the multiscale construction.
- [`IsotropicDrift/Proofs/`](IsotropicDrift/Proofs): the propositions and lemmas of the paper.
- [`IsotropicDrift/Foundations/`](IsotropicDrift/Foundations): the analysis and probability behind them.
- [`Comparator/`](Comparator): the comparator challenges and their solutions.
- [`doc/`](doc): the paper and the documentation.

## Authors and AI use

The formalization is by the authors of the paper: **Scott Armstrong**, **Ahmed Bou-Rabee**, **Benjamin Fehrman**,
**Tuomo Kuusi** and **Amélie Loher**. The Lean code was written by AI agents (Claude Opus 5.5, Claude Sonnet 5.5 and
GPT-6.2 Sol); some background files come from an earlier project, to which other models contributed. Section 1.6 of the
paper describes the use of AI in the paper itself, and [`formalization.yaml`](formalization.yaml) gives more details on
the formalization.

To cite this formalization, use [`CITATION.cff`](CITATION.cff).

## License

The Lean development is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE). Some files adapt code from
CoarseGraining, EllipticRegularityLean and [SuperdiffusionCLT](https://github.com/scottnarmstrong/SuperdiffusionCLT),
which have the same license. The [paper](doc/paper.pdf) is © its authors, who license it under the
[Creative Commons Attribution 4.0 International License](doc/LICENSE-paper.txt) (CC BY 4.0).
