# Quantitative homogenization of a diffusion in a small isotropic drift, formalized in Lean 4

[![Build](https://github.com/scottnarmstrong/drift-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/drift-lean/actions/workflows/build.yml)
[![Comparators](https://github.com/scottnarmstrong/drift-lean/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/scottnarmstrong/drift-lean/actions/workflows/comparators.yml)

A complete, machine-checked proof of the theorems of

> S. Armstrong, A. Bou-Rabee, B. Fehrman, T. Kuusi and A. Loher, *Quantitative homogenization of a
> diffusion in a small isotropic drift in dimensions larger than two*, 2026
> ([doc/paper.pdf](doc/paper.pdf)).

The paper studies the equation

```math
-\nabla\cdot\mathbf a\nabla u+\mathbf b\cdot\nabla u=f
```

in $\mathbb R^d$, $d\ge3$, where $\mathbf a$ is a stationary random coefficient field close to a multiple
of the identity and $\mathbf b$ is a small stationary random drift, isotropic in law, which may have
long-range dependence. The drift need be neither divergence free nor a gradient, so the invariant
measure of the diffusion is not known in advance.

- **Theorem A** is quantitative homogenization of the Dirichlet problem. Above a random minimal scale
  with explicit tails, the solution in a cube of side $3^m$ is close to the solution for a constant
  multiple of the Laplacian, with a relative error $C3^{-\gamma m}$.
- **Theorem B** describes the operator at each large scale. Multiplied by a density, it is in
  divergence form up to a small remaining drift. The densities converge to an invariant density, a
  positive solution of the adjoint equation.

The library contains no `sorry` and uses no axioms beyond Lean's standard three (`propext`,
`Classical.choice`, `Quot.sound`).

## The main results

| Paper | Lean declaration | File |
|---|---|---|
| Theorem A | `IsotropicDrift.quantitative_dirichlet_homogenization` | [TheoremA.lean](IsotropicDrift/Frozen/TheoremA.lean) |
| Remarks after Theorem A: the exponent (1.9), sources in $H^1$ | `IsotropicDrift.quantitative_dirichlet_homogenization_explicit` | [TheoremAExplicit.lean](IsotropicDrift/Frozen/TheoremAExplicit.lean) |
| Theorem B | `IsotropicDrift.operator_at_large_scales` | [TheoremB.lean](IsotropicDrift/Frozen/TheoremB.lean) |

Three more theorems justify the objects in these statements:
[`exists_driftLimit`](IsotropicDrift/Frozen/ExistsDriftLimit.lean) (the series which defines
$\mathbf b$ converges),
[`existsUnique_isCoarseGrainedMatrix`](IsotropicDrift/Frozen/ExistsUniqueCoarseGrainedMatrix.lean) and
[`coarseGrainedMatrix_spec`](IsotropicDrift/Frozen/CoarseGrainedMatrixSpec.lean) (the coarse-grained
matrix is well defined).

The other theorems of the paper (3.2, 4.1, 4.7, 4.10, 8.11 and 11.4) and every proposition of Part I
are also formal statements. The [correspondence table](doc/correspondence.md) lists them, together with
the statements of Part II which have a formal counterpart.

### Theorem A in Lean

```lean
theorem quantitative_dirichlet_homogenization (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα : 1 < α)
    (hαd : α ≤ d / 2) :
    ∃ η₀ c C₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c ∧
    ∃ γ C : ℝ → ℝ → ℝ,
      (∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 → 0 < γ p s) ∧
    ∀ lam Lam η : ℝ, 0 < lam → lam ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ (1 + η) * lam →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P lam Lam a →
      ScaleDecomposition P lam η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ahom : ℝ, lam / 4 ≤ ahom ∧ ahom ≤ 4 * Lam ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      ∀ (g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p)) (f : PDE.Vec d → ℝ),
        holderSeminorm (closure (triadicCube d m)) s f < ⊤ →
        UniquelySolvable (fun u => HasBoundaryValues u g ∧
          IsWeakSolution (triadicCube d m) (a ω) (b ω) f u) ∧
        UniquelySolvable (fun u => HasBoundaryValues u g ∧
          IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f u) ∧
        ∀ u uhom : PDE.H1Function (triadicCube d m),
          HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f u →
          HasBoundaryValues uhom g →
          IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f uhom →
          (Xbd ω ≤ 3 ^ m → (∀ x ∈ closure (triadicCube d m), f x = 0) →
            ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
              ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(γ p s * m))) *
                avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                  (fun x => PDE.vecEuclideanNorm (g.grad x))) ∧
          (X ω ≤ 3 ^ m →
            ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
              ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(γ p s * m))) *
                (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                    (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                  ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f +
                  ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) *
                    holderSeminorm (triadicCube d m) s f))
```

The assumptions (A1)–(A4) of the paper are the definitions
[`Stationarity`](IsotropicDrift/Frozen/Defs/Stationarity.lean),
[`Ellipticity`](IsotropicDrift/Frozen/Defs/Ellipticity.lean),
[`ScaleDecomposition`](IsotropicDrift/Frozen/Defs/ScaleDecomposition.lean) and
[`SignedPermutationSymmetry`](IsotropicDrift/Frozen/Defs/SignedPermutationSymmetry.lean), and
[`IsDriftLimit`](IsotropicDrift/Frozen/Defs/IsDriftLimit.lean) says that $\mathbf b$ is the limit of the
$\mathbf b_m$. Every definition used in the statements of the main results is in
[IsotropicDrift/Frozen/Defs](IsotropicDrift/Frozen/Defs), in the dependencies (the Sobolev spaces are those of EllipticRegularityLean) or in Mathlib.

## Relation to the paper

The formalization was carried out on an earlier version of the paper, with the same main theorems and
the same proof. The included version was rewritten afterwards, and divides the proofs of Part II
differently into lemmas. So the lemmas of Part II do not all have a formal counterpart of their own.
Comments in the code cite the paper by section and by the LaTeX labels of its statements; the
correspondence table gives the number of each label. Some comments cite a section or a label of an earlier
version, which is not included here.

[doc/deviations.md](doc/deviations.md) lists where the formal statements differ from the printed ones.

## How long it took

![Lines of Lean code over time](doc/loc-growth.svg)

The graph shows the number of lines of Lean code in the library, without comments and blank lines, after each
change, from 30 November to 1 December 2026 (times are UTC). The library grew to about 459,000 lines in 11
hours, and only a few lines changed in the 10 hours after that. The jump in the first hour is about 54,000
lines of background analysis which were carried over from an earlier project. The dependencies are not counted.

## Building

The toolchain is `leanprover/lean4:v4.35.0-rc2`. The dependencies are pinned in
[lakefile.lean](lakefile.lean) and [lake-manifest.json](lake-manifest.json):
[Mathlib](https://github.com/leanprover-community/mathlib4),
[CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) and
[EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean).

```bash
git clone https://github.com/scottnarmstrong/drift-lean
cd drift-lean
lake exe cache get   # compiled Mathlib
lake build IsotropicDrift Comparator
python3 scripts/check-sources.py   # no sorry, admit, axiom or heartbeat override
python3 scripts/check-axioms.py    # axioms of the main results
```

The library has about 3,600 files and 460,000 lines of code. With the dependencies already built, it compiled
in less than an hour on a 20-core machine. Allow several hours on a laptop; a build can be interrupted and
resumed.

## Comparator challenges

[Comparator](Comparator) restates each of the three main results in one self-contained file
(`Challenge.lean`) which imports only Mathlib and ends with the theorem and one intentional `sorry`. The
file `Solution.lean` proves the same theorem from the library. Lean's comparator checks that the two
statements agree, with all the definitions they use, that the proof uses only the three standard axioms,
and that Lean's kernel and the independent kernels of the toolchain accept it:

```bash
./scripts/verify-comparator.sh       # all three, or one of: A, AEXP, B
```

This needs [bubblewrap](https://github.com/containers/bubblewrap) and about 10 GB of memory. All three together
took about 45 minutes on the same 20-core machine.

## Layout

| Directory | Contents |
|---|---|
| [IsotropicDrift/Frozen](IsotropicDrift/Frozen) | statements of the main results and their definitions |
| [IsotropicDrift/Provider](IsotropicDrift/Provider) | their proofs, assembled from the rest of the library |
| [IsotropicDrift/Construction](IsotropicDrift/Construction) | definitions of the multiscale construction |
| [IsotropicDrift/Proofs](IsotropicDrift/Proofs) | the propositions and lemmas of the paper |
| [IsotropicDrift/Foundations](IsotropicDrift/Foundations) | analysis and probability not in Mathlib |
| [Comparator](Comparator) | Mathlib-only restatements of the main results |
| [doc](doc) | the paper, the correspondence table and the list of deviations |

## Use of artificial intelligence

The Lean code was written by AI agents (Claude Opus 5.5, Claude Sonnet 5.5 and GPT-6.2 Sol, with some
background files from an earlier project to which other models contributed). The correspondence table
and the comparison of the formal statements with the paper were also made by AI agents: they are a
reading of two texts and not a machine check. Section 1.6 of the paper describes the use of AI in the
paper itself.

## License

The code is released under the [Apache License 2.0](LICENSE). Some files adapt code from
[CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining),
[EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) and
[SuperdiffusionCLT](https://github.com/scottnarmstrong/SuperdiffusionCLT), which have the same license.
The paper, [doc/paper.pdf](doc/paper.pdf),
is © its authors and is not covered by this license. To cite the formalization, see
[CITATION.cff](CITATION.cff).
