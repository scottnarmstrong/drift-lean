# The main theorems in Lean

The statements below are copied from [IsotropicDrift/Frozen](../IsotropicDrift/Frozen), where each theorem is
in its own file. The definitions they use are in [IsotropicDrift/Frozen/Defs](../IsotropicDrift/Frozen/Defs),
one per file. The Sobolev spaces `PDE.W1pFunction`, `PDE.H1Function` and `PDE.H10Function` are those of
[EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean). The differences from the
printed statements are listed in [deviations.md](deviations.md).

- [Theorem A](#theorem-a)
- [Theorem A with the explicit exponent](#theorem-a-with-the-explicit-exponent)
- [Theorem B](#theorem-b)

## The assumptions

The environment is a random coefficient field `a` and a sequence of random fields `bs 0, bs 1, …` on a
probability space `(Ω, P)`.

| Paper | Lean | In words |
|---|---|---|
| random fields | [`IsRandomEnvironment`](../IsotropicDrift/Frozen/Defs/IsRandomEnvironment.lean) | `a` and every `bs m` are jointly measurable in the realization and the point |
| (A1) | [`Stationarity`](../IsotropicDrift/Frozen/Defs/Stationarity.lean) | the joint law of $(\mathbf a,\mathbf b_0,\mathbf b_1,\dots)$ is invariant under integer translations |
| (A2) | [`Ellipticity`](../IsotropicDrift/Frozen/Defs/Ellipticity.lean) | $\mathbf a$ is uniformly elliptic with constants $\lambda$ and $\Lambda$; the theorems assume $\Lambda\le(1+\eta)\lambda$ |
| (A3) | [`ScaleDecomposition`](../IsotropicDrift/Frozen/Defs/ScaleDecomposition.lean) | the fields up to scale $3^m$ are independent on sets at distance more than $3^m$, and $\mathbf b_m-\mathbf b_{m-1}$ has size $\eta\lambda3^{-\alpha m}$, with exponential tails |
| (A4) | [`SignedPermutationSymmetry`](../IsotropicDrift/Frozen/Defs/SignedPermutationSymmetry.lean) | the law is invariant under the symmetries of the hypercube |
| $\mathbf b=\lim\mathbf b_m$ | [`IsDriftLimit`](../IsotropicDrift/Frozen/Defs/IsDriftLimit.lean) | almost surely, $\mathbf b_m\to\mathbf b$ in $L^{2d}_{\mathrm{loc}}$ |

The limit exists and is unique, by the theorem
[`exists_driftLimit`](../IsotropicDrift/Frozen/ExistsDriftLimit.lean).

## Theorem A

[IsotropicDrift/Frozen/TheoremA.lean](../IsotropicDrift/Frozen/TheoremA.lean)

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

In words:

- `η₀`, `c` and `C₀` depend only on $d$ and $\alpha$, and `γ p s` and `C p s` also on $p$ and $s$.
- `ahom` is the effective diffusivity $\bar{\mathbf a}$, and `Xbd` and `X` are the two random minimal scales, with
  their tail bounds.
- [`triadicCube`](../IsotropicDrift/Frozen/Defs/TriadicCube.lean) `d m` is the cube of side $3^m$ centered at the origin. [`HasBoundaryValues`](../IsotropicDrift/Frozen/Defs/HasBoundaryValues.lean) `u g` says that
  $u\in g+H^1_0$, and [`IsWeakSolution`](../IsotropicDrift/Frozen/Defs/IsWeakSolution.lean) `U a b f u` says that $u$ is a weak solution of
  $-\nabla\cdot\mathbf a\nabla u+\mathbf b\cdot\nabla u=f$ in $U$.
- [`UniquelySolvable`](../IsotropicDrift/Frozen/Defs/UniquelySolvable.lean): both Dirichlet problems have a solution, and it is unique.
- The last two clauses are the estimates (i), for $f=0$, and (ii). [`avgLpNorm`](../IsotropicDrift/Frozen/Defs/AvgLpNorm.lean) is the volume-normalized
  $L^p$ norm and [`holderSeminorm`](../IsotropicDrift/Frozen/Defs/HolderSeminorm.lean) the Hölder seminorm.

## Theorem A with the explicit exponent

[IsotropicDrift/Frozen/TheoremAExplicit.lean](../IsotropicDrift/Frozen/TheoremAExplicit.lean)

This is Theorem A with the two remarks which follow it in the paper: the exponent is
$\gamma=\min\lbrace s\tau^2/8,\ \tau(1-d/p)/(128d)\rbrace$, and the source may be in $H^1$, with
$\nabla f$ in $L^2$ in place of the seminorm.

```lean
theorem quantitative_dirichlet_homogenization_explicit (d : ℕ) (hd : 3 ≤ d) :
    ∃ K : DimensionalConstants d,
    ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∃ η₀ c C₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c ∧
    ∃ C : ℝ → ℝ → ℝ,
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
      ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
        (∀ f : PDE.Vec d → ℝ,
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
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                    (fun x => PDE.vecEuclideanNorm (g.grad x))) ∧
            (X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p s * (3 : ℝ) ^
                    (-(min (s * K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) *
                      holderSeminorm (triadicCube d m) s f))) ∧
        ∀ f : PDE.H1Function (triadicCube d m),
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u) ∧
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun u) ∧
          ∀ u uhom : PDE.H1Function (triadicCube d m),
            HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u →
            HasBoundaryValues uhom g →
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun uhom →
            X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f.toFun +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ (2 * m)) *
                      avgLpNorm 2 (triadicCube d m)
                        (fun x => PDE.vecEuclideanNorm (f.grad x)))
```

In words:

- `K.tau α` is the exponent $\tau(d,\alpha)$ of the paper. It is defined in
  [`DimensionalConstantsTau`](../IsotropicDrift/Frozen/Defs/DimensionalConstantsTau.lean) from the contraction
  exponent `K.gammaA`, which depends only on $d$.
- The clause after the first two estimates is the one for sources $f\in H^1$.

## Theorem B

[IsotropicDrift/Frozen/TheoremB.lean](../IsotropicDrift/Frozen/TheoremB.lean)

```lean
theorem operator_at_large_scales (d : ℕ) (hd : 3 ≤ d) :
    ∃ K : DimensionalConstants d,
    ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∃ S : ScaleParameters K α,
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ K.c0 ∧
    ∃ C c C₀ : ℝ, 0 < c ∧
    ∀ Lam η : ℝ, 1 ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ 1 + η →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
      ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
    ∃ (σ : ℕ → ℝ) (ρ : ℕ → Ω → PDE.Vec d → ℝ) (Dρ : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (h : ℕ → Ω → PDE.Vec d → PDE.Mat d) (Dh : ℕ → Ω → Fin d → Fin d → PDE.Vec d → PDE.Vec d)
      (H : ℕ → Ω → Set (Label d)),
      -- the stage data: ranges, regularity, measurability, covariance, admissibility
      (∀ n : ℕ, 1 / 2 ≤ σ n ∧ σ n ≤ 2 ∧
        Measurable (Function.uncurry (ρ n)) ∧ Measurable (Function.uncurry (h n)) ∧
        IsCovariantField a bs (ρ n) ∧ IsCovariantField a bs (h n) ∧
        IsCovariantHierarchy a bs (H n) ∧
        ∀ ω, Continuous (ρ n ω) ∧ (∀ x, 0 < ρ n ω x) ∧
          IsW1pLocWithGrad (2 * d : ℕ) (ρ n ω) (Dρ n ω) ∧
          (∀ x, (h n ω x).transpose = -h n ω x) ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => h n ω x i j) (Dh n ω i j)) ∧
          IsAdmissibleHierarchy S n (H n ω)) ∧
      -- (i)
      (∀ n : ℕ, densityMoment P (ρ n) (K.upsilon α) ≤ ENNReal.ofReal (4 * 2 ^ K.upsilon α) ∧
        |(∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ n ω x)) ∂P).toReal - ρbar| +
            |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
      -- (ii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
        ∃ centers : Finset (PDE.Vec d), (centers.card : ℝ) ≤ C * (m : ℝ) ^ 2 ∧
          StructureBounds S C (a ω) (b ω) (S.stage m) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m
            (⋃ x ∈ centers,
              eBall x (4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m)))) ∧
      -- (iii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
        StructureBounds S C (a ω) (b ω) (S.stage m) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m ∅ ∧
          ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
              negNorm (triadicCube d m) (fun x => ρ (S.stage m) ω x - ρbar) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4))) ∧
          avgLpNorm 2 (triadicCube d m) (ρ (S.stage m) ω) ≤ 3) ∧
      -- (iv)
      ∃ (ρinv : Ω → PDE.Vec d → ℝ) (Dρinv : Ω → PDE.Vec d → PDE.Vec d),
        Measurable (Function.uncurry ρinv) ∧ IsCovariantField a bs ρinv ∧
        IsJointlyStationary P a bs
          (Sum.elim (fun n : ℕ => ρ n)
            (Sum.elim (fun (q : ℕ × Fin d × Fin d) ω x => h q.1 ω x q.2.1 q.2.2)
              (fun _ : Unit => ρinv))) ∧
        (∀ᵐ ω ∂P,
          TendstoLocallyUniformly (fun n => ρ n ω) (fun x => ρbar * ρinv ω x) atTop ∧
          Continuous (ρinv ω) ∧ (∀ x, 0 < ρinv ω x) ∧
          IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) (Dρinv ω) ∧
          ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
            Integrable (fun x => PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x)) ∧
            ∫ x, PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x) = 0) ∧
        ∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρinv ω x)) ∂P = 1 ∧
        densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α)
```

In words:

- `σ n`, `ρ n`, `h n` and `H n` are the reference scalar, the density, the skew-symmetric field and the family of
  holes of stage $n$, and `Dρ` and `Dh` are the weak gradients. `S.r n` is the length scale $r_n$ of stage $n$, and
  `S.stage m` is the stage $n(m)$ used at the scale $3^m$.
- The first clause gives their ranges, regularity and measurability. [`IsCovariantField`](../IsotropicDrift/Frozen/Defs/IsCovariantField.lean) and
  [`IsCovariantHierarchy`](../IsotropicDrift/Frozen/Defs/IsCovariantHierarchy.lean) say that they move with the environment under integer translations.
- Clause (i) bounds the moments of the density, through [`densityMoment`](../IsotropicDrift/Frozen/Defs/DensityMoment.lean), and gives the rates at which its mean
  and the reference scalar converge.
- Clauses (ii) and (iii) are the bounds on the operator above the two minimal scales. [`StructureBounds`](../IsotropicDrift/Frozen/Defs/StructureBounds.lean)
  collects the four bounds of (ii): on the coefficient field off the holes, on the density, on the coarse-grained
  matrices and on the remaining drift. In (ii) they hold off at most $Cm^2$ exceptional balls, and in (iii)
  everywhere. [`negNorm`](../IsotropicDrift/Frozen/Defs/NegNorm.lean) is the dual norm $\underline W^{-1,\infty}$.
- Clause (iv) is the convergence of the densities to the invariant density `ρinv`, which is positive, has mean one
  and solves the adjoint equation $\nabla\cdot(\mathbf a^t\nabla\rho+\rho\mathbf b)=0$.
