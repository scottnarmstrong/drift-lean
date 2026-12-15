/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Comparator challenge: `operator_at_large_scales`

Self-contained statement of a main result of the quantitative Dirichlet homogenization of the
isotropic drift problem.  Every definition used by the statement is written out below, in the order of
dependency; the theorem at the end has the body `sorry`, which is the proof to be supplied.
-/

@[expose] public section

namespace DriftChallenge

section
namespace Homogenization

/-- Real `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- A coordinate permutation with independent sign changes. -/
def IsSignedPermutationMatrix {d : ℕ} (R : Mat d) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), ∃ s : Fin d → ℝ,
    (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, R i j = if i = σ j then s j else 0

end Homogenization
end

section
open scoped BigOperators ENNReal Topology
open Filter MeasureTheory

namespace PDE

/-- The native coordinate model of `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Real `d × d` matrices acting on project vectors. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The Euclidean dot product on native project vectors. -/
def vecDot {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ i, x i * y i

/-- The square of the Euclidean norm on native project vectors. -/
def vecNormSq {d : ℕ} (x : Vec d) : ℝ :=
  vecDot x x

/-- The Euclidean norm on native project vectors. -/
noncomputable def vecEuclideanNorm {d : ℕ} (x : Vec d) : ℝ :=
  Real.sqrt (vecNormSq x)

/-- The `i`th coordinate basis vector in the native ambient space. -/
def basisVec {d : ℕ} (i : Fin d) : Vec d :=
  Pi.single i (1 : ℝ)

/-- Coordinate matrix-vector multiplication on `Mat d` and `Vec d`. -/
def matVecMul {d : ℕ} (A : Mat d) (x : Vec d) : Vec d :=
  fun i => ∑ j, A i j * x j

/-- The symmetric part `(A + Aᵀ) / 2`. -/
noncomputable def symmPart {d : ℕ} (A : Mat d) : Mat d :=
  fun i j => (A i j + A j i) / 2

/-- The skew-symmetric part `(A - Aᵀ) / 2`. -/
noncomputable def skewPart {d : ℕ} (A : Mat d) : Mat d :=
  fun i j => (A i j - A j i) / 2

/-- Lebesgue volume restricted to a native-vector domain. -/
noncomputable abbrev volumeOn {d : ℕ} (U : Set (Vec d)) :=
  MeasureTheory.volume.restrict U

/-- A smooth compactly supported test function whose topological support lies
inside `U`. -/
structure WeakTestFunction {d : ℕ} (U : Set (Vec d)) where
  toFun : Vec d → ℝ
  contDiff : ContDiff ℝ (⊤ : ℕ∞) toFun
  hasCompactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ U

/-- The classical `i`th derivative of a bundled test function. -/
noncomputable def WeakTestFunction.partialDeriv
    {d : ℕ} {U : Set (Vec d)}
    (φ : WeakTestFunction U) (i : Fin d) (x : Vec d) : ℝ :=
  (fderiv ℝ φ.toFun x) (basisVec i)

/-- `gi` is the `i`th weak derivative of `u` on `U`. -/
def HasWeakPartialDerivOn {d : ℕ} (U : Set (Vec d)) (i : Fin d)
    (u gi : Vec d → ℝ) : Prop :=
  ∀ φ : Vec d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    ∫ x in U, u x * (fderiv ℝ φ x) (basisVec i) ∂MeasureTheory.volume =
      -∫ x in U, gi x * φ x ∂MeasureTheory.volume

/-- `Du` is a coordinate weak gradient of `u` on `U`. -/
def HasWeakGradientOn {d : ℕ}
    (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasWeakPartialDerivOn U i u (fun x => Du x i)

/-- Scalar `L^p` membership on a restricted domain. -/
abbrev MemLpOn {d : ℕ}
    (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) : Prop :=
  MeasureTheory.MemLp u p (volumeOn U)

/-- Coordinatewise gradient `L^p` membership. -/
def GradMemLpOn {d : ℕ}
    (U : Set (Vec d)) (p : ℝ≥0∞) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, MemLpOn U p (fun x => Du x i)

/-- A concrete representative and a chosen coordinate weak gradient. -/
structure W1pFunction {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memLp : MemLpOn U p toFun
  gradMemLp : GradMemLpOn U p grad
  hasWeakGradient : HasWeakGradientOn U toFun grad

instance {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} :
    CoeFun (W1pFunction U p) (fun _ => Vec d → ℝ) where
  coe u := u.toFun

/-- Scalar `L²` membership on a restricted domain. -/
abbrev MemL2On {d : ℕ} (U : Set (Vec d)) (u : Vec d → ℝ) : Prop :=
  MemLpOn U (2 : ℝ≥0∞) u

/-- Coordinatewise gradient `L²` membership on a restricted domain. -/
abbrev GradMemL2On {d : ℕ}
    (U : Set (Vec d)) (Du : Vec d → Vec d) : Prop :=
  GradMemLpOn U (2 : ℝ≥0∞) Du

/-- A concrete scalar representative and a chosen coordinate weak gradient in
`L²(U)`. -/
structure H1Function {d : ℕ} (U : Set (Vec d)) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memL2 : MemL2On U toFun
  gradMemL2 : GradMemL2On U grad
  hasWeakGradient : HasWeakGradientOn U toFun grad

/-- A representative-level `H¹₀(U)` witness: an `H¹` function with a supported smooth
approximation certificate. -/
structure H10Function {d : ℕ} (U : Set (Vec d)) extends H1Function U where
  approx : ℕ → Vec d → ℝ
  approx_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (approx n)
  approx_hasCompactSupport : ∀ n, HasCompactSupport (approx n)
  approx_support_subset : ∀ n, tsupport (approx n) ⊆ U
  tendsto_approx :
    Filter.Tendsto
      (fun n =>
        MeasureTheory.eLpNorm
          (fun x => approx n x - toH1Function.toFun x)
          (2 : ℝ≥0∞) (MeasureTheory.volume.restrict U))
      Filter.atTop (nhds 0)
  tendsto_approx_grad :
    ∀ i : Fin d,
      Filter.Tendsto
        (fun n =>
          MeasureTheory.eLpNorm
            (fun x =>
              (fderiv ℝ (approx n) x) (basisVec i) -
                toH1Function.grad x i)
            (2 : ℝ≥0∞) (MeasureTheory.volume.restrict U))
        Filter.atTop (nhds 0)

namespace W1pFunction

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
variable {u : W1pFunction U p}

/-- Explicit supported smooth approximation data for a representative-level
`W^{1,p}(U)` function.  The value and every native gradient coordinate
converge in the exact same exponent. -/
structure SupportedSmoothApproximation
    (u : W1pFunction U p) where
  approx : ℕ → Vec d → ℝ
  approx_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (approx n)
  approx_hasCompactSupport : ∀ n, HasCompactSupport (approx n)
  approx_tsupport_subset : ∀ n, tsupport (approx n) ⊆ U
  tendsto_value :
    Tendsto
      (fun n => eLpNorm (approx n - u.toFun) p (volumeOn U))
      atTop (𝓝 0)
  tendsto_grad :
    ∀ i : Fin d,
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              (fderiv ℝ (approx n) x) (basisVec i) - u.grad x i)
            p (volumeOn U))
        atTop (𝓝 0)

/-- Proposition-valued supported smooth approximability. -/
def HasSupportedSmoothApproximation (u : W1pFunction U p) : Prop :=
  Nonempty u.SupportedSmoothApproximation

end W1pFunction

open MeasureTheory

/-- A concrete function belongs to local `W^{1,p}` on `U` when every open
`V` with compact closure contained in `U` admits a representative-level
Sobolev function agreeing with it almost everywhere on `V`. -/
def W1pLoc {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞)
    (u : Vec d → ℝ) : Prop :=
  ∀ V : Set (Vec d), IsOpen V → IsCompact (closure V) →
    closure V ⊆ U →
      ∃ v : W1pFunction V p, v.toFun =ᵐ[volumeOn V] u

end PDE
end

section
namespace IsotropicDrift

variable {d : ℕ}

section
open MeasureTheory
open scoped ENNReal

/-- The volume-normalized norm `‖v‖_{L̲^p(U)} = (⨍_U |v|^p)^{1/p}`, for
sets `U` of positive finite volume. -/
noncomputable def avgLpNorm (p : ℝ≥0∞) (U : Set (PDE.Vec d)) (v : PDE.Vec d → ℝ) : ℝ≥0∞ :=
  eLpNorm v p ((volume U)⁻¹ • volume.restrict U)

end

/-- The space of `2d × 2d` real matrices, in the block indexing of `Vec2`. -/
abbrev Mat2 (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ

/-- `𝐁_σ^{-1/2} = diag(σ^{-1/2} Id, σ^{1/2} Id)` for `σ > 0`. -/
noncomputable def bSigmaInvSqrt (σ : ℝ) : Mat2 d :=
  Matrix.fromBlocks ((Real.sqrt σ)⁻¹ • (1 : PDE.Mat d)) 0 0 (Real.sqrt σ • (1 : PDE.Mat d))

/-- The Euclidean ball `B_r(x)` (the norm `|·|` of the paper is Euclidean). -/
def eBall (x : PDE.Vec d) (r : ℝ) : Set (PDE.Vec d) :=
  {y | PDE.vecEuclideanNorm (y - x) < r}

/-- A label `β = (x_β, r̃_β, k_β)`: center, nominal radius and generation. -/
structure Label (d : ℕ) where
  center : PDE.Vec d
  radius : ℝ
  generation : ℕ

/-- `B_θ[ℋ] = ⋃_{β∈ℋ} B_{θ r̃_β}(x_β)`. -/
def ballUnion (θ : ℝ) (H : Set (Label d)) : Set (PDE.Vec d) :=
  ⋃ β ∈ H, eBall β.center (θ * β.radius)

/-- The bounded Borel sets contained in `U`, which index the local averages of a field in `U`. -/
abbrev BoundedBorel (U : Set (PDE.Vec d)) : Type :=
  {E : Set (PDE.Vec d) // MeasurableSet E ∧ Bornology.IsBounded E ∧ E ⊆ U}

/-- The radius constant `C_rad = 2(12^d + 3)`. -/
def cRad (d : ℕ) : ℝ := 2 * (12 ^ d + 3)

/-- The block matrix `𝐀_c = [[s + kᵗ s⁻¹ k, -kᵗ s⁻¹], [-s⁻¹ k, s⁻¹]]` of a matrix `c` with
symmetric part `s` and skew-symmetric part `k`. -/
noncomputable def cgBlock (c : PDE.Mat d) : Mat2 d :=
  Matrix.fromBlocks
    (PDE.symmPart c + (PDE.skewPart c).transpose * (PDE.symmPart c)⁻¹ * PDE.skewPart c)
    (-((PDE.skewPart c).transpose * (PDE.symmPart c)⁻¹))
    (-((PDE.symmPart c)⁻¹ * PDE.skewPart c))
    (PDE.symmPart c)⁻¹

/-- The space `ℝ^{2d}`, written as pairs `X = (X₁, X₂)` indexed by `Fin d ⊕ Fin d`. -/
abbrev Vec2 (d : ℕ) := Fin d ⊕ Fin d → ℝ

/-- The vector `X = (X₁, X₂) ∈ ℝ^{2d}`. -/
def vec2 (X₁ X₂ : PDE.Vec d) : Vec2 d := Sum.elim X₁ X₂

/-- The energy `⨍_U ½ X·𝐀_c X` of a field `X = (X₁, X₂)`. -/
noncomputable def cgEnergy (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d)
    (X₁ X₂ : PDE.Vec d → PDE.Vec d) : ℝ :=
  ⨍ x in U, (1 / 2 : ℝ) * dotProduct (vec2 (X₁ x) (X₂ x)) (Matrix.mulVec (cgBlock (c x)) (vec2 (X₁ x) (X₂ x)))

/-- The open cube `x + R □₀ = x + (-R/2, R/2)^d`. -/
def cube (x : PDE.Vec d) (R : ℝ) : Set (PDE.Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (x i - R / 2) (x i + R / 2)

/-- The triadic cube `□_m = (-3^m/2, 3^m/2)^d`. -/
def triadicCube (d : ℕ) (m : ℕ) : Set (PDE.Vec d) :=
  cube 0 ((3 : ℝ) ^ m)

section
open MeasureTheory
open scoped ENNReal

/-- `𝔼[sup_{□₀} ρ^Υ + sup_{□₀} ρ^{-Υ}]`, suprema over the continuous representative. -/
noncomputable def densityMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Ω → PDE.Vec d → ℝ) (Υ : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (⨆ x ∈ triadicCube d 0, ENNReal.ofReal (ρ ω x ^ Υ)) +
    ⨆ x ∈ triadicCube d 0, ENNReal.ofReal ((ρ ω x)⁻¹ ^ Υ) ∂P

end

/-- The dimensional constants that Theorem B depends on, with the ranges the paper states for
them, in the order of Definition `d.parameters`: the contraction exponent `γ_A`, the contrast
allowance `c_eff`, the separation constant `R_sep`, the annulus constant `C_shell` and the contrast
bound `c₀`. -/
structure DimensionalConstants (d : ℕ) where
  gammaA : ℝ
  gammaA_pos : 0 < gammaA
  gammaA_le : gammaA ≤ 1 / 32
  cEff : ℝ
  cEff_pos : 0 < cEff
  cEff_le : cEff ≤ 1 / 16
  rSep : ℝ
  rSep_ge : 24 * cRad d ≤ rSep
  cShell : ℝ
  two_le_cShell : 2 ≤ cShell
  c0 : ℝ
  c0_pos : 0 < c0
  c0_le : c0 ≤ 1 / 10 ^ 10
  c0_le_cEff : c0 ≤ cEff ^ 2 / 64

end IsotropicDrift
end

section
namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `τ = min{1/16, (α-1)/16, γ_A/4}` (`e.tau`, `e.ind.exponents`). -/
noncomputable def tau (α : ℝ) : ℝ := min (1 / 16) (min ((α - 1) / 16) (K.gammaA / 4))

end IsotropicDrift.DimensionalConstants
end

section
namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `c_♯ = 10⁻⁴ τ / (3^d log₃(30(2 C_shell + 4 R_sep + 4)))` (`e.params.other`). -/
noncomputable def cSharp (α : ℝ) : ℝ :=
  K.tau α / 10 ^ 4 /
    ((3 : ℝ) ^ d * Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)))

end IsotropicDrift.DimensionalConstants
end

section
namespace IsotropicDrift

variable {d : ℕ}

/-- `n_sub = 10 d` (`e.tau`). -/
def nSub (d : ℕ) : ℕ := 10 * d

end IsotropicDrift
end

section
namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `δ₁ = τ / (200 n_sub)` (`e.tau`). -/
noncomputable def delta1 (α : ℝ) : ℝ := K.tau α / (200 * nSub d)

end IsotropicDrift.DimensionalConstants
end

section
namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- `δ = τ δ₁ / 16` (`e.params.other`). -/
noncomputable def delta (α : ℝ) : ℝ := K.tau α * K.delta1 α / 16

end IsotropicDrift.DimensionalConstants
end

section
namespace IsotropicDrift.DimensionalConstants

variable {d : ℕ}
variable (K : DimensionalConstants d)

/-- The moment order `Υ = max{⌈4·10⁵ d/δ⌉, ⌈10⁵·65^d/(δ₁ c_♯)⌉}` (`e.params.other`). -/
noncomputable def upsilon (α : ℝ) : ℕ :=
  max ⌈4 * 10 ^ 5 * (d : ℝ) / K.delta α⌉₊ ⌈10 ^ 5 * (65 : ℝ) ^ d / (K.delta1 α * K.cSharp α)⌉₊

end IsotropicDrift.DimensionalConstants
end

section
namespace IsotropicDrift

variable {d : ℕ}

section
open MeasureTheory

/-- (A2) Uniform ellipticity: almost surely, for almost every `x` and every `ξ`,
`ξ·a(x)ξ ≥ λ|ξ|²` and `ξ·a⁻¹(x)ξ ≥ Λ⁻¹|ξ|²`. -/
def Ellipticity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam Lam : ℝ)
    (a : Ω → PDE.Vec d → PDE.Mat d) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), ∀ ξ : PDE.Vec d,
    lam * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x) ξ) ∧
      Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a ω x)⁻¹ ξ)

end

section
open MeasureTheory

/-- The standing hypotheses of Definition `d.cg` on `(U, c)`: `U` bounded and open, `c` measurable
and bounded on `U`, with symmetric part `s_c ≥ μ Id` for some `μ > 0`.
The paper asks for a bounded Lipschitz domain; the coarse-grained matrix is well defined on every
bounded open set. -/
def IsCGData (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ AEStronglyMeasurable c (volume.restrict U) ∧
    (∃ M : ℝ, ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (c x) ξ) ≤ M * PDE.vecEuclideanNorm ξ) ∧
    ∃ μ : ℝ, 0 < μ ∧ ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      μ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (c x)) ξ)

end

section
open MeasureTheory

/-- `g ∈ L²_{sol,0}(U)`: `g ∈ L²(U;ℝ^d)` and `∫_U g·∇φ = 0` for every `φ ∈ H¹(U)`. -/
def IsSolZero (U : Set (PDE.Vec d)) (g : PDE.Vec d → PDE.Vec d) : Prop :=
  (∀ i : Fin d, MemLp (fun x => g x i) 2 (volume.restrict U)) ∧
    ∀ φ : PDE.H1Function U, ∫ x in U, PDE.vecDot (g x) (φ.grad x) = 0

end

/-- `A` satisfies `e.cg.def`: it is symmetric and, for every `P = (p, q) ∈ ℝ^{2d}`,
`½ P·A P` is the minimum (attained least value) of `⨍_U ½ X·𝐀_c X` over
`X ∈ P + L²_{pot,0}(U) × L²_{sol,0}(U)`, where `L²_{pot,0}(U) = ∇H¹₀(U)`. -/
def IsCoarseGrainedMatrix (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (A : Mat2 d) :
    Prop :=
  A.IsSymm ∧ ∀ p q : PDE.Vec d,
    IsLeast
      {e : ℝ | ∃ φ : PDE.H10Function U, ∃ g : PDE.Vec d → PDE.Vec d, IsSolZero U g ∧
        e = cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)}
      ((1 / 2 : ℝ) * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)))

/-- The largest eigenvalue `λ_max(M)` of a real symmetric matrix: the supremum of its (real)
eigenvalues, which for a symmetric matrix of positive size is the largest one. -/
noncomputable def lambdaMax {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec M v = μ • v}

/-- The excess `𝓔(X; σ) = [λ_max(𝐁_σ^{-1/2} X 𝐁_σ^{-1/2}) - 1]_+` of a symmetric positive definite
`X`. -/
noncomputable def matrixExcess (X : Mat2 d) (σ : ℝ) : ℝ :=
  max (lambdaMax (bSigmaInvSqrt σ * X * bSigmaInvSqrt σ) - 1) 0

/-- `𝓔(U; c, σ) ≤ x`: the coarse-grained matrix of `c` on `U` is defined and its excess relative
to `σ` is at most `x`. -/
def ExcessAtMost (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (σ x : ℝ) : Prop :=
  IsCGData U c ∧ ∃ A : Mat2 d, IsCoarseGrainedMatrix U c A ∧ matrixExcess A σ ≤ x

open scoped Classical in
/-- The face modification `c^{∂Q}_σ` (`e.ind.face`): `σ Id` on `Q ∩ B_{4 r̂_β}(x_β)` for each
`β ∈ ℋ` whose detector `B_{R_sep r̃_β}(x_β)` meets `∂Q`, and `c` elsewhere. -/
noncomputable def faceModified (K : DimensionalConstants d) (H : Set (Label d))
    (Q : Set (PDE.Vec d)) (σ : ℝ) (c : PDE.Vec d → PDE.Mat d) : PDE.Vec d → PDE.Mat d :=
  fun x =>
    if x ∈ ⋃ β ∈ H, ⋃ (_ : (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty),
        Q ∩ eBall β.center (4 * (cRad d * β.radius))
    then σ • (1 : PDE.Mat d) else c x

/-- The restriction to `U` of a realization `(a, b₀, b₁, …)`, represented by the integrals of its
components over the bounded Borel subsets of `U`. For `L¹_loc` components these integrals determine
the restriction, and they generate the Borel `σ`-algebra of `L¹_loc(U)`. -/
noncomputable def restrictField (U : Set (PDE.Vec d)) (A : PDE.Vec d → PDE.Mat d)
    (B : ℕ → PDE.Vec d → PDE.Vec d) : BoundedBorel U → PDE.Mat d × (ℕ → PDE.Vec d) :=
  fun E => (Matrix.of fun i j => ∫ x in E.1, A x i j, fun m i => ∫ x in E.1, B m x i)

section
open MeasureTheory

/-- The `σ`-algebra `F_m(U)` generated by the restriction of `(a, b₀, …, b_m)` to `U`. -/
@[reducible] noncomputable def fieldSigma {Ω : Type*} (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (m : ℕ) (U : Set (PDE.Vec d)) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω (E : BoundedBorel U) =>
      ((restrictField U (a ω) (fun k => bs k ω) E).1,
        fun k : Fin (m + 1) => (restrictField U (a ω) (fun k => bs k ω) E).2 k))
    inferInstance

end

/-- The gauged coefficient `a_{ρ,h} = ρ a - h` (`e.gauge.def`). -/
def gaugedCoeff (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (h : PDE.Vec d → PDE.Mat d) :
    PDE.Vec d → PDE.Mat d :=
  fun x => ρ x • a x - h x

/-- The drift `aᵗ∇ρ + ρ b - ∇·h`, with the column divergence `(∇·h)_j = Σ_i ∂_i h_{ij}`
(`e.ind.gauge`, `e.gauge.def`); `Dρ` is the weak gradient of `ρ` and `Dh i j` that of `h_{ij}`. -/
def gaugedDrift (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (ρ : PDE.Vec d → ℝ)
    (Dρ : PDE.Vec d → PDE.Vec d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) :
    PDE.Vec d → PDE.Vec d :=
  fun x j => PDE.matVecMul (a x).transpose (Dρ x) j + ρ x * b x j - ∑ i, Dh i j x i

/-- The `m`th increment `b_m - b_{m-1}`, with `b_{-1} = 0`. -/
def increment {Ω : Type*} (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (m : ℕ) (ω : Ω) :
    PDE.Vec d → PDE.Vec d :=
  match m with
  | 0 => bs 0 ω
  | k + 1 => fun x => bs (k + 1) ω x - bs k ω x

/-- The scale data of Definition `d.parameters` for the dimensional constants `K` and the exponent
`α > 1`: the base exponent `m₋₂ ∈ ℕ = {1, 2, …}`. -/
structure ScaleParameters (K : DimensionalConstants d) (α : ℝ) where
  one_lt_alpha : 1 < α
  mBase : ℕ
  one_le_mBase : 1 ≤ mBase

end IsotropicDrift
end

section
namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The exponents `m_{j-2}`, `j ∈ ℕ`: `m_{-2}` is the base exponent and
`m_{n+1} = ⌈(1 + τ/2) m_n⌉` (`e.scales`). -/
noncomputable def mShifted : ℕ → ℕ
  | 0 => S.mBase
  | j + 1 => ⌈(1 + K.tau α / 2) * (mShifted j : ℝ)⌉₊

end IsotropicDrift.ScaleParameters
end

section
namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The stage exponent `m_n`, `n ∈ ℕ₀`. -/
noncomputable def m (n : ℕ) : ℕ := S.mShifted (n + 2)

end IsotropicDrift.ScaleParameters
end

section
namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The stage scale `r_n = 3^{m_n}` (`e.scales`). -/
noncomputable def r (n : ℕ) : ℝ := (3 : ℝ) ^ S.m n

end IsotropicDrift.ScaleParameters
end

section
namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The cap `N_j = ⌈c_♯ m_{j+1}⌉` (`e.scales`). -/
noncomputable def capN (j : ℕ) : ℕ := ⌈K.cSharp α * (S.m (j + 1) : ℝ)⌉₊

end IsotropicDrift.ScaleParameters
end

section
namespace IsotropicDrift

variable {d : ℕ}

/-- `ℋ` is a hierarchy at stage `n`: a locally finite family of labels in
`ℝ^d × (0,∞) × {9,…,n}` (Definition `d.hierarchy`). It is empty if `n ≤ 8`. -/
def IsHierarchy (n : ℕ) (H : Set (Label d)) : Prop :=
  (∀ β ∈ H, 0 < β.radius ∧ 9 ≤ β.generation ∧ β.generation ≤ n) ∧
    ∀ S : Set (PDE.Vec d), Bornology.IsBounded S → {β ∈ H | β.center ∈ S}.Finite

/-- `ℋ` is an admissible hierarchy at stage `n` (Definition `d.hierarchy`, (i)–(iii)), with
`r̂_β = C_rad r̃_β`. -/
def IsAdmissibleHierarchy {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (n : ℕ) (H : Set (Label d)) : Prop :=
  IsHierarchy n H ∧
    (∀ β ∈ H, ∀ β' ∈ H, β ≠ β' → β.generation = β'.generation →
      K.rSep * (β.radius + β'.radius) ≤ PDE.vecEuclideanNorm (β.center - β'.center)) ∧
    (∀ β ∈ H,
      S.r (β.generation - 1) ^ (2.1 * K.tau α) * S.r (β.generation - 9) ≤ β.radius ∧
        cRad d * β.radius ≤ S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) * S.r β.generation) ∧
    ∀ k : ℕ, ∀ y : PDE.Vec d,
      {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)}.encard ≤
        ((10 ^ d * (20 + S.capN (k + 3)) : ℕ) : ℕ∞)

section
open MeasureTheory
open scoped ENNReal

/-- `X ≤ O_{Γ₁}(A)`: `P[X > t A] ≤ exp(-t)` for every `t ∈ [1,∞)`, for `A ≥ 0`. -/
def IsBigOGammaOne {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) (A : ℝ) :
    Prop :=
  ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X ω} ≤ ENNReal.ofReal (Real.exp (-t))

end

/-- The lattice point `z ∈ ℤ^d` as a point of `ℝ^d`. -/
def latticePoint (z : Fin d → ℤ) : PDE.Vec d := fun i => (z i : ℝ)

/-- Translation `f(· + z)` of a field by `z ∈ ℤ^d`. -/
def shiftField {E : Type*} (z : Fin d → ℤ) (f : PDE.Vec d → E) : PDE.Vec d → E :=
  fun x => f (x + latticePoint z)

/-- A random field is `ℤ^d`-covariant: it is a function of the realization `(a, b₀, b₁, …)` that
commutes with the integer translations. -/
def IsCovariantField {Ω E : Type*} (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (F : Ω → PDE.Vec d → E) : Prop :=
  ∃ Φ : (PDE.Vec d → PDE.Mat d) → (ℕ → PDE.Vec d → PDE.Vec d) → PDE.Vec d → E,
    (∀ ω, F ω = Φ (a ω) (fun k => bs k ω)) ∧
      ∀ (z : Fin d → ℤ) (a' : PDE.Vec d → PDE.Mat d) (bs' : ℕ → PDE.Vec d → PDE.Vec d),
        Φ (shiftField z a') (fun k => shiftField z (bs' k)) = shiftField z (Φ a' bs')

/-- The label `β` moved by `v`. -/
def Label.translate (v : PDE.Vec d) (β : Label d) : Label d :=
  ⟨β.center + v, β.radius, β.generation⟩

/-- A random hierarchy is `ℤ^d`-covariant: a function of the realization such that translating
the realization by `z` moves every label by `-z`. -/
def IsCovariantHierarchy {Ω : Type*} (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (H : Ω → Set (Label d)) : Prop :=
  ∃ Ψ : (PDE.Vec d → PDE.Mat d) → (ℕ → PDE.Vec d → PDE.Vec d) → Set (Label d),
    (∀ ω, H ω = Ψ (a ω) (fun k => bs k ω)) ∧
      ∀ (z : Fin d → ℤ) (a' : PDE.Vec d → PDE.Mat d) (bs' : ℕ → PDE.Vec d → PDE.Vec d),
        Ψ (shiftField z a') (fun k => shiftField z (bs' k)) =
          Label.translate (-latticePoint z) '' Ψ a' bs'

section
open MeasureTheory Filter
open scoped Topology

/-- The drift `b` is the limit of the `b_m` in `L^{2d}_loc`, almost surely. It exists and is unique almost everywhere under (A3), by
`exists_driftLimit`. -/
def IsDriftLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (b : Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ᵐ ω ∂P, AEStronglyMeasurable (b ω) volume ∧ ∀ R : ℝ,
    Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (bs m ω x - b ω x)) (2 * d : ℕ)
      (volume.restrict (cube 0 R))) atTop (𝓝 0)

end

section
open MeasureTheory

/-- The fields `F i` are jointly stationary with the environment: the joint law of `(a, b₀, b₁, …)`
and the `F i`, as `L¹_loc` fields, is invariant under the integer translations. The paper's
covariant random fields are local rules, Borel functions of the realization, so they have this
property by (A1). -/
def IsJointlyStationary {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (F : ι → Ω → PDE.Vec d → ℝ) : Prop :=
  ∀ z : Fin d → ℤ,
    P.map (fun ω =>
        (restrictField Set.univ (shiftField z (a ω)) (fun k => shiftField z (bs k ω)),
          fun (i : ι) (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) =>
            ∫ x in E.1, shiftField z (F i ω) x)) =
      P.map (fun ω =>
        (restrictField Set.univ (a ω) (fun k => bs k ω),
          fun (i : ι) (E : BoundedBorel (Set.univ : Set (PDE.Vec d))) => ∫ x in E.1, F i ω x))

end

section
open MeasureTheory

/-- The environment consists of random measurable fields. -/
def IsRandomEnvironment {Ω : Type*} [MeasurableSpace Ω] (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  Measurable (Function.uncurry a) ∧ ∀ m, Measurable (Function.uncurry (bs m))

end

section
open MeasureTheory
open scoped ENNReal

/-- `u ∈ W^{1,p}_loc(ℝ^d)` with weak gradient `Du ∈ L^p_loc(ℝ^d)`. -/
def IsW1pLocWithGrad (p : ℝ≥0∞) (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d) : Prop :=
  PDE.W1pLoc Set.univ p u ∧ PDE.HasWeakGradientOn Set.univ u Du ∧
    ∀ K : Set (PDE.Vec d), IsCompact K → ∀ i : Fin d, MemLp (fun x => Du x i) p (volume.restrict K)

end

section
open MeasureTheory
open scoped ENNReal

/-- The volume-normalized dual norm `‖w‖_{W̲^{-1,∞}(U)} = sup{|⨍_U w φ| : φ ∈ W^{1,1}_0(U),
‖∇φ‖_{L̲¹(U)} ≤ 1}` (`e.ind.negative`). The supremum runs over the `φ` with `wφ` integrable on `U`,
which is every admissible `φ` when `w` is bounded on `U`. -/
noncomputable def negNorm (U : Set (PDE.Vec d)) (w : PDE.Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : PDE.W1pFunction U 1) (_ : φ.HasSupportedSmoothApproximation)
    (_ : avgLpNorm 1 U (fun x => PDE.vecEuclideanNorm (φ.grad x)) ≤ 1)
    (_ : IntegrableOn (fun x => w x * φ x) U),
    ENNReal.ofReal |⨍ x in U, w x * φ x|

end

section
open MeasureTheory ProbabilityTheory

/-- (A3) Scale decomposition: for every `m`, the restrictions of `(a, b₀, …, b_m)` to two sets at
`ℓ^∞` distance greater than `3^m` are independent, and
`‖b_m - b_{m-1}‖_{L̲^{2d}(z + □_m)} ≤ O_{Γ₁}(η λ 3^{-α m})` for every `z ∈ ℤ^d`. -/
def ScaleDecomposition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam η α : ℝ)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ m : ℕ,
    (∀ U V : Set (PDE.Vec d), IsOpen U → IsOpen V →
      (∃ r : ℝ, (3 : ℝ) ^ m < r ∧ ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y) →
      Indep (fieldSigma a bs m U) (fieldSigma a bs m V) P) ∧
    ∀ z : Fin d → ℤ,
      IsBigOGammaOne P
        (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ m))
          (fun x => PDE.vecEuclideanNorm (increment bs m ω x)))
        (η * lam * (3 : ℝ) ^ (-(α * m)))

end

end IsotropicDrift
end

section
namespace IsotropicDrift.ScaleParameters

variable {d : ℕ}
variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)

/-- The stage of a scale, `n(m) = max{n ∈ ℕ₀ : m_n ≤ (1 - τ/4) m}`, and `n(m) = 0` if the set is
empty (`e.ind.stage`). The set is finite because `m_n` is strictly
increasing (`m₋₂ ≥ 1`, `τ > 0`), so `sSup` is its maximum, and `sSup ∅ = 0` is the paper's rule. -/
noncomputable def stage (m : ℕ) : ℕ :=
  sSup {n : ℕ | (S.m n : ℝ) ≤ (1 - K.tau α / 4) * m}

end IsotropicDrift.ScaleParameters
end

section
namespace IsotropicDrift

variable {d : ℕ}

section
open MeasureTheory

/-- (A4) Symmetry: for every signed permutation matrix `R`, the sequence
`(Rᵗ a(R·) R, Rᵗ b₀(R·), Rᵗ b₁(R·), …)` has the same law as `(a, b₀, b₁, …)`. -/
def SignedPermutationSymmetry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
    P.map (fun ω => restrictField Set.univ
        (fun x => R.transpose * a ω (PDE.matVecMul R x) * R)
        (fun m x => PDE.matVecMul R.transpose (bs m ω (PDE.matVecMul R x)))) =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))

end

section
open MeasureTheory

/-- (A1) Stationarity: the joint law of `(a, b₀, b₁, …)` is invariant under the translations
`x ↦ x + z`, `z ∈ ℤ^d`. -/
def Stationarity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ z : Fin d → ℤ,
    P.map (fun ω => restrictField Set.univ (fun x => a ω (x + latticePoint z))
        (fun m x => bs m ω (x + latticePoint z))) =
      P.map (fun ω => restrictField Set.univ (a ω) (fun m => bs m ω))

end

section
open MeasureTheory

/-- The four bounds of Theorem B(ii) at scale `3^m`, for the stage-`n` data `(σ, ρ, h, ℋ)` and
an exceptional set `B_*`. -/
def StructureBounds {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (C : ℝ)
    (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (n : ℕ) (σ : ℝ)
    (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
    (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (m : ℕ)
    (Bstar : Set (PDE.Vec d)) : Prop :=
  (∀ᵐ x ∂volume, x ∈ cube 0 (2 * (3 : ℝ) ^ m) \ ballUnion 1.60 H → ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (gaugedCoeff a ρ h x - 1) ξ) ≤
        K.cEff * PDE.vecEuclideanNorm ξ) ∧
    (∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m) \ Bstar, ρ x + (ρ x)⁻¹ ≤ (3 : ℝ) ^ (K.delta α * m)) ∧
    (∀ y : Fin d → ℤ, cube (latticePoint y) (S.r n) ⊆ cube 0 (2 * (3 : ℝ) ^ m) \ Bstar →
      ExcessAtMost (cube (latticePoint y) (S.r n))
        (faceModified K H (cube (latticePoint y) (S.r n)) σ (gaugedCoeff a ρ h)) σ
        ((3 : ℝ) ^ (-(K.tau α * m / 2)))) ∧
    ENNReal.ofReal ((3 : ℝ) ^ m) *
        avgLpNorm (2 * d : ℕ) (triadicCube d m)
          ((triadicCube d m \ Bstar).indicator fun x =>
            Real.sqrt (PDE.vecDot (gaugedDrift a b ρ Dρ Dh x)
              (PDE.matVecMul (PDE.symmPart (gaugedCoeff a ρ h x))⁻¹
                (gaugedDrift a b ρ Dρ Dh x)))) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(K.tau α * m / 5)))

end

end IsotropicDrift
end

section

open MeasureTheory Filter

universe u

namespace IsotropicDrift

/-- **Theorem B** (the operator at large scales): there are stage data `σ, ρ, h, H` of the drift
problem satisfying the structure estimates (i)–(iv) below, outside an exceptional event controlled by the
random scales `Xbd ≤ X`. -/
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
        densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α) := by
  sorry

end IsotropicDrift
end

end DriftChallenge

end
