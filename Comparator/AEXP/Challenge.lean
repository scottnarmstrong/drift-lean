/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Comparator challenge: `quantitative_dirichlet_homogenization_explicit`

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

/-- The bounded Borel sets contained in `U`, which index the local averages of a field in `U`. -/
abbrev BoundedBorel (U : Set (PDE.Vec d)) : Type :=
  {E : Set (PDE.Vec d) // MeasurableSet E ∧ Bornology.IsBounded E ∧ E ⊆ U}

/-- The radius constant `C_rad = 2(12^d + 3)`. -/
def cRad (d : ℕ) : ℝ := 2 * (12 ^ d + 3)

/-- The open cube `x + R □₀ = x + (-R/2, R/2)^d`. -/
def cube (x : PDE.Vec d) (R : ℝ) : Set (PDE.Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (x i - R / 2) (x i + R / 2)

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

section
open MeasureTheory
open scoped ENNReal

/-- `u ∈ g + H¹₀(U)`. -/
def HasBoundaryValues {U : Set (PDE.Vec d)} {p : ℝ≥0∞} (u : PDE.H1Function U)
    (g : PDE.W1pFunction U p) : Prop :=
  ∃ v : PDE.H10Function U,
    (∀ᵐ x ∂volume.restrict U, u.toFun x - g.toFun x = v.toFun x) ∧
      ∀ᵐ x ∂volume.restrict U, u.grad x - g.grad x = v.grad x

end

section
open scoped ENNReal

/-- The Hölder seminorm `[f]_{C^{0,s}(U)}`, with the Euclidean distance. -/
noncomputable def holderSeminorm (U : Set (PDE.Vec d)) (s : ℝ) (f : PDE.Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ (x ∈ U) (y ∈ U) (_ : x ≠ y),
    ENNReal.ofReal (|f x - f y| / PDE.vecEuclideanNorm (x - y) ^ s)

end

/-- The `m`th increment `b_m - b_{m-1}`, with `b_{-1} = 0`. -/
def increment {Ω : Type*} (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) (m : ℕ) (ω : Ω) :
    PDE.Vec d → PDE.Vec d :=
  match m with
  | 0 => bs 0 ω
  | k + 1 => fun x => bs (k + 1) ω x - bs k ω x

section
open MeasureTheory
open scoped ENNReal

/-- `X ≤ O_{Γ₁}(A)`: `P[X > t A] ≤ exp(-t)` for every `t ∈ [1,∞)`, for `A ≥ 0`. -/
def IsBigOGammaOne {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) (A : ℝ) :
    Prop :=
  ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (t * A) < X ω} ≤ ENNReal.ofReal (Real.exp (-t))

end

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

/-- The environment consists of random measurable fields. -/
def IsRandomEnvironment {Ω : Type*} [MeasurableSpace Ω] (a : Ω → PDE.Vec d → PDE.Mat d)
    (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  Measurable (Function.uncurry a) ∧ ∀ m, Measurable (Function.uncurry (bs m))

end

section
open MeasureTheory

/-- Weak solution of `-∇·a∇u + b·∇u = f` in `U`, tested against `H¹₀(U)`. -/
def IsWeakSolution (U : Set (PDE.Vec d)) (a : PDE.Vec d → PDE.Mat d)
    (b : PDE.Vec d → PDE.Vec d) (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) : Prop :=
  ∀ φ : PDE.H10Function U,
    IntegrableOn (fun x => PDE.vecDot (PDE.matVecMul (a x) (u.grad x)) (φ.grad x)) U ∧
    IntegrableOn (fun x => PDE.vecDot (b x) (u.grad x) * φ.toFun x) U ∧
    IntegrableOn (fun x => f x * φ.toFun x) U ∧
    (∫ x in U, PDE.vecDot (PDE.matVecMul (a x) (u.grad x)) (φ.grad x)) +
        (∫ x in U, PDE.vecDot (b x) (u.grad x) * φ.toFun x) =
      ∫ x in U, f x * φ.toFun x

end

/-- The lattice point `z ∈ ℤ^d` as a point of `ℝ^d`. -/
def latticePoint (z : Fin d → ℤ) : PDE.Vec d := fun i => (z i : ℝ)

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

/-- The triadic cube `□_m = (-3^m/2, 3^m/2)^d`. -/
def triadicCube (d : ℕ) (m : ℕ) : Set (PDE.Vec d) :=
  cube 0 ((3 : ℝ) ^ m)

section
open MeasureTheory

/-- The problem has a solution, unique almost everywhere in `U`. -/
def UniquelySolvable {U : Set (PDE.Vec d)} (Sol : PDE.H1Function U → Prop) : Prop :=
  (∃ u, Sol u) ∧ ∀ u v, Sol u → Sol v → u.toFun =ᵐ[volume.restrict U] v.toFun

end

end IsotropicDrift
end

section

open MeasureTheory

universe u

namespace IsotropicDrift

/-- **Theorem A, explicit exponent**: Theorem A with the explicit exponent
`γ = min{s τ²/8, τ (1 - d/p) / (128 d)}`, `s = 1` in the first estimate, and the estimate of the second
kind also for forcing `f ∈ H¹`, with `‖∇f‖` in place of the Hölder seminorm. -/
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
                        (fun x => PDE.vecEuclideanNorm (f.grad x))) := by
  sorry

end IsotropicDrift
end

end DriftChallenge

end
