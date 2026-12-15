/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Field
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Vector and matrix valued measurable random fields

Componentwise versions of `MeasField`, and the pointwise linear-algebra operations on fields with
measurable versions.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α} {d : ℕ}
  {ι κ ν : Type*}

/-- A measurable random vector field: every component is a `MeasField`. -/
@[expose] def MeasVecField (F : Ω → PDE.Vec d → ι → ℝ) : Prop :=
  ∀ i, MeasField (fun ω x => F ω x i)

/-- A measurable random matrix field: every entry is a `MeasField`. -/
@[expose] def MeasMatField (A : Ω → PDE.Vec d → Matrix ι κ ℝ) : Prop :=
  ∀ i j, MeasField (fun ω x => A ω x i j)

namespace HasMeasVersion

/-- A matrix valued field has a measurable version iff every entry has one. -/
theorem matrix_iff [Countable ι] [Countable κ] {A : Ω → α → Matrix ι κ ℝ} :
    HasMeasVersion μ A ↔ ∀ i j, HasMeasVersion μ (fun ω x => A ω x i j) := by
  constructor
  · intro h i j
    exact h.comp (φ := fun M : Matrix ι κ ℝ => M i j)
      (Measurable.eval (Measurable.eval measurable_id))
  · intro h
    have h' : HasMeasVersion μ (fun ω x => fun i j => A ω x i j) :=
      pi (F := fun i ω x => fun j => A ω x i j) fun i => pi (F := fun j ω x => A ω x i j) (h i)
    exact h'

/-- The transpose of a matrix field. -/
theorem matrix_transpose [Countable ι] [Countable κ] {A : Ω → α → Matrix ι κ ℝ}
    (hA : HasMeasVersion μ A) : HasMeasVersion μ (fun ω x => (A ω x).transpose) :=
  matrix_iff.2 fun i j => matrix_iff.1 hA j i

/-- Matrix–vector products. -/
theorem matrix_mulVec [Fintype κ] [Countable ι] {A : Ω → α → Matrix ι κ ℝ}
    {v : Ω → α → κ → ℝ} (hA : HasMeasVersion μ A) (hv : HasMeasVersion μ v) :
    HasMeasVersion μ (fun ω x => (A ω x).mulVec (v ω x)) :=
  pi_iff.2 fun i => finsetSum Finset.univ fun j _ =>
    (matrix_iff.1 hA i j).mul (pi_iff.1 hv j)

/-- Matrix products. -/
theorem matrix_mul [Fintype κ] [Countable ι] [Countable ν] {A : Ω → α → Matrix ι κ ℝ}
    {B : Ω → α → Matrix κ ν ℝ} (hA : HasMeasVersion μ A) (hB : HasMeasVersion μ B) :
    HasMeasVersion μ (fun ω x => A ω x * B ω x) :=
  matrix_iff.2 fun i l => finsetSum Finset.univ fun j _ =>
    (matrix_iff.1 hA i j).mul (matrix_iff.1 hB j l)

/-- The coordinate dot product of two vector fields. -/
theorem vecDot {u v : Ω → α → PDE.Vec d} (hu : HasMeasVersion μ u) (hv : HasMeasVersion μ v) :
    HasMeasVersion μ (fun ω x => PDE.vecDot (u ω x) (v ω x)) :=
  finsetSum Finset.univ fun i _ => (pi_iff.1 hu i).mul (pi_iff.1 hv i)

/-- `PDE.matVecMul` of a matrix field and a vector field. -/
theorem matVecMul {A : Ω → α → PDE.Mat d} {v : Ω → α → PDE.Vec d}
    (hA : HasMeasVersion μ A) (hv : HasMeasVersion μ v) :
    HasMeasVersion μ (fun ω x => PDE.matVecMul (A ω x) (v ω x)) :=
  pi_iff.2 fun i => finsetSum Finset.univ fun j _ =>
    (matrix_iff.1 hA i j).mul (pi_iff.1 hv j)

/-- The squared Euclidean norm. -/
theorem vecNormSq {v : Ω → α → PDE.Vec d} (hv : HasMeasVersion μ v) :
    HasMeasVersion μ (fun ω x => PDE.vecNormSq (v ω x)) :=
  hv.vecDot hv

/-- The Euclidean norm of a vector field. -/
theorem vecEuclideanNorm {v : Ω → α → PDE.Vec d} (hv : HasMeasVersion μ v) :
    HasMeasVersion μ (fun ω x => PDE.vecEuclideanNorm (v ω x)) :=
  hv.vecNormSq.comp Real.continuous_sqrt.measurable

end HasMeasVersion

namespace MeasVecField

variable {F G : Ω → PDE.Vec d → ι → ℝ}

/-- The components of a measurable random vector field assemble to a measurable version. -/
theorem hasMeasVersion [Countable ι] (h : MeasVecField F) : HasMeasVersion volume F :=
  HasMeasVersion.pi_iff.2 fun i => (h i).hasMeasVersion

/-- Componentwise local integrability and a measurable version. -/
theorem of_hasMeasVersion [Countable ι] (h : HasMeasVersion volume F)
    (hF : ∀ ω i, LocallyIntegrable (fun x => F ω x i) volume) : MeasVecField F := fun i =>
  MeasField.of_hasMeasVersion (HasMeasVersion.pi_iff.1 h i) fun ω => hF ω i

/-- Invariance under almost-everywhere changes. -/
theorem congr (h : MeasVecField F) (hFG : ∀ ω, F ω =ᵐ[volume] G ω) : MeasVecField G :=
  fun i => (h i).congr fun ω => (hFG ω).mono fun _ hx => congrFun hx i

/-- Sums. -/
theorem add (hF : MeasVecField F) (hG : MeasVecField G) :
    MeasVecField (fun ω x => F ω x + G ω x) := fun i => (hF i).add (hG i)

/-- Differences. -/
theorem sub (hF : MeasVecField F) (hG : MeasVecField G) :
    MeasVecField (fun ω x => F ω x - G ω x) := fun i => (hF i).sub (hG i)

/-- Negation. -/
theorem neg (hF : MeasVecField F) : MeasVecField (fun ω x => -F ω x) := fun i => (hF i).neg

/-- Multiplication by a measurable scalar of the parameter. -/
theorem param_smul (hF : MeasVecField F) {c : Ω → ℝ} (hc : Measurable c) :
    MeasVecField (fun ω x => c ω • F ω x) := fun i => (hF i).param_mul hc

/-- Multiplication by a continuous cutoff. -/
theorem continuous_smul (hF : MeasVecField F) {η : PDE.Vec d → ℝ} (hη : Continuous η) :
    MeasVecField (fun ω x => η x • F ω x) := fun i => (hF i).continuous_mul hη

/-- Cut-off to a random set with measurable graph. -/
theorem indicator (hF : MeasVecField F) {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {p : Ω × PDE.Vec d | p.2 ∈ A p.1}) :
    MeasVecField (fun ω => (A ω).indicator (F ω)) := fun i => by
  refine ((hF i).indicator hA).congr fun ω => Eventually.of_forall fun x => ?_
  change (A ω).indicator (fun x => F ω x i) x = (A ω).indicator (F ω) x i
  by_cases hx : x ∈ A ω
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, Pi.zero_apply]

end MeasVecField

namespace MeasMatField

variable {A B : Ω → PDE.Vec d → Matrix ι κ ℝ}

/-- The entries of a measurable random matrix field assemble to a measurable version. -/
theorem hasMeasVersion [Countable ι] [Countable κ] (h : MeasMatField A) :
    HasMeasVersion volume A :=
  HasMeasVersion.matrix_iff.2 fun i j => (h i j).hasMeasVersion

/-- Entrywise local integrability and a measurable version. -/
theorem of_hasMeasVersion [Countable ι] [Countable κ] (h : HasMeasVersion volume A)
    (hA : ∀ ω i j, LocallyIntegrable (fun x => A ω x i j) volume) : MeasMatField A := fun i j =>
  MeasField.of_hasMeasVersion (HasMeasVersion.matrix_iff.1 h i j) fun ω => hA ω i j

/-- Invariance under almost-everywhere changes. -/
theorem congr (h : MeasMatField A) (hAB : ∀ ω, A ω =ᵐ[volume] B ω) : MeasMatField B :=
  fun i j => (h i j).congr fun ω => (hAB ω).mono fun _ hx => congrFun (congrFun hx i) j

/-- Sums. -/
theorem add (hA : MeasMatField A) (hB : MeasMatField B) :
    MeasMatField (fun ω x => A ω x + B ω x) := fun i j => (hA i j).add (hB i j)

/-- Differences. -/
theorem sub (hA : MeasMatField A) (hB : MeasMatField B) :
    MeasMatField (fun ω x => A ω x - B ω x) := fun i j => (hA i j).sub (hB i j)

/-- Transposes. -/
theorem transpose (hA : MeasMatField A) : MeasMatField (fun ω x => (A ω x).transpose) :=
  fun i j => hA j i

end MeasMatField

end IsotropicDrift.Foundations.MeasFields
