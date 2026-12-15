/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.NSub
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.Balls
public import Homogenization.Geometry.SignedPermutation
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import PDEFoundation.Ambient.Basis
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.W1p.Basic
public import PDEFoundation.Sobolev.W1p.Local
public import PDEFoundation.Sobolev.W1p.ZeroBoundary

/-!
# Section 8 and 11: generic notation, actions of `ℤ^d` and signed permutations, measurability conventions (Section 8)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Interface to the geometry, generic helpers, conventions of Section 8

The geometric objects enter only through the structure `GeometrySig` and are never unfolded here. -/

/-! ### A1. Generic notation -/

/-- `ℝ^d`-valued `L^p(S)` membership: every component is in `L^p(S)`. (Section 8) -/
def VecMemLp (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (F : PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ i, MemLp (fun x => F x i) p (volume.restrict S)

/-- Matrix-valued `L^p(S)` membership. (Section 8) -/
def MatMemLp (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (M : PDE.Vec d → PDE.Mat d) : Prop :=
  ∀ i j, MemLp (fun x => M x i j) p (volume.restrict S)

/-- The norm `‖F‖_{L^p(S)}` (not volume-normalized) of a vector field, with the Euclidean norm. (Section 8) -/
noncomputable def vecLpNorm (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (F : PDE.Vec d → PDE.Vec d) : ℝ≥0∞ :=
  eLpNorm (fun x => PDE.vecEuclideanNorm (F x)) p (volume.restrict S)

/-- The volume-normalized norm `‖F‖_{L̲^p(S)}` of a vector field, with the Euclidean norm. (Section 8 (the normalized norm)) -/
noncomputable def vecAvgLpNorm (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (F : PDE.Vec d → PDE.Vec d) :
    ℝ≥0∞ :=
  avgLpNorm p S (fun x => PDE.vecEuclideanNorm (F x))

/-- The Hölder conjugate `p' = p/(p-1)` of a real exponent `p > 1`, as an extended exponent. (Section 8, `(4d)'`) -/
noncomputable def conjExp (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))

/-- The open Euclidean annulus `{a < |x - x₀| < b}`. (Section 8) -/
def eAnnulus (x₀ : PDE.Vec d) (a b : ℝ) : Set (PDE.Vec d) :=
  {x | a < PDE.vecEuclideanNorm (x - x₀) ∧ PDE.vecEuclideanNorm (x - x₀) < b}

/-- The linear ramp `1` on `(-∞, a]`, `0` on `[b, ∞)`, linear between (`a < b`); this is the
meaning of "the ramp on `[a, b]`" in Section 11. -/
-- NOTE: the paper never defines 'ramp on [a,b]'; here 1 below a, 0 above b, linear between (as at Section 11).
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((b - t) / (b - a)))

/-- The column divergence `(∇·m)_j = Σ_i ∂_i m_{ij}` (Section 8) of a matrix field with weak
gradients `Dm i j` of its entries. -/
def colDiv (Dm : Fin d → Fin d → PDE.Vec d → PDE.Vec d) : PDE.Vec d → PDE.Vec d :=
  fun x j => ∑ i, Dm i j x i

/-- `m ∈ W^{1,p}(S; ℝ^{d×d})` with weak gradients `Dm i j` of the entries. (Section 8) -/
def IsW1pMat (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (m : PDE.Vec d → PDE.Mat d)
    (Dm : Fin d → Fin d → PDE.Vec d → PDE.Vec d) : Prop :=
  MatMemLp p S m ∧ (∀ i j, PDE.HasWeakGradientOn S (fun x => m x i j) (Dm i j)) ∧
    ∀ i j, VecMemLp p S (Dm i j)

/-- `f ∈ W^{1,p}_0(S)` with weak gradient `Df`: a `W^{1,p}(S)` representative with a supported
smooth approximation (PDEFoundation), equal a.e. on `S` to `f`, with gradient `Df`. (Section 8) -/
def IsW10pIn (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (f : PDE.Vec d → ℝ) (Df : PDE.Vec d → PDE.Vec d) :
    Prop :=
  ∃ u : PDE.W1pFunction S p, u.HasSupportedSmoothApproximation ∧
    u.toFun =ᵐ[volume.restrict S] f ∧ u.grad =ᵐ[volume.restrict S] Df

/-- `f ∈ W^{1,p}_0(S)` extended by zero off `S`, with global weak gradient `Df`. (Section 8) -/
def IsW10pOn (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (f : PDE.Vec d → ℝ) (Df : PDE.Vec d → PDE.Vec d) :
    Prop :=
  IsW10pIn p S f Df ∧ (∀ x, x ∉ S → f x = 0) ∧
    MemLp f p volume ∧ VecMemLp p Set.univ Df ∧ PDE.HasWeakGradientOn Set.univ f Df

/-- Matrix-valued `W^{1,p}_0(S)`, with weak gradients `Dm i j`. (Section 8) -/
def IsW10pMat (p : ℝ≥0∞) (S : Set (PDE.Vec d)) (m : PDE.Vec d → PDE.Mat d)
    (Dm : Fin d → Fin d → PDE.Vec d → PDE.Vec d) : Prop :=
  ∀ i j, IsW10pOn p S (fun x => m x i j) (Dm i j)

/-- `m(x)` is skew-symmetric (`𝔰𝔬(d)`). (Section 8) -/
def IsSkew (m : PDE.Mat d) : Prop := m.transpose = -m

/-! #### The action of translations (by `ℤ^d`) and signed permutations (Section 8)

A pair `(O, z)` acts on the geometry by `x ↦ O x + z` and on fields: scalars by composition,
vectors by `O F(Oᵗ(· - z))`, matrices by `O m(Oᵗ(· - z)) Oᵗ`. -/

/-- The point `x` moved by `(O, z)`. (Section 8) -/
def actPoint (O : PDE.Mat d) (z : Fin d → ℤ) (x : PDE.Vec d) : PDE.Vec d :=
  PDE.matVecMul O x + latticePoint z

/-- The ball `β` moved by `(O, z)`; the generation is kept. (Section 8) -/
def Label.act (O : PDE.Mat d) (z : Fin d → ℤ) (β : Label d) : Label d :=
  ⟨actPoint O z β.center, β.radius, β.generation⟩

/-- The scalar field `g` moved by `(O, z)`: `g(Oᵗ(x - z))`. (Section 8) -/
def actScalar (O : PDE.Mat d) (z : Fin d → ℤ) (g : PDE.Vec d → ℝ) : PDE.Vec d → ℝ :=
  fun x => g (PDE.matVecMul O.transpose (x - latticePoint z))

/-- The vector field `F` moved by `(O, z)`: `O F(Oᵗ(x - z))`. (Section 8) -/
def actVec (O : PDE.Mat d) (z : Fin d → ℤ) (F : PDE.Vec d → PDE.Vec d) : PDE.Vec d → PDE.Vec d :=
  fun x => PDE.matVecMul O (F (PDE.matVecMul O.transpose (x - latticePoint z)))

/-- The matrix field `m` moved by `(O, z)`: `O m(Oᵗ(x - z)) Oᵗ`. (Section 8) -/
def actMat (O : PDE.Mat d) (z : Fin d → ℤ) (m : PDE.Vec d → PDE.Mat d) : PDE.Vec d → PDE.Mat d :=
  fun x => O * m (PDE.matVecMul O.transpose (x - latticePoint z)) * O.transpose

/-! #### Measurability conventions: configurations of balls carry the counting
σ-algebra, fields the σ-algebra of their local integrals. -/

/-- The σ-algebra of ball configurations: the counting maps `Bs ↦ #(Bs ∩ S)`, `S` measurable
(the σ-algebra of locally finite marked configurations). (Section 8) -/
@[reducible] noncomputable def ballsSigma : MeasurableSpace (Set (Label d)) :=
  ⨆ S : {S : Set (Label d) // MeasurableSet S},
    MeasurableSpace.comap (fun Bs : Set (Label d) => (Bs ∩ S.1).encard) inferInstance

/-- The σ-algebra of fields `ℝ^d → ι → ℝ`: generated by the integrals over bounded Borel sets. (Section 8) -/
@[reducible] noncomputable def fieldsSigma (ι : Type*) : MeasurableSpace (PDE.Vec d → ι → ℝ) :=
  MeasurableSpace.comap (localIntegrals (Set.univ : Set (PDE.Vec d))) inferInstance

/-- The output `out a` is Borel in the data `a ∈ dom`: all its local integrals are measurable
functions of `a` (for the σ-algebra `mA` on the data). (Section 8) -/
def IsBorelIn {A : Type*} (mA : MeasurableSpace A) {ι : Type*} (dom : Set A)
    (out : A → PDE.Vec d → ι → ℝ) : Prop :=
  Measurable[mA.comap (Subtype.val : dom → A), inferInstance]
    (fun a : dom => localIntegrals (Set.univ : Set (PDE.Vec d)) (out a.1))

/-- `|M ξ| ≤ c |ξ|` for all `ξ`: the operator norm of `M` is at most `c` (the norm `|·|` on
matrices in (H3), Section 3, and in `|a - Id| ≤ 2 c_eff`). -/
def OpNormLe (M : PDE.Mat d) (c : ℝ) : Prop :=
  ∀ ξ : PDE.Vec d, PDE.vecEuclideanNorm (PDE.matVecMul M ξ) ≤ c * PDE.vecEuclideanNorm ξ

/-- The size `H = |σ^{-1/2} F| = (F·σ^{-1}F)^{1/2}` of a source `F` for the coefficient `a`. (Section 8) -/
noncomputable def sourceSize (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d) (x : PDE.Vec d) :
    ℝ :=
  Real.sqrt (PDE.vecDot (F x) (PDE.matVecMul (PDE.symmPart (a x))⁻¹ (F x)))


end IsotropicDrift.Construction

end
