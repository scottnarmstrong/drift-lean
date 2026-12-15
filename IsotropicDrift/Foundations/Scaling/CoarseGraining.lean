/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Affine
public import Homogenization.Geometry.TriadicCube
public import Homogenization.Sobolev.H1.Definitions

/-! # CoarseGraining adapters

The two libraries use the same native coordinate vectors and the same
weak-derivative tests. The bridge keeps both Sobolev representatives
unchanged. The open origin cube at scale zero is the unit-side cube.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE

variable {d : ℕ}

private theorem basisVec_eq (i : Fin d) :
    PDE.basisVec i = Homogenization.basisVec i := rfl

/-- The same weak-gradient data expressed in the CoarseGraining H¹ bundle. -/
def toCGH1 {U : Set (Vec d)} (u : H1Function U) : Homogenization.H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient i := by
    intro φ hφ hcompact hsupport
    simpa only [← basisVec_eq] using u.hasWeakGradient i φ hφ hcompact hsupport

/-- The same weak-gradient data expressed in the EllipticRegularity H¹ bundle. -/
def toERH1 {U : Set (Vec d)} (u : Homogenization.H1Function U) : H1Function U where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2
  gradMemL2 := u.gradMemL2
  hasWeakGradient i := by
    intro φ hφ hcompact hsupport
    simpa only [basisVec_eq] using u.hasWeakGradient i φ hφ hcompact hsupport

/-- Open triadic origin cubes are the cubes whose side length is a power of three. -/
theorem openCubeSet_originCube_eq_cube (d : ℕ) (m : ℤ) :
    Homogenization.openCubeSet (Homogenization.originCube d m) =
      cube (0 : Vec d) ((3 : ℝ) ^ m) := by
  ext x
  rw [Homogenization.mem_openCubeSet_originCube_iff]
  simp only [cube, centeredAxisCube, axisBox, Set.mem_univ_pi, Set.mem_Ioo,
    Pi.zero_apply, zero_sub, zero_add]
  rw [show (-(1 / 2 : ℝ)) * (3 : ℝ) ^ m = -((3 : ℝ) ^ m / 2) by ring,
    show (1 / 2 : ℝ) * (3 : ℝ) ^ m = (3 : ℝ) ^ m / 2 by ring]

end IsotropicDrift.Foundations.Scaling
