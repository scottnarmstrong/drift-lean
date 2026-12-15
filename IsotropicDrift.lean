/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.TheoremA
public import IsotropicDrift.Frozen.TheoremAExplicit
public import IsotropicDrift.Frozen.TheoremB
public import IsotropicDrift.Frozen.ExistsDriftLimit
public import IsotropicDrift.Frozen.ExistsUniqueCoarseGrainedMatrix
public import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # Isotropic drift

The root of the library imports the main theorems: Theorem A
(`quantitative_dirichlet_homogenization`), its form with the explicit exponent
(`quantitative_dirichlet_homogenization_explicit`), Theorem B (`operator_at_large_scales`), and the
facts which their statements presuppose. -/
