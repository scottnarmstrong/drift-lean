/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

import IsotropicDrift
import IsotropicDrift.Proofs.CloseExtension.Harnack
import IsotropicDrift.Proofs.CloseHarmonic.Gradient
import IsotropicDrift.Proofs.Constitutive.Theorem
import IsotropicDrift.Proofs.Contraction.Contraction
import IsotropicDrift.Proofs.Dirichlet.Main
import IsotropicDrift.Proofs.Final.Induction
import IsotropicDrift.Proofs.KitExists.KitExists

/-! Prints the axioms of the main results and of the other theorems of the paper, for
`scripts/check-axioms.py`. -/

#print axioms IsotropicDrift.quantitative_dirichlet_homogenization
#print axioms IsotropicDrift.quantitative_dirichlet_homogenization_explicit
#print axioms IsotropicDrift.operator_at_large_scales
#print axioms IsotropicDrift.exists_driftLimit
#print axioms IsotropicDrift.existsUnique_isCoarseGrainedMatrix
#print axioms IsotropicDrift.coarseGrainedMatrix_spec

-- Theorems 3.2, 4.1, 4.7, 4.10, 8.11 and 11.4
#print axioms IsotropicDrift.Construction.induction
#print axioms IsotropicDrift.Construction.contraction
#print axioms IsotropicDrift.Construction.harnack
#print axioms IsotropicDrift.Construction.dirichlet_comparison
#print axioms IsotropicDrift.Construction.t_gradient
#print axioms IsotropicDrift.Construction.t_constitutive

-- Existence and uniqueness of the construction
#print axioms IsotropicDrift.Construction.kit_exists
#print axioms IsotropicDrift.Construction.exists_run
#print axioms IsotropicDrift.Construction.run_unique
