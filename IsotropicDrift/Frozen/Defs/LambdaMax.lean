/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import PDEFoundation.Ambient.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace IsotropicDrift

variable {d : ℕ}

/-- The largest eigenvalue `λ_max(M)` of a real symmetric matrix: the supremum of its (real)
eigenvalues, which for a symmetric matrix of positive size is the largest one. -/
noncomputable def lambdaMax {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec M v = μ • v}

end IsotropicDrift

end
