/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation

/-!
# The fixed smooth bumps of the update (Section 11)
-/

@[expose] public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The mollifier of d.update (Section 11): smooth, radial, `∫ Φ = 1`, `supp Φ ⊆ B_1`. -/
def MollifierSpec (Φ : PDE.Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ x y : PDE.Vec d, PDE.vecEuclideanNorm x = PDE.vecEuclideanNorm y → Φ x = Φ y) ∧
    ∫ x, Φ x = 1 ∧ tsupport Φ ⊆ eBall 0 1

/-- The partition profile of the proof of p.update, Step 3 (Section 11): smooth, invariant under
signed permutations, `supp π ⊆ 1.4 □₀`, `Σ_{k ∈ ℤ^d} π(· - k) = 1`. -/
def PartitionSpec (π : PDE.Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) π ∧
    (∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O → ∀ x, π (PDE.matVecMul O x) = π x) ∧
    tsupport π ⊆ cube 0 1.4 ∧ ∀ x, ∑ᶠ k : Fin d → ℤ, π (x - latticePoint k) = 1

end IsotropicDrift.Construction

end
