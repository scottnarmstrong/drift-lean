/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm

/-!
# Bridge between the `Frozen` and the `Foundations` coarse-grained definitions

The `Frozen` definitions `cgBlock`, `IsSolZero`, `cgEnergy`, `IsCoarseGrainedMatrix` and
`IsCGData` (Definition `d.cg`, Section 6) agree with `blockMatrix`, `IsSolenoidalZero`,
the elements of `cgEnergies`, `IsCoarseGrained` and `EllipticOn`.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d}

/-- The `Frozen` vector `(X₁, X₂)` is `Sum.elim X₁ X₂`. -/
theorem vec2_eq_sumElim (X₁ X₂ : PDE.Vec d) : vec2 X₁ X₂ = Sum.elim X₁ X₂ :=
  rfl

/-- The `Frozen` block matrix is the `Foundations` block matrix. -/
theorem cgBlock_eq_blockMatrix (c : PDE.Mat d) : cgBlock c = blockMatrix c :=
  rfl

/-- The two descriptions of `L²_{sol,0}(U)` agree. -/
theorem isSolZero_iff_isSolenoidalZero (g : PDE.Vec d → PDE.Vec d) :
    IsSolZero U g ↔ IsSolenoidalZero U g :=
  Iff.rfl

/-- The `Frozen` energy of a field, written with the `Foundations` block matrix. -/
theorem cgEnergy_eq_setAverage_blockMatrix (X₁ X₂ : PDE.Vec d → PDE.Vec d) :
    cgEnergy U c X₁ X₂ =
      ⨍ x in U, (1 / 2 : ℝ) *
        dotProduct (Sum.elim (X₁ x) (X₂ x))
          (Matrix.mulVec (blockMatrix (c x)) (Sum.elim (X₁ x) (X₂ x))) :=
  rfl

/-- The set of admissible energies in the definition is `cgEnergies`. -/
theorem setOf_cgEnergy_eq_cgEnergies (p q : PDE.Vec d) :
    {e : ℝ | ∃ φ : PDE.H10Function U, ∃ g : PDE.Vec d → PDE.Vec d, IsSolZero U g ∧
        e = cgEnergy U c (fun x => p + φ.grad x) (fun x => q + g x)} =
      cgEnergies U c p q :=
  rfl

/-- The `Frozen` and the `Foundations` characterisations of the coarse-grained matrix agree. -/
theorem isCoarseGrainedMatrix_iff_isCoarseGrained (A : Mat2 d) :
    IsCoarseGrainedMatrix U c A ↔ IsCoarseGrained U c A :=
  Iff.rfl

/-- The `Frozen` standing hypotheses are boundedness, openness and `EllipticOn` for some
constants. -/
theorem isCGData_iff_exists_ellipticOn :
    IsCGData U c ↔ IsOpen U ∧ Bornology.IsBounded U ∧ ∃ μ M : ℝ, EllipticOn U c μ M := by
  constructor
  · rintro ⟨hU, hUb, hc, ⟨M, hM⟩, μ, hμ, hell⟩
    exact ⟨hU, hUb, μ, M, ⟨hc, hμ, hM, hell⟩⟩
  · rintro ⟨hU, hUb, μ, M, h⟩
    exact ⟨hU, hUb, h.aestronglyMeasurable, ⟨M, h.bound⟩, μ, h.pos, h.elliptic⟩

end IsotropicDrift.Foundations

end
