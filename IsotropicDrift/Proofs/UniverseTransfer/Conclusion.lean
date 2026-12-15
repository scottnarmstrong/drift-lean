/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsJointlyStationary
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment

/-!
# The conclusion of the internal Theorem B for a fixed environment

`StructureConclusion S C c C₀ P a bs b` is the conclusion of the statement `structure_internal`
(Section 3) for one environment: everything after
`IsDriftLimit P bs b →`, for the fixed scale parameters `S` and constants `C c C₀`.  It is stated
for an arbitrary universe so that it can be instantiated on `Ω₁ : Type` and on `Ω : Type u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.UniverseTransfer

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The conclusion of `structure_internal` for one environment (verbatim text of the statement). -/
def StructureConclusion {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (C c C₀ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (b : Ω → PDE.Vec d → PDE.Vec d) : Prop :=
  ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
  ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
    (∀ R : ℝ, 1 ≤ R →
      P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
      P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
  ∃ (σ : ℕ → ℝ) (ρ : ℕ → Ω → PDE.Vec d → ℝ) (Dρ : ℕ → Ω → PDE.Vec d → PDE.Vec d)
    (h : ℕ → Ω → PDE.Vec d → PDE.Mat d) (Dh : ℕ → Ω → Fin d → Fin d → PDE.Vec d → PDE.Vec d)
    (H : ℕ → Ω → Set (Label d)),
    (∀ n : ℕ,
      Measurable (Function.uncurry (ρ n)) ∧ Measurable (Function.uncurry (h n)) ∧
      IsCovariantField a bs (ρ n) ∧ IsCovariantField a bs (h n) ∧
      IsCovariantHierarchy a bs (H n) ∧
      ∀ ω, IsStageData S n (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω)) ∧
    -- (i)
    (∀ n : ℕ, densityMoment P (ρ n) (K.upsilon α) ≤ ENNReal.ofReal (4 * 2 ^ K.upsilon α) ∧
      |(∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ n ω x)) ∂P).toReal - ρbar| +
          |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
    -- (ii)
    (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
      StructureBoundsAt S C (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
        (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m) ∧
    -- (iii)
    (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
      StructureSourceBoundsAt S C (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
        (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) ρbar m) ∧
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
      densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α)

end IsotropicDrift.UniverseTransfer

end
