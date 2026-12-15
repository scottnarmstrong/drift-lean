/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.ContractionStep2.FacesEnergy

/-!
# `stage_cube_energy_bound`, closed

Closed form of `stage_cube_energy_bound`: the hypothesis `hFacesE` is `faces_energy`.
-/

public section

open PDE Filter Set MeasureTheory Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem stage_cube_energy_bound_closed (hd : 3 ≤ d) :
    ∃ B : ℝ, 0 ≤ B ∧ ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ), 1 ≤ Lam → Lam ≤ 1 + K.c0 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d)
        (kit : Kit d) (run : Run d) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace Lam ω → ∀ (x : Vec d) (R : ℝ), 0 < R →
        ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R)
          (cubeCoeff K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) (cube x R)) A →
        LoewnerLE A (B • bSigma (run.sigma n)) :=
  stage_cube_energy_bound hd (faces_energy hd)

end IsotropicDrift.Construction

end
