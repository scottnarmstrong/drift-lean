/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Deficit.Field
import IsotropicDrift.Foundations.Deficit.MeasurableRepresentative
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # The expected identities for the measurable weighted adjoint field -/

public section

open MeasureTheory Matrix Filter
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Section 10. The weighted field of the minimizing doubled field
can be represented by a jointly measurable function in both expected identities. -/
theorem expected_balanced_field_measurable (center : PDE.Vec d) {L σ : ℝ} (hL : 0 < L)
    (hσ : 0 < σ) (p : PDE.Vec d) (hp : PDE.vecEuclideanNorm p = 1)
    (c : Ω → PDE.Vec d → PDE.Mat d) (ha : Measurable fun z : Ω × PDE.Vec d => c z.1 z.2)
    (hc : ∀ ω, IsCGData (cube center L) (c ω))
    (hint : ∀ i j, Integrable (fun ω =>
      coarseGrainedMatrix (cube center L) (c ω) (hc ω) i j) ν)
    (hinv : ∀ O : PDE.Mat d, Homogenization.IsSignedPermutationMatrix O →
      let E := expectedMatrix (fun ω => coarseGrainedMatrix (cube center L) (c ω) (hc ω)) ν
      diagBlock Oᵀ * E * diagBlock O = E) :
    ∃ a b m : ℝ,
      expectedMatrix (fun ω => coarseGrainedMatrix (cube center L) (c ω) (hc ω)) ν =
        scalarBlocks a b m ∧
      ∀ transposed : Bool,
        let U := cube center L
        let cι := fun ω => deficitCoefficient transposed (c ω)
        let D := deficit a b m σ (deficitSign transposed)
        ∃ (φ : Ω → PDE.H10Function U) (g : Ω → PDE.Vec d → PDE.Vec d)
          (u v : Ω → PDE.H1Function U) (Y : Ω → PDE.Vec d → PDE.Vec d),
          Measurable (fun z : Ω × PDE.Vec d => Y z.1 z.2) ∧
          (∀ ω, ∀ᵐ x ∂volume.restrict U, Y ω x =
            CFC.sqrt (PDE.symmPart (c ω x)) *ᵥ (v ω).grad x) ∧
          (∀ ω, IsSolenoidalZero U (g ω) ∧
            IsLeast (cgEnergies U (cι ω) p (σ • p))
              (cgEnergy U (cι ω) (fun x => p + (φ ω).grad x) (fun x => σ • p + g ω x)) ∧
            (∀ᵐ x ∂volume.restrict U, p + (φ ω).grad x = (u ω).grad x + (v ω).grad x) ∧
            (∀ᵐ x ∂volume.restrict U,
              σ • p + g ω x = cι ω x *ᵥ (u ω).grad x - (cι ω x)ᵀ *ᵥ (v ω).grad x)) ∧
          (2 / σ) * (∫ ω, (⨍ x in U,
            PDE.vecEuclideanNorm (Y ω x) ^ 2) ∂ν) = D ∧
          (∫ ω, (⨍ x in U, (v ω).grad x) ∂ν) = (1 / 2 * (deficitT a b σ - D)) • p ∧
          0 ≤ D := by
  obtain ⟨a, b, m, hE, hfield⟩ := expected_balanced_field center hL hσ p hp c hc hint hinv
  refine ⟨a, b, m, hE, fun transposed => ?_⟩
  obtain ⟨φ, g, u, v, hmin, hnorm, hmean, hnonneg⟩ := hfield transposed
  have hdom := PoincareForms.isOpenBoundedConvexDomain_cube center L
  have hne : (cube center L).Nonempty := ⟨center, PoincareForms.center_mem_cube center hL⟩
  obtain ⟨Y, hYm, hY⟩ := exists_jointlyMeasurable_signedWeightedAdjointGradient hdom.isOpen
    hdom.isBoundedDomain.isBounded hne ha hc transposed p (σ • p)
  have he (ω : Ω) : ∀ᵐ x ∂volume.restrict (cube center L),
      Y ω x = CFC.sqrt (PDE.symmPart (c ω x)) *ᵥ (v ω).grad x := by
    obtain ⟨μ, M, h⟩ := (isCGData_iff_exists_ellipticOn.mp (hc ω)).2.2
    obtain ⟨M', h'⟩ := h.deficitCoefficient transposed
    filter_upwards [hY ω (φ ω) (g ω) (hmin ω).1 (hmin ω).2.1, (hmin ω).2.2.1,
      (hmin ω).2.2.2, h'.elliptic] with x hy hp hq hx
    rw [hy, hp, hq, weightedAdjointGradient_eq _ (isUnit_det_symmPart h'.pos hx),
      symmPart_deficitCoefficient]
  refine ⟨φ, g, u, v, Y, hYm, he, hmin, ?_, hmean, hnonneg⟩
  convert hnorm using 3
  funext ω
  rw [setAverage_eq, setAverage_eq]
  congr 1
  exact integral_congr_ae ((he ω).mono fun _ hx => congrArg (fun y => PDE.vecEuclideanNorm y ^ 2) hx)

end IsotropicDrift.Foundations
