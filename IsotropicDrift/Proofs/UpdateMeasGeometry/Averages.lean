/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.MeasFields.Field
public import IsotropicDrift.Foundations.MeasFields.Vector

/-!
# Averages and normalized norms over random sets (Section 11)

For a random set `A ω` with measurable graph and a random field with a jointly measurable version,
the average over `A ω`, the volume-normalized norms `‖·‖_{L̲^p(A ω)}` of scalar and vector fields,
and the cut-off `1_{A ω} F` are measurable.  The unnormalized norms, in particular `‖·‖_{L^∞}`,
over random sets are `MeasField.measurable_eLpNorm_random` and
`HasMeasVersion.measurable_eLpNorm_restrict`.
-/

public section

open Set Function MeasureTheory Filter PDE
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {A : Ω → Set (Vec d)}

/-- The volume of a random set with measurable graph. -/
theorem measurable_volume_random (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) :
    Measurable fun ω => volume (A ω) :=
  measurable_measure_prodMk_left hA

/-- **The average over a random set** of a field with a measurable version. -/
theorem measurable_setAverage_random {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : Ω → Vec d → E}
    (hF : HasMeasVersion volume F) (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) :
    Measurable fun ω => ⨍ x in A ω, F ω x := by
  simp only [setAverage_eq]
  exact ((measurable_volume_random hA).ennreal_toReal.inv).smul
    (HasMeasVersion.measurable_setIntegral hA hF)

/-- **The average over a random set** of a measurable random field. -/
theorem measurable_setAverage_random_measField {F : Ω → Vec d → ℝ} (hF : MeasField F)
    (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) :
    Measurable fun ω => ⨍ x in A ω, F ω x :=
  measurable_setAverage_random hF.hasMeasVersion hA

/-- **The volume-normalized norm over a random set**, for every exponent. -/
theorem measurable_avgLpNorm_random {F : Ω → Vec d → ℝ} (hF : HasMeasVersion volume F)
    (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) (p : ℝ≥0∞) :
    Measurable fun ω => avgLpNorm p (A ω) (F ω) := by
  have hn := HasMeasVersion.measurable_eLpNorm_restrict hA hF p
  have hv := (measurable_volume_random hA).inv
  by_cases hp : p = ∞
  · subst hp
    have heq : (fun ω => avgLpNorm ∞ (A ω) (F ω)) = fun ω =>
        if (volume (A ω))⁻¹ = 0 then 0 else eLpNorm (F ω) ∞ (volume.restrict (A ω)) := by
      funext ω
      unfold avgLpNorm
      by_cases h : (volume (A ω))⁻¹ = 0
      · rw [ite_eq_left h, h, zero_smul, eLpNorm_measure_zero]
      · rw [ite_eq_right h, eLpNorm_smul_measure_of_ne_zero h]
        simp
    rw [heq]
    exact Measurable.ite (hv (measurableSet_singleton 0)) measurable_const hn
  · have heq : (fun ω => avgLpNorm p (A ω) (F ω)) = fun ω =>
        (volume (A ω))⁻¹ ^ (1 / p).toReal * eLpNorm (F ω) p (volume.restrict (A ω)) := by
      funext ω
      unfold avgLpNorm
      have hm : AEStronglyMeasurable (F ω) (volume.restrict (A ω)) := by
        obtain ⟨G, hG, hGF⟩ := hF
        exact ((hG.comp measurable_prodMk_left).aestronglyMeasurable.congr (hGF ω)).restrict
      rw [eLpNorm_smul_measure_of_ne_top hp _ _ hm, smul_eq_mul]
    rw [heq]
    exact (hv.pow_const _).mul hn

/-- **The volume-normalized norm of a vector field over a random set** (`‖F‖_{L̲^p(A)}`). -/
theorem measurable_vecAvgLpNorm_random {F : Ω → Vec d → Vec d} (hF : HasMeasVersion volume F)
    (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) (p : ℝ≥0∞) :
    Measurable fun ω => vecAvgLpNorm p (A ω) (F ω) :=
  measurable_avgLpNorm_random hF.vecEuclideanNorm hA p

/-- The unnormalized norm of a vector field over a random set. -/
theorem measurable_vecLpNorm_random {F : Ω → Vec d → Vec d} (hF : HasMeasVersion volume F)
    (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) (p : ℝ≥0∞) :
    Measurable fun ω => vecLpNorm p (A ω) (F ω) :=
  HasMeasVersion.measurable_eLpNorm_restrict hA hF.vecEuclideanNorm p

/-- `1_{A ω} F ω` has a measurable version. -/
theorem hasMeasVersion_vecIndicator {F : Ω → Vec d → Vec d} (hF : HasMeasVersion volume F)
    (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) :
    HasMeasVersion volume fun ω => vecIndicator (A ω) (F ω) := by
  classical
  refine (hF.indicator hA).congr fun ω => Eventually.of_forall fun x => ?_
  simp only [vecIndicator, indicator_apply]

/-- The statement "`F ω = 0` a.e. on the random set" is measurable. -/
theorem measurableSet_ae_eq_zero_random {F : Ω → Vec d → ℝ} (hF : HasMeasVersion volume F)
    (hA : MeasurableSet {q : Ω × Vec d | q.2 ∈ A q.1}) :
    MeasurableSet {ω | ∀ᵐ x ∂volume.restrict (A ω), F ω x = 0} := by
  obtain ⟨G, hG, hGF⟩ := hF
  have h := HasMeasVersion.measurable_eLpNorm_restrict (μ := volume)
    (F := fun ω x => G (ω, x)) hA (HasMeasVersion.of_measurable hG) 1
  have heq : {ω | ∀ᵐ x ∂volume.restrict (A ω), F ω x = 0} =
      {ω | eLpNorm (fun x => G (ω, x)) 1 (volume.restrict (A ω)) = 0} := by
    ext ω
    have hae : (fun x => G (ω, x)) =ᵐ[volume.restrict (A ω)] F ω := ae_restrict_of_ae (hGF ω)
    simp only [mem_ofPred_eq]
    rw [eLpNorm_eq_zero_iff one_ne_zero]
    exact ⟨fun h => hae.trans h, fun h => hae.symm.trans h⟩
  rw [heq]
  exact h (measurableSet_singleton 0)

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
