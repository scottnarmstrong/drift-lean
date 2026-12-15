/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.RandomEvents
public import IsotropicDrift.Proofs.UpdateMeasStep.Cover
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.MeasFields.Integrals

/-!
# The capped trials and their means (Section 11)

Given the cap test `ϑ_z` measurable and the trials `φ*_z`, `∇φ*_z` with measurable versions on the
ball `B_{6S}(z)`, the capped trials `φ_z = ϑ_z φ*_z`, `∇φ_z`, the capped current
`𝐪_z = ϑ_z (f_ν + a_n^{Z,t} ∇φ*_z)` have measurable versions on that ball.  The mean `c_{zi}` of
`φ_z` over `A_i ∩ V_ext` is a measurable function of the parameter wherever `A_i ∩ V_ext ⊆ B` is a
random set with measurable graph.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (n : ℕ)
  {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d} {B : Set (PDE.Vec d)}

/-- **The capped trial `φ_z = ϑ_z φ*_z`.** -/
theorem hasMeasVersion_trialPhi {ν : ℕ} {z : Fin d → ℤ}
    (hθ : Measurable fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z)
    (hphi : HasMeasVersion (volume.restrict B) (fun ω => (dt ω).phi ν z)) :
    HasMeasVersion (volume.restrict B)
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) :=
  (HasMeasVersion.of_param hθ).mul hphi

/-- **The capped gradient `ϑ_z ∇φ*_z`.** -/
theorem hasMeasVersion_trialDPhi {ν : ℕ} {z : Fin d → ℤ}
    (hθ : Measurable fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z)
    (hdphi : HasMeasVersion (volume.restrict B) (fun ω => (dt ω).dphi ν z)) :
    HasMeasVersion (volume.restrict B)
      (fun ω x => trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) :=
  (HasMeasVersion.of_param hθ).smul hdphi

/-- **The capped current `𝐪_z = ϑ_z (f_ν + a_n^{Z,t} ∇φ*_z)`.** -/
theorem hasMeasVersion_trialQ {ν : ℕ} {z : Fin d → ℤ}
    (hθ : Measurable fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z)
    (hdphi : HasMeasVersion (volume.restrict B) (fun ω => (dt ω).dphi ν z))
    (hf : HasMeasVersion (volume.restrict B) (fun ω x => (dt ω).f ν x))
    (hA : HasMeasVersion (volume.restrict B)
      (fun ω x => trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x)) :
    HasMeasVersion (volume.restrict B)
      (fun ω x => trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) :=
  (HasMeasVersion.of_param hθ).smul (hf.add ((hA.matrix_transpose).matVecMul hdphi))

/-- **The average of a measurable random field over a random subset of a fixed set** is
measurable in the parameter. -/
theorem measurable_setAverage_random_on {A : Ω → Set (PDE.Vec d)}
    (hA : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ A q.1}) (hAB : ∀ ω, A ω ⊆ B)
    {F : Ω → PDE.Vec d → ℝ} (hF : HasMeasVersion (volume.restrict B) F) :
    Measurable fun ω => ⨍ x in A ω, F ω x := by
  have h1 := HasMeasVersion.measurable_measure_section (μ := (volume : Measure (PDE.Vec d))) hA
  have h2 := HasMeasVersion.measurable_setIntegral
    (μ := (volume.restrict B : Measure (PDE.Vec d))) hA hF
  have heq : (fun ω => ⨍ x in A ω, F ω x) =
      fun ω => (volume.real (A ω))⁻¹ * ∫ x in A ω, F ω x ∂(volume.restrict B) := by
    funext ω
    rw [setAverage_eq, smul_eq_mul, Measure.restrict_restrict_of_subset (hAB ω)]
  rw [heq]
  exact (h1.ennreal_toReal.inv).mul h2

end IsotropicDrift.Proofs.UpdateMeasStep

end
