/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.LinearData
import IsotropicDrift.Proofs.UpdateMeasStep.Trials

/-!
# The data `v`, `∇v`, `ξ` of the linear correction: terms and sums (Section 11)

The terms of the sums over `i ∈ I_z`, `B_i ⊆ D` in `vLin`, `dvLin`, `xiLin` have measurable versions
(support of `λ_i` and of `∇λ_i` in `B_{6S}(z)`, trials on that ball), and the nested sums over the
listed index sets of the components inside a random hole `D ω` and over the lattice, weighted by
`η_z(x_D)`, are measurable random fields.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- The term `λ_i (φ_z - c_{zi})` of `v`. -/
theorem hasMeasVersion_vTerm {ν : ℕ} {z : Fin d → ℤ} {i : Ω → Label d}
    (hlam : HasMeasVersion volume (fun ω x => lamAnn p (st ω) (i ω) x))
    (hlz : ∀ ω x, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      lamAnn p (st ω) (i ω) x = 0)
    (hmean : Measurable fun ω => meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω))
    (htp : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)) :
    HasMeasVersion volume (fun ω x => lamAnn p (st ω) (i ω) x *
      (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
        meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω))) :=
  hasMeasVersion_of_restrict_of_zero_off (isOpen_trialBall p n ν z).measurableSet hlam
    (htp.sub (HasMeasVersion.of_param hmean)) hlz

/-- The term `(φ_z - c_{zi}) ∇λ_i + λ_i ∇φ_z` of `∇v`. -/
theorem hasMeasVersion_dvTerm {ν : ℕ} {z : Fin d → ℤ} {i : Ω → Label d}
    (hlam : HasMeasVersion volume (fun ω x => lamAnn p (st ω) (i ω) x))
    (hlz : ∀ ω x, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      lamAnn p (st ω) (i ω) x = 0)
    (hmean : Measurable fun ω => meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω))
    (htp : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (htd : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hdlam : HasMeasVersion volume (fun ω x => (dt ω).dlam (i ω) x))
    (hdz : ∀ ω, ∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      (dt ω).dlam (i ω) x = 0) :
    HasMeasVersion volume (fun ω x =>
      (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
        meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω)) • (dt ω).dlam (i ω) x +
      lamAnn p (st ω) (i ω) x • trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) :=
  (hasMeasVersion_ae_zero_off_smul (isOpen_trialBall p n ν z).measurableSet
    (htp.sub (HasMeasVersion.of_param hmean)) hdlam hdz).add
    (hasMeasVersion_of_restrict_of_zero_off (isOpen_trialBall p n ν z).measurableSet hlam htd hlz)

/-- The term `𝐰_{zi} - (φ_z - c_{zi}) a_nᵗ ∇λ_i` of `ξ`. -/
theorem hasMeasVersion_xiTerm {ν : ℕ} {z : Fin d → ℤ} {i : Ω → Label d}
    (hmean : Measurable fun ω => meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω))
    (htp : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hdlam : HasMeasVersion volume (fun ω x => (dt ω).dlam (i ω) x))
    (hdz : ∀ ω, ∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
      (dt ω).dlam (i ω) x = 0)
    (hcoef : HasMeasVersion volume (fun ω x => (st ω).coeff (rl ω) x))
    (hlift : HasMeasVersion volume
      (fun ω x => liftZI p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω) x)) :
    HasMeasVersion volume (fun ω x =>
      liftZI p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω) x -
        (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
          meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (i ω)) •
          matTVec ((st ω).coeff (rl ω) x) ((dt ω).dlam (i ω) x)) := by
  refine hlift.sub (hasMeasVersion_ae_zero_off_smul (isOpen_trialBall p n ν z).measurableSet
    (htp.sub (HasMeasVersion.of_param hmean))
    (hcoef.matrix_transpose.matVecMul hdlam) fun ω => ?_)
  filter_upwards [hdz ω] with x hx hxB
  simp only [matTVec, hx hxB]
  exact Matrix.mulVec_zero _

variable {ν : ℕ} {D : Ω → Hole d} {ι : Type*} [Countable ι]
  {ℓ : (Fin d → ℤ) → ι → Ω → Label d} {S' : (Fin d → ℤ) → Ω → Set ι}

/-- **`v` of the linear correction on a random hole has a measurable version.** -/
theorem hasMeasVersion_vLin
    (hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hrc : Measurable fun ω => (D ω).rootCenter)
    (hl : ∀ z, IsListing (ℓ z) (S' z)
      (fun ω => annInHole p (st ω) (substepScale p n (ν + 1)) z (D ω)))
    (hterm : ∀ z k, HasMeasVersion volume (fun ω : {ω | k ∈ S' z ω} => fun x =>
      lamAnn p (st ω) (ℓ z k ω) x *
        (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
          meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (ℓ z k ω)))) :
    HasMeasVersion volume (fun ω x => vLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) :=
  by
  have hc : ∀ z : Fin d → ℤ, Measurable fun ω =>
      etaPart (st ω) (substepScale p n (ν + 1)) z (D ω).rootCenter := fun z =>
    (hEtaM z).comp (f := fun ω => (ω, (D ω).rootCenter)) (measurable_id.prodMk hrc)
  have h := hasMeasVersion_nestedSum (E := ℝ)
    (fun z ω => etaPart (st ω) (substepScale p n (ν + 1)) z (D ω).rootCenter) hc hl
    (F := fun z i ω x => lamAnn p (st ω) i x *
      (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
        meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z i)) hterm
  refine h.congr fun ω => Filter.Eventually.of_forall fun x => ?_
  simp only [vLin, smul_eq_mul]

/-- **`∇v` of the linear correction on a random hole has a measurable version.** -/
theorem hasMeasVersion_dvLin
    (hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hrc : Measurable fun ω => (D ω).rootCenter)
    (hl : ∀ z, IsListing (ℓ z) (S' z)
      (fun ω => annInHole p (st ω) (substepScale p n (ν + 1)) z (D ω)))
    (hterm : ∀ z k, HasMeasVersion volume (fun ω : {ω | k ∈ S' z ω} => fun x =>
      (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
        meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (ℓ z k ω)) •
          (dt ω).dlam (ℓ z k ω) x +
        lamAnn p (st ω) (ℓ z k ω) x •
          trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)) :
    HasMeasVersion volume (fun ω x => dvLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) :=
  by
  have h := hasMeasVersion_nestedSum (E := PDE.Vec d)
    (fun z ω => etaPart (st ω) (substepScale p n (ν + 1)) z (D ω).rootCenter)
    (fun z => (hEtaM z).comp (f := fun ω => (ω, (D ω).rootCenter)) (measurable_id.prodMk hrc)) hl
    (F := fun z i ω x => (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
        meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z i) • (dt ω).dlam i x +
      lamAnn p (st ω) i x • trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) hterm
  exact h

/-- **`ξ` of the linear correction on a random hole has a measurable version.** -/
theorem hasMeasVersion_xiLin
    (hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hrc : Measurable fun ω => (D ω).rootCenter)
    (hl : ∀ z, IsListing (ℓ z) (S' z)
      (fun ω => annInHole p (st ω) (substepScale p n (ν + 1)) z (D ω)))
    (hterm : ∀ z k, HasMeasVersion volume (fun ω : {ω | k ∈ S' z ω} => fun x =>
      liftZI p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (ℓ z k ω) x -
        (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
          meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (ℓ z k ω)) •
          matTVec ((st ω).coeff (rl ω) x) ((dt ω).dlam (ℓ z k ω) x))) :
    HasMeasVersion volume (fun ω x => xiLin p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) :=
  by
  have h := hasMeasVersion_nestedSum (E := PDE.Vec d)
    (fun z ω => etaPart (st ω) (substepScale p n (ν + 1)) z (D ω).rootCenter)
    (fun z => (hEtaM z).comp (f := fun ω => (ω, (D ω).rootCenter)) (measurable_id.prodMk hrc)) hl
    (F := fun z i ω x => liftZI p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z i x -
        (trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x -
          meanPhiAnn p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z i) •
          matTVec ((st ω).coeff (rl ω) x) ((dt ω).dlam i x)) hterm
  exact h

end IsotropicDrift.Proofs.UpdateMeasStep

end
