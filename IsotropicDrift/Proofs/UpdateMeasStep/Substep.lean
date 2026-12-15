/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.AnnularStage
public import IsotropicDrift.Proofs.UpdateMeasStep.FNext
public import IsotropicDrift.Proofs.UpdateMeasStep.HoleListing
public import IsotropicDrift.Proofs.UpdateMeasStep.GNu
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UpdateMeasStep.Trials
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Proofs.UpdateMeasStep.CapTheta

/-!
# One substep of `d.update` is measurable (Section 11)

**Theorem `substep_measurable`.**  Let `Ω` be an arbitrary measurable space and let the
realization `rl ω`, the state `st ω`, the mask `Pm ω`, the reference scalar `sg ω` and the data
`dt ω` of one run of `d.update` (`IsUpdateData`, for every `ω`) depend on a parameter.  If the
incoming residual `f_ν` is a measurable random vector field, then so is `f_{ν+1}`, and the
trial currents, the sums `ψ_ν`, `𝐉_ν`, `𝕛_ν` and the field `𝐠_ν` have measurable versions.

The inputs are, per use, the forms proved by the companion modules:

* geometry: the cutoffs `Π`, `η_z`, `λ_i` jointly measurable; the listing of the index
  sets `I_z` and of the holes; graphs of `V_ext`, `A_i ∩ V_ext`, `A_i ∖ 𝒦_n`, of the carriers
  and of the mask; the old balls a measurable configuration;
* the compact correction: the errors `𝓔_{ν,D_j}` of the linear patches have a measurable
  version on the event that `D_j` is selected;
* the update relation: the lift acts on the currents (`ClearHyp`, `ClearDomain`, from the library
  `trial_lift_domain`), the trial coefficient is coercive, the support of `η_z`.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- The conclusions of one substep: the objects needed downstream have measurable versions. -/
structure SubstepOut (ν : ℕ) : Prop where
  /-- `f_{ν+1}` is a measurable random vector field. -/
  f_next : MeasVecField (fun ω x => (dt ω).f (ν + 1) x)
  /-- `ψ_ν`. -/
  psi : HasMeasVersion volume (fun ω x => psiNu p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x)
  /-- `𝐉_ν`. -/
  J : HasMeasVersion volume (fun ω x => jNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x)
  /-- `∇·𝐉_ν`. -/
  divJ : HasMeasVersion volume (fun ω => (dt ω).divJ ν)
  /-- `𝕛_ν`. -/
  jj : HasMeasVersion volume (fun ω x => jjNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x)
  /-- `𝐠_ν`. -/
  g : HasMeasVersion volume (fun ω x => gNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x)
  /-- the cap test `ϑ_z`. -/
  theta : ∀ z : Fin d → ℤ,
    Measurable fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z
  /-- the capped trials on the balls. -/
  trialPhi : ∀ z : Fin d → ℤ,
    HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)
  /-- the capped gradients on the balls. -/
  trialDPhi : ∀ z : Fin d → ℤ,
    HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x)
  /-- `∇η_z`. -/
  deta : ∀ z : Fin d → ℤ, HasMeasVersion volume (fun ω x => (dt ω).deta ν z x)

variable {κ : KitConstants d}

/-- **One substep of `d.update` is measurable.** -/
theorem substep_measurable (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p) (hd : 0 < d)
    {ν : ℕ} (hν : ν < nSub d)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    -- the trial coefficient and the incoming residual
    (hA : MeasMatField (fun ω x => trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x))
    (hcoer : ∀ (z : Fin d → ℤ) ω, ∃ κ M : ℝ, 0 < κ ∧ IsBoundedCoercive
      (fun x => (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x).transpose)
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) κ M)
    (hf : MeasVecField (fun ω x => (dt ω).f ν x))
    (hVext : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Vext p (st q.1).labels})
    (hcut : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Pm q.1 ∪ holeUnion p (st q.1))ᶜ})
    -- the cutoffs
    (hPi : HasMeasVersion volume (fun ω x => piAnn p (st ω) x))
    (hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hsupp : ∀ ω (z : Fin d → ℤ) x,
      x ∉ eBall (latticePoint z) (2 * substepScale p n (ν + 1)) →
        etaPart (st ω) (substepScale p n (ν + 1)) z x = 0)
    -- the listing of the components `I_z` and their geometry
    {ι : Type*} [Countable ι] {ℓ : (Fin d → ℤ) → ι → Ω → Label d} {Sl : (Fin d → ℤ) → Ω → Set ι}
    (hl : ∀ z, IsListing (ℓ z) (Sl z)
      (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z))
    (hlam : ∀ z j, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (ℓ z j ω) x))
    (hic : ∀ z j, Measurable fun ω => (ℓ z j ω).center)
    (hir : ∀ z j, Measurable fun ω => (ℓ z j ω).radius)
    (hig : ∀ z j, Measurable fun ω => (ℓ z j ω).generation)
    (hAV : ∀ z j, MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ clearA (ℓ z j q.1).center (ℓ z j q.1).radius ∩ Vext p (st q.1).labels})
    (hOld : Measurable[_, ballsSigma] fun ω => oldBalls p (st ω).labels)
    (hfix : ∀ ω, IsFixedObstacleBalls p n (oldBalls p (st ω).labels))
    (hdom : ∀ ω z j, j ∈ Sl z ω →
      ClearHyp p n (oldBalls p (st ω).labels) (ℓ z j ω).center (ℓ z j ω).radius
        (ℓ z j ω).generation ∧
      ClearDomain (obstacleSet (oldBalls p (st ω).labels)) (ℓ z j ω).center (ℓ z j ω).radius
        (fun y => PDE.vecDot ((dt ω).dlam (ℓ z j ω) y)
          (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y)))
    (hAK : ∀ z j, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ clearA (ℓ z j q.1).center
      (ℓ z j q.1).radius \ obstacleSet (oldBalls p (st q.1).labels)})
    (hmol : Measurable kit.mollifier)
    -- the holes and the compact corrections
    {ι' : Type*} [Countable ι'] {Dℓ : ι' → Ω → Hole d} {SH : Ω → Set ι'}
    (hlH : IsListing Dℓ SH (fun ω => holes p (st ω).labels))
    (hDo : ∀ j ω, j ∈ SH ω → IsOpen (Dℓ j ω).carrier)
    (hDg : ∀ j, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Dℓ j q.1).carrier})
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hρc : ∀ ω, Continuous (st ω).fields.rho)
    (hE : ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SH ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω)} =>
        fun x => ((dt ω).lin ν (Dℓ j ω)).E x)) :
    SubstepOut p kit n (rl := rl) (st := st) (Pm := Pm) (sg := sg) (dt := dt) ν := by
  have hS := substepScale_pos p n (ν + 1)
  have hEta : ∀ z : Fin d → ℤ, HasMeasVersion volume
      (fun ω x => etaPart (st ω) (substepScale p n (ν + 1)) z x) := fun z =>
    HasMeasVersion.of_measurable (hEtaM z)
  have hsupp6 : ∀ ω (z : Fin d → ℤ) x,
      x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
        etaPart (st ω) (substepScale p n (ν + 1)) z x = 0 := fun ω z x hx =>
    hsupp ω z x fun hx' => hx (eBall_subset_eBall (by linarith only [hS]) hx')
  -- the trials
  have htr : ∀ z : Fin d → ℤ, _ ∧ _ := fun z => hasMeasVersion_trial_fields p kit n hd hν z hdat
    hA hf (hcoer z)
  have hθ : ∀ z : Fin d → ℤ,
      Measurable fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z := fun z =>
    measurable_capTheta p n z (htr z).1 (htr z).2 hf hA hVext
  have htp : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := fun z =>
    hasMeasVersion_trialPhi p n (hθ z) (htr z).1
  have htd : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := fun z =>
    hasMeasVersion_trialDPhi p n (hθ z) (htr z).2
  have hq : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := fun z =>
    hasMeasVersion_trialQ p n (hθ z) (htr z).2 (hf.hasMeasVersion.restrict _)
      (hA.hasMeasVersion.restrict _)
  -- the annular stage
  have hw : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => wPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := fun z =>
    hasMeasVersion_wPhi_stage p n (hl z) hPi (htp z) (hlam z) (hAV z)
  have hJq : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => jQ p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := fun z =>
    hasMeasVersion_jQ_stage p kit n hKit hstand hd hdat (hl z) hPi (hq z) (hlam z) (hic z)
      (hir z) (hig z) hOld hfix (fun ω j hj => hdom ω z j hj) (hAK z)
  have hpsi := hasMeasVersion_psiNu p n hEta hsupp6 hw
  have hJ := hasMeasVersion_jNu p kit n hEta hsupp6 hJq
  have hdiv := hasMeasVersion_divJ p kit n hJ fun ω => ((hdat ω).2.2.2.2.1 ν hν).2.1
  have hdeta : ∀ z : Fin d → ℤ, HasMeasVersion volume (fun ω x => (dt ω).deta ν z x) := fun z =>
    hasMeasVersion_deta p n (hEta z) fun ω => (hdat ω).2.2.2.1 ν hν z
  have hg := hasMeasVersion_gNu p kit n hmol hA.hasMeasVersion
    (fun z => hasMeasVersion_trialPhi_smul_deta p n (htp z) (hdeta z) fun ω =>
      ae_deta_eq_zero_off_ball p n (fun x hx => hsupp ω z x hx) ((hdat ω).2.2.2.1 ν hν z))
    hJ hdiv
  have hjj := hasMeasVersion_jjNu p kit n hJ
  -- the selected holes
  have hlSel := isListing_selectedHoles p n hlH hDo hDg hPo hPg hres hρ hρc
  have hfn := measVecField_fNext p kit n hd hdat hν hEta hθ hf.hasMeasVersion hg hcut hlSel hE
  exact ⟨hfn, hpsi, hJ, hdiv, hjj, hg, hθ, htp, htd, hdeta⟩

end IsotropicDrift.Proofs.UpdateMeasStep

end
