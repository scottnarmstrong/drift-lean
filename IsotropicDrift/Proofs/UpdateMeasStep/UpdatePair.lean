/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.Generations

/-!
# The update pair of `d.update` is a measurable random field pair (Section 11)

**Theorem `update_pair_measurable`.**  Let `Ω` be an arbitrary measurable space and
`rl, st, Pm, sg, dt` the realization, the stage-`n` state, the mask, the reference scalar and the
data of `d.update` (`IsUpdateData` at every `ω`) depending on the parameter, `upd ω` the
continuous representative of the output (`UpdateRel`).  Under the inputs of the companion modules —
the geometry (listings of the labels `I_z`, of the holes; cutoffs; graphs) and the compact
corrections `w, P, 𝓔` on the selected and on the passing holes (measurable versions on the event that
the listed hole is selected, resp. passing of the given generation) — the output pair
`(ρ'_{n+1}, h'_{n+1})` is a measurable random field pair: `MeasField`, jointly measurable in
`(ω, x)` and with measurable local integrals (the hypothesis `hmeas` of
`isLocalFieldPair_of_determined`).  No probability, no uniqueness of the data is used: the
substep solves are measurable for any choice of the a.e.-unique witnesses.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d} {κ : KitConstants d}

/-- **The update pair is a measurable random field pair.** -/
theorem update_pair_measurable (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hd : 0 < d)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    -- the output
    (upd : Ω → FieldPair d) (hrep : ∀ ω, (upd ω).IsRepresentative)
    (hrho : ∀ ω, (upd ω).rho =ᵐ[volume] (dt ω).rhoSeq (n - 8))
    (hh : ∀ ω, (upd ω).h =ᵐ[volume] (dt ω).hSeq (n - 8))
    (hcont : ∀ ω, ∀ g ≤ n - 8, Continuous ((dt ω).rhoSeq g) ∧ Continuous ((dt ω).hSeq g))
    -- the data of the step
    (hA : MeasMatField (fun ω x => trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x))
    (hcoer : ∀ ν (z : Fin d → ℤ) ω, ∃ κ M : ℝ, 0 < κ ∧ IsBoundedCoercive
      (fun x => (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x).transpose)
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) κ M)
    (hres : MeasVecField (fun ω x => (st ω).residual (rl ω) (p.S.m n) x))
    (hρ : MeasField (fun ω x => (st ω).fields.rho x))
    (hρc : ∀ ω, Continuous (st ω).fields.rho)
    (hhst : MeasMatField (fun ω x => (st ω).fields.h x))
    (hVext : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Vext p (st q.1).labels})
    (hcut : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Pm q.1 ∪ holeUnion p (st q.1))ᶜ})
    (hPo : ∀ ω, IsOpen (Pm ω)) (hPg : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hmol : Measurable kit.mollifier)
    (hOld : Measurable[_, ballsSigma] fun ω => oldBalls p (st ω).labels)
    (hfix : ∀ ω, IsFixedObstacleBalls p n (oldBalls p (st ω).labels))
    (hPi : HasMeasVersion volume (fun ω x => piAnn p (st ω) x))
    -- the geometry of the substeps
    (hEtaM : ∀ ν (z : Fin d → ℤ), Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hsupp : ∀ ν ω (z : Fin d → ℤ) x,
      x ∉ eBall (latticePoint z) (2 * substepScale p n (ν + 1)) →
        etaPart (st ω) (substepScale p n (ν + 1)) z x = 0)
    {ι : Type*} [Countable ι] {ℓ : ℕ → (Fin d → ℤ) → ι → Ω → Label d}
    {Sl : ℕ → (Fin d → ℤ) → Ω → Set ι}
    (hl : ∀ ν z, IsListing (ℓ ν z) (Sl ν z)
      (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z))
    (hlam : ∀ ν z j, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (ℓ ν z j ω) x))
    (hic : ∀ ν z j, Measurable fun ω => (ℓ ν z j ω).center)
    (hir : ∀ ν z j, Measurable fun ω => (ℓ ν z j ω).radius)
    (hig : ∀ ν z j, Measurable fun ω => (ℓ ν z j ω).generation)
    (hAV : ∀ ν z j, MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ clearA (ℓ ν z j q.1).center (ℓ ν z j q.1).radius ∩ Vext p (st q.1).labels})
    (hdom : ∀ ν ω z j, j ∈ Sl ν z ω →
      ClearHyp p n (oldBalls p (st ω).labels) (ℓ ν z j ω).center (ℓ ν z j ω).radius
        (ℓ ν z j ω).generation ∧
      ClearDomain (obstacleSet (oldBalls p (st ω).labels)) (ℓ ν z j ω).center
        (ℓ ν z j ω).radius (fun y => PDE.vecDot ((dt ω).dlam (ℓ ν z j ω) y)
          (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y)))
    (hAK : ∀ ν z j, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ clearA (ℓ ν z j q.1).center
      (ℓ ν z j q.1).radius \ obstacleSet (oldBalls p (st q.1).labels)})
    -- the holes
    {ι' : Type*} [Countable ι'] {Dℓ : ι' → Ω → Hole d} {SH : Ω → Set ι'}
    (hlH : IsListing Dℓ SH (fun ω => holes p (st ω).labels))
    (hDo : ∀ j ω, j ∈ SH ω → IsOpen (Dℓ j ω).carrier)
    (hDg : ∀ j, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ (Dℓ j q.1).carrier})
    (hrad : ∀ j, Measurable fun ω => (Dℓ j ω).rootRadius)
    (hgen : ∀ j, Measurable fun ω => holeGen p (st ω).labels (Dℓ j ω))
    (hb0 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m n) x))
    (hb1 : HasMeasVersion volume (fun ω x => (rl ω).b (p.S.m (n + 1)) x))
    -- the compact corrections: linear step on the selected holes
    (hE : ∀ ν < nSub d, ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SH ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω)} =>
        fun x => ((dt ω).lin ν (Dℓ j ω)).E x))
    (hW : ∀ ν < nSub d, ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SH ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω)} =>
        fun x => ((dt ω).lin ν (Dℓ j ω)).w x))
    (hP : ∀ ν < nSub d, ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SH ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω)} =>
        fun x => ((dt ω).lin ν (Dℓ j ω)).P x))
    -- the compact corrections: nonlinear step on the passing holes
    (hWnl : ∀ g < n - 8, ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SH ω ∧ IsPassingHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω) ∧
          holeGen p (st ω).labels (Dℓ j ω) = n - g} =>
        fun x => ((dt ω).nl g (Dℓ j ω)).w x))
    (hPnl : ∀ g < n - 8, ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ SH ω ∧ IsPassingHole p n (Pm ω) (st ω) (rl ω) (Dℓ j ω) ∧
          holeGen p (st ω).labels (Dℓ j ω) = n - g} =>
        fun x => ((dt ω).nl g (Dℓ j ω)).P x)) :
    MeasField (fun ω x => (upd ω).rho x) ∧ MeasMatField (fun ω x => (upd ω).h x) ∧
      Measurable (Function.uncurry fun ω x => (upd ω).rho x) ∧
      Measurable (Function.uncurry fun ω x => (upd ω).h x) ∧
      ∀ U : Set (PDE.Vec d), Measurable fun ω => localIntegrals U (upd ω).values := by
  have hlSel := isListing_selectedHoles p n hlH hDo hDg hPo hPg hres hρ hρc
  have h0 := measVecField_f_zero p kit n hdat hres hcut
  have hsub := measVecField_f_all p kit n h0 fun ν hν hf =>
    substep_measurable p kit n hKit hstand hd hν hdat hA (fun z ω => hcoer ν z ω) hf hVext hcut
      hPi (hEtaM ν) (hsupp ν) (hl ν) (hlam ν) (hic ν) (hir ν) (hig ν) (hAV ν) hOld hfix
      (fun ω z j hj => hdom ν ω z j hj) (hAK ν) hmol hlH hDo hDg hPo hPg hres hρ hρc (hE ν hν)
  have hchi := hasMeasVersion_chiLin p kit n hsub.2 hlSel hW
  have hρ0 := hasMeasVersion_rhoLin p n hchi hρ
  have hh0 := hasMeasVersion_hLin p kit n hsub.2 hlSel hP hchi hhst
  have hPG : ∀ g < n - 8, IsListing Dℓ _ _ := fun g _ =>
    isListing_passingHoles p n g hlH hDo hDg hPo hPg hres hρ hρc hrad hb0 hb1 hgen
  have hloop := hasMeasVersion_genLoop p kit n hdat hρ0 hh0 hPG hWnl hPnl (n - 8) le_rfl
  have hpair := measField_update_pair n upd hcont hrep hrho hh hloop
  exact ⟨hpair.1, hpair.2.1, hpair.2.2.1, hpair.2.2.2,
    fun U => measurable_localIntegrals_update n upd hcont hrep hrho hh hloop U⟩

end IsotropicDrift.Proofs.UpdateMeasStep

end
