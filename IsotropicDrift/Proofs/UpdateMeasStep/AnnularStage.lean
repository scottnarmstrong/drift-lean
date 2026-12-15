/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.Partition
public import IsotropicDrift.Proofs.UpdateMeasStep.LinearData
public import IsotropicDrift.Proofs.UpdateMeasStep.CapTheta
import IsotropicDrift.Proofs.UpdateMeasStep.GNu
import IsotropicDrift.Proofs.UpdateMeasStep.Trials
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Foundations.MeasFields.Weak

/-!
# The annular stage of a substep for the listed components `I_z` (Section 11)

For the listing `(ℓ, S)` of the index set `I_z` of components of the old obstacle in `B_{4S}(z)`
and for every listed index `j`, on the event `j ∈ S ω` the label `ℓ j ω` is in `I_z`: the annulus
`A_i` lies in `B_{4S}(z) ⊆ B_{6S}(z)`, `∇λ_i` is the weak gradient of `λ_i`, and the terms of `𝒲φ_z`,
`𝒥𝐪_z` are measurable.  The per-index claims are made over the subtype `{ω | j ∈ S ω}` of
parameters; `hasMeasVersion_finsum_mem_listing` glues them.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ)

/-- For `i ∈ I_z`, the annulus `A_i` lies in `B_{4S}(z)`. -/
theorem clearA_subset_of_mem_annIndex {st : State d} {S : ℝ} {z : Fin d → ℤ} {i : Label d}
    (hi : i ∈ annIndex p st S z) : clearA i.center i.radius ⊆ eBall (latticePoint z) (4 * S) :=
  (clearA_subset_closure_eBall i.center i.radius).trans hi.2

/-- For `i ∈ I_z`, `A_i` lies in the ball `B_{6S}(z)` of the trials (`S ≥ 0`). -/
theorem clearA_subset_trialBall {st : State d} {S : ℝ} (hS : 0 ≤ S) {z : Fin d → ℤ} {i : Label d}
    (hi : i ∈ annIndex p st S z) : clearA i.center i.radius ⊆ eBall (latticePoint z) (6 * S) :=
  (clearA_subset_of_mem_annIndex p hi).trans (eBall_subset_eBall (by linarith only [hS]))

/-- **`∇λ_i` has a measurable version** for a random label with the weak-gradient facts of
`IsUpdateData`, given a measurable version of `λ_i`. -/
theorem hasMeasVersion_dlam {st : Ω → State d} {dt : Ω → UpdateData d} {i : Ω → Label d}
    (hlam : HasMeasVersion volume (fun ω x => lamAnn p (st ω) (i ω) x))
    (hd : ∀ ω, VecMemLp ⊤ Set.univ ((dt ω).dlam (i ω)) ∧
      PDE.HasWeakGradientOn Set.univ (lamAnn p (st ω) (i ω)) ((dt ω).dlam (i ω))) :
    HasMeasVersion volume (fun ω x => (dt ω).dlam (i ω) x) := by
  have h := hasMeasVersion_weakGradient (U := Set.univ) isOpen_univ
    (F := fun ω x => lamAnn p (st ω) (i ω) x) (DF := fun ω => (dt ω).dlam (i ω))
    (by rw [Measure.restrict_univ]; exact hlam)
    (fun ω j => (locallyIntegrable_of_vecMemLp_top (hd ω).1 j).locallyIntegrableOn _)
    (fun ω => (hd ω).2)
  rwa [Measure.restrict_univ] at h

/-- The listed label lies in `I_z` on the event of the index. -/
theorem listed_mem_annIndex {ι : Type*} {st : Ω → State d} {S : ℝ} {z : Fin d → ℤ}
    {ℓ : ι → Ω → Label d} {Sl : Ω → Set ι}
    (hl : IsListing ℓ Sl (fun ω => annIndex p (st ω) S z)) {j : ι} (ω : {ω | j ∈ Sl ω}) :
    ℓ j ω.1 ∈ annIndex p (st ω.1) S z := by
  rw [← hl.image_eq ω.1]
  exact ⟨j, ω.2, rfl⟩

variable {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- **`𝒲φ_z` is measurable on the ball**, from the listing of `I_z`. -/
theorem hasMeasVersion_wPhi_stage {ν : ℕ} {z : Fin d → ℤ} {ι : Type*} [Countable ι]
    {ℓ : ι → Ω → Label d} {Sl : Ω → Set ι}
    (hl : IsListing ℓ Sl (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z))
    (hPi : HasMeasVersion volume (fun ω x => piAnn p (st ω) x))
    (htp : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hlam : ∀ j, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (ℓ j ω) x))
    (hAV : ∀ j, MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ clearA (ℓ j q.1).center (ℓ j q.1).radius ∩ Vext p (st q.1).labels}) :
    HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => wPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := by
  have hS := substepScale_pos p n (ν + 1)
  refine hasMeasVersion_wPhi p n hl hPi htp fun j => ?_
  have hmean : Measurable fun ω : {ω | j ∈ Sl ω} =>
      meanPhiAnn p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν z (ℓ j ω.1) :=
    measurable_meanPhiAnn p n (i := fun ω : {ω | j ∈ Sl ω} => ℓ j ω.1)
      ((hAV j).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun ω => inter_subset_left.trans
        (clearA_subset_trialBall p hS.le (listed_mem_annIndex p hl ω)))
      (htp.subtype _)
  exact hasMeasVersion_lamMean p n (hlam j |>.subtype _) hmean

/-- **`𝒥𝐪_z` is measurable on the ball**, from the listing of `I_z`, the Borel clause of the lift
and the domain facts of the lift on the listed components. -/
theorem hasMeasVersion_jQ_stage {κ : KitConstants d} (hKit : LiftSpec κ p kit.lift)
    (hstand : κ.Standing p) (hd : 0 < d) {ν : ℕ} {z : Fin d → ℤ} {ι : Type*} [Countable ι]
    {ℓ : ι → Ω → Label d} {Sl : Ω → Set ι}
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    (hl : IsListing ℓ Sl (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z))
    (hPi : HasMeasVersion volume (fun ω x => piAnn p (st ω) x))
    (hq : HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hlam : ∀ j, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (ℓ j ω) x))
    (hic : ∀ j, Measurable fun ω => (ℓ j ω).center) (hir : ∀ j, Measurable fun ω => (ℓ j ω).radius)
    (hig : ∀ j, Measurable fun ω => (ℓ j ω).generation)
    (hOld : Measurable[_, ballsSigma] fun ω => oldBalls p (st ω).labels)
    (hfix : ∀ ω, IsFixedObstacleBalls p n (oldBalls p (st ω).labels))
    (hdom : ∀ ω j, j ∈ Sl ω →
      ClearHyp p n (oldBalls p (st ω).labels) (ℓ j ω).center (ℓ j ω).radius (ℓ j ω).generation ∧
      ClearDomain (obstacleSet (oldBalls p (st ω).labels)) (ℓ j ω).center (ℓ j ω).radius
        (fun y => PDE.vecDot ((dt ω).dlam (ℓ j ω) y)
          (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y)))
    (hAK : ∀ j, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ clearA (ℓ j q.1).center (ℓ j q.1).radius \
      obstacleSet (oldBalls p (st q.1).labels)}) :
    HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => jQ p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := by
  have hS := substepScale_pos p n (ν + 1)
  refine hasMeasVersion_jQ p kit n hl hPi hq fun j => ?_
  refine HasMeasVersion.restrict ?_ _
  have hdl : HasMeasVersion volume (fun ω : {ω | j ∈ Sl ω} => fun x => (dt ω.1).dlam (ℓ j ω.1) x) :=
    hasMeasVersion_dlam p (st := fun ω : {ω | j ∈ Sl ω} => st ω.1)
      (dt := fun ω : {ω | j ∈ Sl ω} => dt ω.1) (i := fun ω : {ω | j ∈ Sl ω} => ℓ j ω.1)
      ((hlam j).subtype _) (fun ω => (((hdat ω.1).2.2.1 (ℓ j ω.1)
        (listed_mem_annIndex p hl ω).1)))
  exact hasMeasVersion_liftZI p kit n hKit hstand hd (st := fun ω : {ω | j ∈ Sl ω} => st ω.1)
    (rl := fun ω : {ω | j ∈ Sl ω} => rl ω.1) (Pm := fun ω : {ω | j ∈ Sl ω} => Pm ω.1)
    (sg := fun ω : {ω | j ∈ Sl ω} => sg ω.1) (dt := fun ω : {ω | j ∈ Sl ω} => dt ω.1)
    (i := fun ω : {ω | j ∈ Sl ω} => ℓ j ω.1)
    ((hic j).comp measurable_subtype_coe) ((hir j).comp measurable_subtype_coe)
    ((hig j).comp measurable_subtype_coe) (hOld.comp measurable_subtype_coe)
    (fun ω => hfix ω.1) (fun ω => (hdom ω.1 j ω.2).1) (fun ω => (hdom ω.1 j ω.2).2)
    ((hAK j).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
    (fun ω => sdiff_subset.trans
      (clearA_subset_trialBall p hS.le (listed_mem_annIndex p hl ω)))
    hdl (hq.subtype _)

end IsotropicDrift.Proofs.UpdateMeasStep

end
