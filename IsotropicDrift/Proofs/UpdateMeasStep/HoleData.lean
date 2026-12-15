/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateMeasStep.AnnularStage
public import IsotropicDrift.Proofs.UpdateMeasStep.LinearTerms
import IsotropicDrift.Proofs.UpdateMeasStep.Trials
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve

/-!
# The data of the linear patch on a random hole are measurable (Section 11)

For a random hole `D` with measurable root centre and a measurable listing of the components
`I_z ∩ {B_i ⊆ D}` (`annInHole`; they lie in `I_z`), the data `v`, `∇v`, `ξ` of the linear patch
have measurable versions, given the trials on `B_{6S}(z)`.  This is the datum of the linear patch
(its inputs `F = 𝐠_ν`, `v`, `Dv`, `ξ`).
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- A ball around a point of `I_z` with radius a multiple `c ≤ 1.62` of `b_i` lies in the trial
ball `B_{6S}(z)`. -/
theorem eBall_center_subset_trialBall {st0 : State d} {S : ℝ} (hS : 0 ≤ S) {z : Fin d → ℤ}
    {i : Label d} (hi : i ∈ annIndex p st0 S z) (hb : 0 ≤ i.radius) {c : ℝ} (hc : c ≤ 1.62) :
    eBall i.center (c * i.radius) ⊆ eBall (latticePoint z) (6 * S) := by
  refine ((eBall_subset_eBall (mul_le_mul_of_nonneg_right hc hb)).trans subset_closure).trans
    (hi.2.trans (eBall_subset_eBall (by linarith only [hS])))

variable {ν : ℕ} {D : Ω → Hole d} {ι : Type*} [Countable ι]
  {ℓ : (Fin d → ℤ) → ι → Ω → Label d} {S' : (Fin d → ℤ) → Ω → Set ι}

/-- Annular components inside a hole are components of `I_z`. -/
theorem mem_annIndex_of_mem_annInHole {st0 : State d} {S : ℝ} {z : Fin d → ℤ} {D0 : Hole d}
    {i : Label d} (hi : i ∈ annInHole p st0 S z D0) : i ∈ annIndex p st0 S z := hi.1

/-- **`v` on a random hole, staged.** -/
theorem hasMeasVersion_vLin_stage
    (hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hrc : Measurable fun ω => (D ω).rootCenter)
    (hl : ∀ z, IsListing (ℓ z) (S' z)
      (fun ω => annInHole p (st ω) (substepScale p n (ν + 1)) z (D ω)))
    (htp : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hlam : ∀ z k, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (ℓ z k ω) x))
    (hlsupp : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z →
        ∀ x, x ∉ eBall i.center (1.39 * i.radius) → lamAnn p (st ω) i x = 0)
    (hrad : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z → 0 < i.radius)
    (hAV : ∀ z k, MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ clearA (ℓ z k q.1).center (ℓ z k q.1).radius ∩ Vext p (st q.1).labels}) :
    HasMeasVersion volume (fun ω x => vLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) := by
  have hS := substepScale_pos p n (ν + 1)
  refine hasMeasVersion_vLin p n hEtaM hrc hl fun z k => ?_
  have hmem : ∀ ω : {ω | k ∈ S' z ω}, ℓ z k ω.1 ∈ annIndex p (st ω.1)
      (substepScale p n (ν + 1)) z := fun ω => by
    have : ℓ z k ω.1 ∈ annInHole p (st ω.1) (substepScale p n (ν + 1)) z (D ω.1) := by
      rw [← (hl z).image_eq ω.1]; exact ⟨k, ω.2, rfl⟩
    exact this.1
  have hmean : Measurable fun ω : {ω | k ∈ S' z ω} =>
      meanPhiAnn p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν z (ℓ z k ω.1) :=
    measurable_meanPhiAnn p n (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1)
      ((hAV z k).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun ω => inter_subset_left.trans (clearA_subset_trialBall p hS.le (hmem ω)))
      ((htp z).subtype _)
  refine hasMeasVersion_vTerm p n (st := fun ω : {ω | k ∈ S' z ω} => st ω.1)
    (dt := fun ω : {ω | k ∈ S' z ω} => dt ω.1) (rl := fun ω : {ω | k ∈ S' z ω} => rl ω.1)
    (Pm := fun ω : {ω | k ∈ S' z ω} => Pm ω.1) (sg := fun ω : {ω | k ∈ S' z ω} => sg ω.1)
    (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1) ((hlam z k).subtype _) (fun ω x hx => ?_) hmean
    ((htp z).subtype _)
  exact hlsupp ω.1 z _ (hmem ω) x fun hx' => hx
    (eBall_center_subset_trialBall p hS.le (hmem ω) (hrad ω.1 z _ (hmem ω)).le
      (by norm_num : (1.39 : ℝ) ≤ 1.62) hx')

omit [Countable ι] in
/-- The listed components of `D` lie in `I_z`, on the event of the index. -/
theorem listed_mem_annIndex_of_annInHole {st : Ω → State d} {S : ℝ} {z : Fin d → ℤ}
    {D : Ω → Hole d} {ℓ' : ι → Ω → Label d} {Sl : Ω → Set ι}
    (hl : IsListing ℓ' Sl (fun ω => annInHole p (st ω) S z (D ω))) {k : ι}
    (ω : {ω | k ∈ Sl ω}) : ℓ' k ω.1 ∈ annIndex p (st ω.1) S z := by
  have : ℓ' k ω.1 ∈ annInHole p (st ω.1) S z (D ω.1) := by
    rw [← hl.image_eq ω.1]; exact ⟨k, ω.2, rfl⟩
  exact this.1

/-- `λ_i` vanishes off the trial ball `B_{6S}(z)` for `i ∈ I_z`. -/
theorem lamAnn_eq_zero_off_trialBall {st0 : State d} {S : ℝ} (hS : 0 ≤ S) {z : Fin d → ℤ}
    {i : Label d} (hi : i ∈ annIndex p st0 S z) (hb : 0 < i.radius)
    (hsupp : ∀ x, x ∉ eBall i.center (1.39 * i.radius) → lamAnn p st0 i x = 0) {x : PDE.Vec d}
    (hx : x ∉ eBall (latticePoint z) (6 * S)) : lamAnn p st0 i x = 0 :=
  hsupp x fun hx' => hx (eBall_center_subset_trialBall p hS hi hb.le
    (by norm_num : (1.39 : ℝ) ≤ 1.62) hx')

/-- `∇λ_i` vanishes a.e. off the trial ball `B_{6S}(z)` for `i ∈ I_z`. -/
theorem dlam_ae_eq_zero_off_trialBall {st0 : State d} {S : ℝ} (hS : 0 ≤ S) {z : Fin d → ℤ}
    {i : Label d} {dat : UpdateData d} (hi : i ∈ annIndex p st0 S z) (hb : 0 < i.radius)
    (hsupp : ∀ x, x ∉ eBall i.center (1.39 * i.radius) → lamAnn p st0 i x = 0)
    (hdlam : VecMemLp ⊤ Set.univ (dat.dlam i) ∧
      PDE.HasWeakGradientOn Set.univ (lamAnn p st0 i) (dat.dlam i)) :
    ∀ᵐ x ∂volume, x ∉ eBall (latticePoint z) (6 * S) → dat.dlam i x = 0 := by
  have h := ae_dlam_eq_zero_off_ball p hb hsupp hdlam
  filter_upwards [h] with x hx hxB
  exact hx fun hx' => hxB (eBall_center_subset_trialBall p hS hi hb.le
    (by norm_num : (1.4 : ℝ) ≤ 1.62) hx')

/-- **`∇v` on a random hole, staged.** -/
theorem hasMeasVersion_dvLin_stage
    (hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hrc : Measurable fun ω => (D ω).rootCenter)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    (hl : ∀ z, IsListing (ℓ z) (S' z)
      (fun ω => annInHole p (st ω) (substepScale p n (ν + 1)) z (D ω)))
    (htp : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (htd : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialDPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hlam : ∀ z k, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (ℓ z k ω) x))
    (hlsupp : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z →
        ∀ x, x ∉ eBall i.center (1.39 * i.radius) → lamAnn p (st ω) i x = 0)
    (hrad : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z → 0 < i.radius)
    (hAV : ∀ z k, MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ clearA (ℓ z k q.1).center (ℓ z k q.1).radius ∩ Vext p (st q.1).labels}) :
    HasMeasVersion volume (fun ω x => dvLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) := by
  have hS := substepScale_pos p n (ν + 1)
  refine hasMeasVersion_dvLin p n hEtaM hrc hl fun z k => ?_
  have hmem : ∀ ω : {ω | k ∈ S' z ω}, ℓ z k ω.1 ∈ annIndex p (st ω.1)
      (substepScale p n (ν + 1)) z := fun ω => listed_mem_annIndex_of_annInHole p (hl z) ω
  have hmean : Measurable fun ω : {ω | k ∈ S' z ω} =>
      meanPhiAnn p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν z (ℓ z k ω.1) :=
    measurable_meanPhiAnn p n (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1)
      ((hAV z k).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun ω => inter_subset_left.trans (clearA_subset_trialBall p hS.le (hmem ω)))
      ((htp z).subtype _)
  have hdl : HasMeasVersion volume
      (fun ω : {ω | k ∈ S' z ω} => fun x => (dt ω.1).dlam (ℓ z k ω.1) x) :=
    hasMeasVersion_dlam p (st := fun ω : {ω | k ∈ S' z ω} => st ω.1)
      (dt := fun ω : {ω | k ∈ S' z ω} => dt ω.1) (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1)
      ((hlam z k).subtype _) (fun ω => (hdat ω.1).2.2.1 (ℓ z k ω.1) (hmem ω).1)
  exact hasMeasVersion_dvTerm p n (st := fun ω : {ω | k ∈ S' z ω} => st ω.1)
    (dt := fun ω : {ω | k ∈ S' z ω} => dt ω.1) (rl := fun ω : {ω | k ∈ S' z ω} => rl ω.1)
    (Pm := fun ω : {ω | k ∈ S' z ω} => Pm ω.1) (sg := fun ω : {ω | k ∈ S' z ω} => sg ω.1)
    (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1) ((hlam z k).subtype _)
    (fun ω x hx => lamAnn_eq_zero_off_trialBall p hS.le (hmem ω) (hrad ω.1 z _ (hmem ω))
      (hlsupp ω.1 z _ (hmem ω)) hx) hmean ((htp z).subtype _) ((htd z).subtype _) hdl
    (fun ω => dlam_ae_eq_zero_off_trialBall p hS.le (hmem ω) (hrad ω.1 z _ (hmem ω))
      (hlsupp ω.1 z _ (hmem ω)) ((hdat ω.1).2.2.1 _ (hmem ω).1))

variable {κ : KitConstants d}

/-- **`ξ` on a random hole, staged.** -/
theorem hasMeasVersion_xiLin_stage (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hd : 0 < d)
    (hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x))
    (hrc : Measurable fun ω => (D ω).rootCenter)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    (hl : ∀ z, IsListing (ℓ z) (S' z)
      (fun ω => annInHole p (st ω) (substepScale p n (ν + 1)) z (D ω)))
    (htp : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialPhi p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hq : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x))
    (hcoef : HasMeasVersion volume (fun ω x => (st ω).coeff (rl ω) x))
    (hlam : ∀ z k, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (ℓ z k ω) x))
    (hlsupp : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z →
        ∀ x, x ∉ eBall i.center (1.39 * i.radius) → lamAnn p (st ω) i x = 0)
    (hrad : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z → 0 < i.radius)
    (hAV : ∀ z k, MeasurableSet {q : Ω × PDE.Vec d |
      q.2 ∈ clearA (ℓ z k q.1).center (ℓ z k q.1).radius ∩ Vext p (st q.1).labels})
    (hic : ∀ z k, Measurable fun ω => (ℓ z k ω).center)
    (hir : ∀ z k, Measurable fun ω => (ℓ z k ω).radius)
    (hig : ∀ z k, Measurable fun ω => (ℓ z k ω).generation)
    (hOld : Measurable[_, ballsSigma] fun ω => oldBalls p (st ω).labels)
    (hfix : ∀ ω, IsFixedObstacleBalls p n (oldBalls p (st ω).labels))
    (hdom : ∀ ω z k, k ∈ S' z ω →
      ClearHyp p n (oldBalls p (st ω).labels) (ℓ z k ω).center (ℓ z k ω).radius
        (ℓ z k ω).generation ∧
      ClearDomain (obstacleSet (oldBalls p (st ω).labels)) (ℓ z k ω).center (ℓ z k ω).radius
        (fun y => PDE.vecDot ((dt ω).dlam (ℓ z k ω) y)
          (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y)))
    (hAK : ∀ z k, MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ clearA (ℓ z k q.1).center
      (ℓ z k q.1).radius \ obstacleSet (oldBalls p (st q.1).labels)}) :
    HasMeasVersion volume (fun ω x => xiLin p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) := by
  have hS := substepScale_pos p n (ν + 1)
  refine hasMeasVersion_xiLin p kit n hEtaM hrc hl fun z k => ?_
  have hmem : ∀ ω : {ω | k ∈ S' z ω}, ℓ z k ω.1 ∈ annIndex p (st ω.1)
      (substepScale p n (ν + 1)) z := fun ω => listed_mem_annIndex_of_annInHole p (hl z) ω
  have hmean : Measurable fun ω : {ω | k ∈ S' z ω} =>
      meanPhiAnn p (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν z (ℓ z k ω.1) :=
    measurable_meanPhiAnn p n (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1)
      ((hAV z k).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun ω => inter_subset_left.trans (clearA_subset_trialBall p hS.le (hmem ω)))
      ((htp z).subtype _)
  have hdl : HasMeasVersion volume
      (fun ω : {ω | k ∈ S' z ω} => fun x => (dt ω.1).dlam (ℓ z k ω.1) x) :=
    hasMeasVersion_dlam p (st := fun ω : {ω | k ∈ S' z ω} => st ω.1)
      (dt := fun ω : {ω | k ∈ S' z ω} => dt ω.1) (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1)
      ((hlam z k).subtype _) (fun ω => (hdat ω.1).2.2.1 (ℓ z k ω.1) (hmem ω).1)
  have hlift : HasMeasVersion volume (fun ω : {ω | k ∈ S' z ω} => fun x =>
      liftZI p kit (dt ω.1) n (sg ω.1) (Pm ω.1) (st ω.1) (rl ω.1) ν z (ℓ z k ω.1) x) :=
    hasMeasVersion_liftZI p kit n hKit hstand hd (st := fun ω : {ω | k ∈ S' z ω} => st ω.1)
      (rl := fun ω : {ω | k ∈ S' z ω} => rl ω.1) (Pm := fun ω : {ω | k ∈ S' z ω} => Pm ω.1)
      (sg := fun ω : {ω | k ∈ S' z ω} => sg ω.1) (dt := fun ω : {ω | k ∈ S' z ω} => dt ω.1)
      (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1)
      ((hic z k).comp measurable_subtype_coe) ((hir z k).comp measurable_subtype_coe)
      ((hig z k).comp measurable_subtype_coe) (hOld.comp measurable_subtype_coe)
      (fun ω => hfix ω.1) (fun ω => (hdom ω.1 z k ω.2).1) (fun ω => (hdom ω.1 z k ω.2).2)
      ((hAK z k).preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun ω => sdiff_subset.trans (clearA_subset_trialBall p hS.le (hmem ω))) hdl
      ((hq z).subtype _)
  exact hasMeasVersion_xiTerm p kit n (st := fun ω : {ω | k ∈ S' z ω} => st ω.1)
    (dt := fun ω : {ω | k ∈ S' z ω} => dt ω.1) (rl := fun ω : {ω | k ∈ S' z ω} => rl ω.1)
    (Pm := fun ω : {ω | k ∈ S' z ω} => Pm ω.1) (sg := fun ω : {ω | k ∈ S' z ω} => sg ω.1)
    (i := fun ω : {ω | k ∈ S' z ω} => ℓ z k ω.1) hmean ((htp z).subtype _) hdl
    (fun ω => dlam_ae_eq_zero_off_trialBall p hS.le (hmem ω) (hrad ω.1 z _ (hmem ω))
      (hlsupp ω.1 z _ (hmem ω)) ((hdat ω.1).2.2.1 _ (hmem ω).1))
    (hcoef.subtype _) hlift

end IsotropicDrift.Proofs.UpdateMeasStep

end
