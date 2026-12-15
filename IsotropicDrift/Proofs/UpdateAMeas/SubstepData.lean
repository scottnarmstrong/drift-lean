/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateAMeas.Facts
public import IsotropicDrift.Proofs.UpdateMeasStep.Substep
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Proofs.UpdateMeasStep.Trials
import IsotropicDrift.Proofs.UpdateMeasStep.HoleData
import IsotropicDrift.Proofs.UpdateMeasGeometry.Sets
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig
import IsotropicDrift.Foundations.UpdatePartition.OldRoots

/-!
# The data of one substep are measurable before the compact correction (Section 11)

The compact corrections of substep `ν` read the field `𝐠_ν` and the data `v`, `∇v`, `ξ` of the
selected holes.  These are measurable as soon as the incoming residual `f_ν` is, with no input
about the corrections of the substep itself (`uam_substep_data`).  This is the order in which the
recursion over the substeps must be run: data, then corrections, then `f_{ν+1}`
(`uam_substep_out`).
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasGeometry IsotropicDrift.Proofs.UpdateMeasStep PDE

namespace IsotropicDrift.Proofs.UpdateAMeas

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {p : ConstructionParams d} {n : ℕ}
  {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d} {κ : KitConstants d} {kit : Kit d}

/-- A listing of a family of labels, from the geometry lemmas. -/
private theorem uam_exists_isListing {α : Type*} [MeasurableSpace α] {A : Ω → Set α}
    (h : HasMeasListing A) :
    ∃ (ℓ : ℕ → Ω → α) (S : Ω → Set ℕ), (∀ j, Measurable (ℓ j)) ∧ IsListing ℓ S A := by
  obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := h
  exact ⟨ℓ, S, hℓ, ⟨hS, hinj, himg⟩⟩

/-- The balls of the old obstacle form a measurable configuration. -/
private theorem uam_measurable_oldBalls (G : UamGeom p n st) :
    Measurable[_, ballsSigma] fun ω => oldBalls p (st ω).labels := by
  rw [Proofs.UpdateMeasurable.ballsSigma_eq_configSigma]
  exact G.oldBalls.measurable_configSigma

/-- The mollifier of an admissible kit is measurable. -/
private theorem uam_measurable_mollifier (F : SubLocScales κ p kit) : Measurable kit.mollifier := by
  rw [F.spec.2.2.2.2.2.2.2.1]
  exact κ.mollifier_spec.1.continuous.measurable

/-- **The lift acts on the currents** (Section 11): the premises of `p.clearing` at every
component of `I_z`, from the update relation. -/
private theorem uam_lift_domain (M : UamData p n rl st Pm sg) (F : SubLocScales κ p kit)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω)) {ν : ℕ}
    (hν : ν < nSub d) (ω : Ω) (z : Fin d → ℤ) {i : Label d}
    (hi : i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z) :
    ClearHyp p n (oldBalls p (st ω).labels) i.center i.radius i.generation ∧
      ClearDomain (obstacleSet (oldBalls p (st ω).labels)) i.center i.radius
        (fun y => vecDot ((dt ω).dlam i y)
          (trialQ p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z y)) := by
  have htr := ((hdat ω).2.2.2.2.1 ν hν).1 z
  have h := F.liftDomain (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z (M.adm ω) (M.real ω)
    M.one_le_lam (M.sg_near ω) (M.mask_open ω).measurableSet (M.rep ω) (M.pos ω) (M.skew ω)
    (hdat ω).2.2.1 ((hdat ω).2.1 ν hν.le) htr.1 htr.2 i hi
  exact ⟨h.1, h.2.1⟩

/-- The trial coefficient is coercive on the balls of the substep. -/
private theorem uam_coercive (M : UamData p n rl st Pm sg) (ν : ℕ) (z : Fin d → ℤ) (ω : Ω) :
    ∃ c C : ℝ, 0 < c ∧ Foundations.RoughDrift.IsBoundedCoercive
      (fun x => (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x).transpose)
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) c C :=
  exists_trialCoeff_isBoundedCoercive p n M.real M.one_le_lam M.sg_pos M.mask_graph M.rep
    M.pos M.skew ν z ω

/-- **The data of the compact corrections of substep `ν`** are measurable as soon as `f_ν` is:
the field `𝐠_ν`, and `v`, `∇v`, `ξ` on every random hole with measurable root centre and listed
carrier. -/
theorem uam_substep_data (M : UamData p n rl st Pm sg) (G : UamGeom p n st)
    (F : SubLocScales κ p kit) (hd : 0 < d)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω)) {ν : ℕ}
    (hν : ν < nSub d) (hf : MeasVecField (fun ω x => (dt ω).f ν x)) :
    HasMeasVersion volume
        (fun ω x => gNu p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν x) ∧
      ∀ D : Ω → Hole d, (Measurable fun ω => (D ω).rootCenter) →
        (HasBallListing fun ω => (D ω).carrier) →
        HasMeasVersion volume
            (fun ω x => vLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) ∧
          HasMeasVersion volume
            (fun ω x => dvLin p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) ∧
          HasMeasVersion volume
            (fun ω x => xiLin p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν (D ω) x) := by
  have hS := substepScale_pos p n (ν + 1)
  have hA := M.meas_trialCoeff
  have hEtaM : ∀ z : Fin d → ℤ, Measurable (Function.uncurry fun ω x =>
      etaPart (st ω) (substepScale p n (ν + 1)) z x) := fun z => G.eta _ z
  have hEta : ∀ z : Fin d → ℤ, HasMeasVersion volume
      (fun ω x => etaPart (st ω) (substepScale p n (ν + 1)) z x) := fun z =>
    HasMeasVersion.of_measurable (hEtaM z)
  have hsupp : ∀ ω (z : Fin d → ℤ) x,
      x ∉ eBall (latticePoint z) (2 * substepScale p n (ν + 1)) →
        etaPart (st ω) (substepScale p n (ν + 1)) z x = 0 := fun ω z x hx =>
    M.eta_support F ν ω z x hx
  have hsupp6 : ∀ ω (z : Fin d → ℤ) x,
      x ∉ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
        etaPart (st ω) (substepScale p n (ν + 1)) z x = 0 := fun ω z x hx =>
    hsupp ω z x fun hx' => hx (eBall_subset_eBall (by linarith only [hS]) hx')
  -- the trials
  have htr : ∀ z : Fin d → ℤ, _ ∧ _ := fun z => hasMeasVersion_trial_fields p kit n hd hν z
    hdat hA hf (uam_coercive M ν z)
  have hθ : ∀ z : Fin d → ℤ,
      Measurable fun ω => capTheta p (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z := fun z =>
    measurable_capTheta p n z (htr z).1 (htr z).2 hf hA G.vext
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
  -- the components `I_z` and their cutoffs
  have hann : ∀ z : Fin d → ℤ, ∃ (ℓ : ℕ → Ω → Label d) (Sl : Ω → Set ℕ),
      (∀ j, Measurable (ℓ j)) ∧
        IsListing ℓ Sl (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z) :=
    fun z => uam_exists_isListing (G.annIndex _ z)
  choose ℓ Sl hℓ hl using hann
  have hlam : ∀ (m : (Fin d → ℤ) → ℕ → Ω → Label d), (∀ z j, Measurable (m z j)) →
      ∀ z j, HasMeasVersion volume (fun ω x => lamAnn p (st ω) (m z j ω) x) :=
    fun m hm z j => HasMeasVersion.of_measurable (G.lam _ (hm z j))
  have hPi : HasMeasVersion volume (fun ω x => piAnn p (st ω) x) :=
    HasMeasVersion.of_measurable G.pi
  have hOld := uam_measurable_oldBalls G
  have hfix : ∀ ω, IsFixedObstacleBalls p n (oldBalls p (st ω).labels) := fun ω =>
    oldBalls_isFixedObstacleBalls p n (st ω) (M.adm ω)
  have hlabel : ∀ (m : Ω → Label d), Measurable m →
      (Measurable fun ω => (m ω).center) ∧ (Measurable fun ω => (m ω).radius) ∧
        Measurable fun ω => (m ω).generation := fun m hm =>
    ⟨measurable_labelCenter.comp hm, measurable_labelRadius.comp hm,
      measurable_labelGeneration.comp hm⟩
  have hAK : ∀ (m : Ω → Label d), Measurable m →
      MeasurableSet {q : Ω × Vec d | q.2 ∈ clearA (m q.1).center (m q.1).radius \
        obstacleSet (oldBalls p (st q.1).labels)} := fun m hm =>
    measurableSet_graph_clearA_diff_obstacle (Bs := fun ω => oldBalls p (st ω).labels)
      G.oldBalls (hlabel m hm).1 (hlabel m hm).2.1
  have hAV : ∀ (m : Ω → Label d), Measurable m →
      MeasurableSet {q : Ω × Vec d | q.2 ∈ clearA (m q.1).center (m q.1).radius ∩
        Vext p (st q.1).labels} := fun m hm =>
    measurableSet_graph_clearA_inter_Vext (H := fun ω => (st ω).labels) G.oldBalls hm
  -- `𝐉_ν`, `∇·𝐉_ν`, `𝐠_ν`
  have hJq : ∀ z : Fin d → ℤ, HasMeasVersion
      (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
      (fun ω x => jQ p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω) ν z x) := fun z =>
    hasMeasVersion_jQ_stage p kit n F.spec.1 F.standing hd hdat (hl z) hPi (hq z)
      (hlam ℓ hℓ z) (fun j => (hlabel _ (hℓ z j)).1) (fun j => (hlabel _ (hℓ z j)).2.1)
      (fun j => (hlabel _ (hℓ z j)).2.2) hOld hfix
      (fun ω j hj => uam_lift_domain M F hdat hν ω z
        (by rw [← (hl z).image_eq ω]; exact ⟨j, hj, rfl⟩))
      (fun j => hAK _ (hℓ z j))
  have hJ := hasMeasVersion_jNu p kit n hEta hsupp6 hJq
  have hdiv := hasMeasVersion_divJ p kit n hJ fun ω => ((hdat ω).2.2.2.2.1 ν hν).2.1
  have hdeta : ∀ z : Fin d → ℤ, HasMeasVersion volume (fun ω x => (dt ω).deta ν z x) := fun z =>
    hasMeasVersion_deta p n (hEta z) fun ω => (hdat ω).2.2.2.1 ν hν z
  have hg := hasMeasVersion_gNu p kit n (uam_measurable_mollifier F) hA.hasMeasVersion
    (fun z => hasMeasVersion_trialPhi_smul_deta p n (htp z) (hdeta z) fun ω =>
      ae_deta_eq_zero_off_ball p n (fun x hx => hsupp ω z x hx) ((hdat ω).2.2.2.1 ν hν z))
    hJ hdiv
  refine ⟨hg, fun D hrc hcar => ?_⟩
  -- the components inside the hole
  have hin : ∀ z : Fin d → ℤ, ∃ (m : ℕ → Ω → Label d) (S' : Ω → Set ℕ),
      (∀ j, Measurable (m j)) ∧
        IsListing m S' (fun ω => annInHole p (st ω) (substepScale p n (ν + 1)) z (D ω)) :=
    fun z => uam_exists_isListing (hasMeasListing_annInHole
      (S := fun _ => substepScale p n (ν + 1)) G.oldRoots measurable_const z hcar)
  choose m S' hm hml using hin
  have hmem : ∀ ω z j, j ∈ S' z ω →
      m z j ω ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z := fun ω z j hj =>
    listed_mem_annIndex_of_annInHole p (hml z) ⟨ω, hj⟩
  have hlsupp : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z →
        ∀ x, x ∉ eBall i.center (1.39 * i.radius) → lamAnn p (st ω) i x = 0 :=
    fun ω z _ hi x hx => M.lam_support F ω z hi x hx
  have hrad : ∀ ω (z : Fin d → ℤ) (i : Label d),
      i ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z → 0 < i.radius :=
    fun ω z _ hi => M.ann_radius F ω z hi
  refine ⟨?_, ?_, ?_⟩
  · exact hasMeasVersion_vLin_stage p n hEtaM hrc hml htp (hlam m hm) hlsupp hrad
      (fun z k => hAV _ (hm z k))
  · exact hasMeasVersion_dvLin_stage p kit n hEtaM hrc hdat hml htp htd (hlam m hm) hlsupp
      hrad (fun z k => hAV _ (hm z k))
  · exact hasMeasVersion_xiLin_stage p kit n F.spec.1 F.standing hd hEtaM hrc hdat hml htp hq
      M.coeff.hasMeasVersion (hlam m hm) hlsupp hrad (fun z k => hAV _ (hm z k))
      (fun z k => (hlabel _ (hm z k)).1) (fun z k => (hlabel _ (hm z k)).2.1)
      (fun z k => (hlabel _ (hm z k)).2.2) hOld hfix
      (fun ω z k hk => uam_lift_domain M F hdat hν ω z (hmem ω z k hk))
      (fun z k => hAK _ (hm z k))

/-- **One substep**: from `f_ν` and the errors `𝓔_{ν,D}` of the selected holes to `f_{ν+1}` and the
other outputs of the substep. -/
theorem uam_substep_out (M : UamData p n rl st Pm sg) (G : UamGeom p n st)
    (F : SubLocScales κ p kit) (hd : 0 < d)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω)) {ν : ℕ}
    (hν : ν < nSub d) (hf : MeasVecField (fun ω x => (dt ω).f ν x))
    {D : ℕ → Ω → Hole d} {J : Ω → Set ℕ}
    (hl : IsListing D J (fun ω => holes p (st ω).labels))
    (hcar : ∀ j, HasBallListing fun ω => (D j ω).carrier)
    (hE : ∀ j, HasMeasVersion volume
      (fun ω : {ω | j ∈ J ω ∧ IsSelectedHole p n (Pm ω) (st ω) (rl ω) (D j ω)} =>
        fun x => ((dt ω).lin ν (D j ω)).E x)) :
    SubstepOut p kit n (rl := rl) (st := st) (Pm := Pm) (sg := sg) (dt := dt) ν := by
  have hann : ∀ z : Fin d → ℤ, ∃ (ℓ : ℕ → Ω → Label d) (Sl : Ω → Set ℕ),
      (∀ j, Measurable (ℓ j)) ∧
        IsListing ℓ Sl (fun ω => annIndex p (st ω) (substepScale p n (ν + 1)) z) :=
    fun z => uam_exists_isListing (G.annIndex _ z)
  choose ℓ Sl hℓ hlℓ using hann
  have hmem : ∀ ω z j, j ∈ Sl z ω →
      ℓ z j ω ∈ annIndex p (st ω) (substepScale p n (ν + 1)) z := fun ω z j hj => by
    rw [← (hlℓ z).image_eq ω]
    exact ⟨j, hj, rfl⟩
  exact substep_measurable p kit n F.spec.1 F.standing hd hν hdat M.meas_trialCoeff
    (fun z ω => uam_coercive M ν z ω) hf G.vext (M.cut_graph G)
    (HasMeasVersion.of_measurable G.pi) (fun z => G.eta _ z)
    (fun ω z x hx => M.eta_support F ν ω z x hx) hlℓ
    (fun z j => HasMeasVersion.of_measurable (G.lam _ (hℓ z j)))
    (fun z j => measurable_labelCenter.comp (hℓ z j))
    (fun z j => measurable_labelRadius.comp (hℓ z j))
    (fun z j => measurable_labelGeneration.comp (hℓ z j))
    (fun z j => measurableSet_graph_clearA_inter_Vext (H := fun ω => (st ω).labels) G.oldBalls
      (hℓ z j))
    (uam_measurable_oldBalls G)
    (fun ω => oldBalls_isFixedObstacleBalls p n (st ω) (M.adm ω))
    (fun ω z j hj => uam_lift_domain M F hdat hν ω z (hmem ω z j hj))
    (fun z j => measurableSet_graph_clearA_diff_obstacle
      (Bs := fun ω => oldBalls p (st ω).labels) G.oldBalls
      (measurable_labelCenter.comp (hℓ z j)) (measurable_labelRadius.comp (hℓ z j)))
    (uam_measurable_mollifier F) hl (fun j ω _ => (hcar j).isOpen ω)
    (fun j => (hcar j).measurableSet_graph) M.mask_open M.mask_graph M.res M.rho M.rho_cont hE

end IsotropicDrift.Proofs.UpdateAMeas

end
