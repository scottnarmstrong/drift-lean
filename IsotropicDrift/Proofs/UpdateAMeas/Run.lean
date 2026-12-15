/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Proofs.UpdateAMeas.Mask
import IsotropicDrift.Proofs.UpdateAMeas.Recursion
import IsotropicDrift.Proofs.UpdateAMeas.Patch
import IsotropicDrift.Proofs.UpdateAClose.Main
import IsotropicDrift.Proofs.UpdateSubstepLocal.Passing
import IsotropicDrift.Proofs.UpdateLifts.GNuLocal
import IsotropicDrift.Proofs.UpdateCovariance.State
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig
import IsotropicDrift.Proofs.UpdateMeasStep.RunInputs
import IsotropicDrift.Proofs.RecordsBorelGroups.RunData
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.Probability.GoodTails

/-!
# The update of a run is measurable (Section 11; Section 6)

`uam_run_measurable`: by strong induction on the stage `n`, for a run through stage `n` with the
induction hypothesis and the update relation of step `n`: the local integrals of the updated pair
are measurable for `F_{m_{n+1}}(ℝ^d)` and the updated pair is local with reach `9 r_{n+1}`; every
substep residual `f_ν = run.subResid n · ν`, `ν ≤ n_sub`, and the points of the mask `𝒫_n^-` are
measurable for `F_{m_n}(ℝ^d)`.  The mask reads the updated pairs of the earlier stages only, whose
locality is the induction.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasurable
  IsotropicDrift.Proofs.RecordsBorelGroups PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateAMeas

variable {d : ℕ}

/-- The mask of a run is open when the stage labels form an admissible hierarchy. -/
private theorem uam_isOpen_mask {p : ConstructionParams d} {kit : Kit d} {κ : KitConstants d}
    (F : SubLocScales κ p kit) {run : Run d} {n : ℕ} {ω : Realization d}
    (hadm : IsAdmissibleHierarchy p.S n (run.state n ω).labels) :
    IsOpen ((RepairCtx.ofRun p (good p kit run) run ω).mask n) :=
  UpdateCovariance.updCov_isOpen_mask (RepairCtx.ofRun p (good p kit run) run ω) n fun D hD =>
    ((F.geom n (run.state n ω) hadm).hole D hD).1

/-- The facts about stage `n` of a run along the realization space, for every `σ`-algebra
`F_M(ℝ^d)` with `m_n ≤ M`, from the induction hypothesis at `n` and a measurable listing of the
balls whose regions make up the mask. -/
private theorem uam_run_data {p : ConstructionParams d} {kit : Kit d} {κ : KitConstants d}
    (F : SubLocScales κ p kit) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hgeom : ∀ {Ω : Type} [MeasurableSpace Ω] (p' : ConstructionParams d) (n : ℕ)
      (st : Ω → State d), (∀ ω, IsAdmissibleHierarchy p.S n (st ω).labels) →
      Measurable[_, configSigma (Label d)] (fun ω => (st ω).labels) → UamGeom p' n st)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {X : Ω₀ → Realization d} {run : Run d}
    {n : ℕ} (hd : 0 < d) (hRun : IsRunUpTo p kit P X run n)
    (hI : InductionHypothesis p kit P X run n) {c : ℕ → RealSpace d p.Lam → Vec d}
    {r : ℕ → RealSpace d p.Lam → ℝ} {A : RealSpace d p.Lam → Set ℕ}
    (hc : ∀ j, Measurable[realSigmaOn p.Lam (p.S.m n) univ] (c j))
    (hr : ∀ j, Measurable[realSigmaOn p.Lam (p.S.m n) univ] (r j))
    (hA : ∀ j, MeasurableSet[realSigmaOn p.Lam (p.S.m n) univ] {ω | j ∈ A ω})
    (hmaskeq : ∀ ω : RealSpace d p.Lam,
      (RepairCtx.ofRun p (good p kit run) run ω.1).mask n =
        ⋃ j ∈ A ω, region (holes p (run.state n ω.1).labels) (eBall (c j ω) (r j ω)))
    {M : ℕ} (hM : p.S.m n ≤ M) :
    let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam M univ
    UamGeom p n (fun ω : RealSpace d p.Lam => run.state n ω.1) ∧
      UamData p n (fun ω : RealSpace d p.Lam => ω.1) (fun ω => run.state n ω.1)
        (fun ω => (RepairCtx.ofRun p (good p kit run) run ω.1).mask n)
        (fun _ => run.sigma n) := by
  let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam M univ
  have hle : realSigmaOn (d := d) p.Lam (p.S.m n) univ ≤ realSigmaOn p.Lam M univ :=
    realSigmaOn_le_realSigmaOn hM Subset.rfl
  have hst : IsLocalState p.Lam (p.S.m n) (12 * p.S.r n) (run.state n) := hI.h1_state.1
  have hrep : ∀ ω : RealSpace d p.Lam, (run.state n ω.1).fields.IsRepresentative := fun ω =>
    hRun.state_representative n le_rfl ω.1
  have hid : Measurable[(inferInstance : MeasurableSpace (RealSpace d p.Lam)),
      realSigmaOn p.Lam M univ] (fun ω : RealSpace d p.Lam => ω) := measurable_id
  have hadm : ∀ ω : RealSpace d p.Lam,
      IsAdmissibleHierarchy p.S n (run.state n ω.1).labels := fun ω => (hI.h2 ω.1 ω.2).1
  have hlab : Measurable[_, configSigma (Label d)]
      (fun ω : RealSpace d p.Lam => (run.state n ω.1).labels) :=
    measurable_labels_configSigma hst hM fun ω β hβ => ((hadm ω).1.1 β hβ).1
  have G : UamGeom p n (fun ω : RealSpace d p.Lam => run.state n ω.1) :=
    hgeom p n _ hadm hlab
  -- the mask
  have hPo : ∀ ω : RealSpace d p.Lam,
      IsOpen ((RepairCtx.ofRun p (good p kit run) run ω.1).mask n) := fun ω =>
    uam_isOpen_mask F (hadm ω)
  have hPg : MeasurableSet {q : RealSpace d p.Lam × Vec d |
      q.2 ∈ (RepairCtx.ofRun p (good p kit run) run q.1.1).mask n} := by
    obtain ⟨D, J, H⟩ := G.holes
    have h := uam_measurableSet_graph_regions (Ω := RealSpace d p.Lam) (c := c) (r := r)
      (A := A) (fun j => (hc j).mono hle le_rfl) (fun j => (hr j).mono hle le_rfl)
      (fun j => hle _ (hA j)) (D := D) (SH := J)
      (H := fun ω => holes p (run.state n ω.1).labels)
      H.listing.measurableSet H.listing.image_eq H.center H.radius
      (fun j => (H.carrier j).measurableSet_graph)
    convert h using 1
    ext q
    simp only [mem_ofPred_eq, hmaskeq q.1]
  exact ⟨G,
    { real := fun ω => ω.2
      one_le_lam := hΛ1
      lam_le := hΛ
      sg_meas := measurable_const
      sg_near := fun _ => hI.h3_sigma
      adm := hadm
      rep := hrep
      pos := fun ω => (hI.h3 ω.1 ω.2).2.2.1
      skew := fun ω => (hI.h3 ω.1 ω.2).2.2.2.1
      off := fun ω => (hI.h3 ω.1 ω.2).2.2.2.2
      labels := hlab
      rho := measField_state_rho hst hM hrep hid
      h := measMatField_state_h hst hM hrep hid
      coeff := Proofs.UpdateMeasStep.measMatField_coeff_of_local hst hM hΛ1 hrep hid
      res := measVecField_state_residual hst hM hΛ1 hrep hid hd hM
      a := measMatField_realSpace_a hΛ1 hid
      b0 := measVecField_realSpace_b hid hM
      mask_open := hPo
      mask_graph := hPg }⟩

/-- One step of the induction: the conclusions at stage `n`, given the locality of the updated
pairs of the earlier stages. -/
private theorem uam_run_step (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      (∀ k < n, IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k)) →
      (∀ x : PDE.Vec d, MeasurableSet[realSigmaOn p.Lam (p.S.m n) univ]
        {ω : RealSpace d p.Lam | x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n}) ∧
      (∀ ν ≤ nSub d,
        let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
        MeasVecField (fun (ω : RealSpace d p.Lam) x => run.subResid n ω.1 ν x)) ∧
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values) := by
  refine ((((((forConstructionsK_subLocScales hd).and
    (rbg_forConstructionsK_of_forHierarchyScales (uam_geom hd))).and
    (uam_mask_listing hd)).and
    (rbg_forConstructionsK_of_forHierarchyScales (gNu_memLp_compact hd))).and
    (subLoc_passing_premises hd (linbd_of_run hd) (linreg_of_run hd))).and
    ((rbg_forConstructionsK_of_forHierarchyScales (uam_lin_patch hd)).and
      (rbg_forConstructionsK_of_forHierarchyScales (uam_nl_patch hd)))).mono ?_
  rintro p kit Ω₀ _ P X ⟨⟨⟨⟨⟨⟨hΛ1, hΛ, κ, F⟩, hgeom⟩, hmask⟩, hgNu⟩, hpass⟩, hpl, hpn⟩ run n
    hRun hInd hupd hprev
  have hd0 : 0 < d := by omega
  have hI := hInd n le_rfl
  have hm : p.S.m n ≤ p.S.m (n + 1) := scale_m_mono p (Nat.le_succ n)
  obtain ⟨c, r, A, hc, hr, hA, hmaskeq⟩ := hmask run n hRun hInd hprev
  have hdata : ∀ M, p.S.m n ≤ M →
      let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam M univ
      UamGeom p n (fun ω : RealSpace d p.Lam => run.state n ω.1) ∧
        UamData p n (fun ω : RealSpace d p.Lam => ω.1) (fun ω => run.state n ω.1)
          (fun ω => (RepairCtx.ofRun p (good p kit run) run ω.1).mask n)
          (fun _ => run.sigma n) := fun M hM =>
    uam_run_data F hΛ1 hΛ hgeom hd0 hRun hI hc hr hA hmaskeq hM
  -- the data of `d.update` along the realization space
  have hex : ∀ ω : RealSpace d p.Lam, ∃ dat : UpdateData d,
      IsUpdateData p kit dat n (run.sigma n)
        ((RepairCtx.ofRun p (good p kit run) run ω.1).mask n) (run.state n ω.1) ω.1 ∧
      (run.upd n ω.1).IsRepresentative ∧
      (∀ ν ≤ nSub d, run.subResid n ω.1 ν =ᵐ[volume] dat.f ν) ∧
      (run.upd n ω.1).rho =ᵐ[volume] dat.rhoSeq (n - 8) ∧
      (run.upd n ω.1).h =ᵐ[volume] dat.hSeq (n - 8) ∧
      ∀ g ≤ n - 8, Continuous (dat.rhoSeq g) ∧ Continuous (dat.hSeq g) := by
    intro ω
    obtain ⟨hr', dat, hdat, hf, h1, h2, h3⟩ := hupd ω.1 ω.2
    exact ⟨dat, hdat, hr', hf, h1, h2, h3⟩
  choose dt hdat hurep hf hurho huh hcont using hex
  have hgN : ∀ ν < nSub d, ∀ ω : RealSpace d p.Lam, ∀ K : Set (Vec d), IsCompact K →
      VecMemLp (2 * d : ℕ) K (gNu p kit (dt ω) n (run.sigma n)
        ((RepairCtx.ofRun p (good p kit run) run ω.1).mask n) (run.state n ω.1) ω.1 ν) := by
    intro ν hν ω
    have hmol : MollifierSpec kit.mollifier := by
      rw [F.spec.2.2.2.2.2.2.2.1]
      exact κ.mollifier_spec
    have htr := (hdat ω).2.2.2.2.1 ν hν
    have hadm := (hI.h2 ω.1 ω.2).1
    have hPm : MeasurableSet ((RepairCtx.ofRun p (good p kit run) run ω.1).mask n) :=
      (uam_isOpen_mask F hadm).measurableSet
    exact hgNu p.E p.η p.Lam kit (dt ω) n (run.sigma n)
      ((RepairCtx.ofRun p (good p kit run) run ω.1).mask n) (run.state n ω.1) ω.1 ν hmol
      hadm hΛ1 ω.2 hI.h3_sigma hPm (hRun.state_representative n le_rfl ω.1)
      (hI.h3 ω.1 ω.2).2.2.1 (hI.h3 ω.1 ω.2).2.2.2.1 ((hdat ω).2.2.2.1 ν hν)
      (fun z => (htr.1 z).1) htr.2.1 htr.2.2.1
  refine ⟨fun x => ?_, fun ν hν => ?_, fun U _ _ => ?_⟩
  · let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
    exact Proofs.UpdateMeasStep.measurableSet_mem_graph (hdata _ le_rfl).2.mask_graph x
  · let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
    obtain ⟨G, M⟩ := hdata _ le_rfl
    obtain ⟨D, J, H⟩ := G.holes
    have hsub := uam_substeps_measurable M G F hd0 hdat H fun ν hν hfν j =>
      hpl p.E p.η p.Lam n _ _ _ _ dt κ kit M G F hdat ν hν (hgN ν hν) D J H hfν j
    exact (hsub.1 ν hν).congr fun ω => (hf ω ν hν).symm
  · let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m (n + 1)) univ
    obtain ⟨G, M⟩ := hdata _ hm
    obtain ⟨D, J, H⟩ := G.holes
    have hid : Measurable[(inferInstance : MeasurableSpace (RealSpace d p.Lam)),
        realSigmaOn p.Lam (p.S.m (n + 1)) univ] (fun ω : RealSpace d p.Lam => ω) :=
      measurable_id
    have hb1 := measVecField_realSpace_b hid (le_refl (p.S.m (n + 1)))
    have hmeas := uam_update_measurable M G F hd0 hdat hb1.hasMeasVersion
      (fun ω => run.upd n ω.1) hurep hurho huh hcont H
      (fun ν hν hfν j =>
        hpl p.E p.η p.Lam n _ _ _ _ dt κ kit M G F hdat ν hν (hgN ν hν) D J H hfν j)
      (fun g hg hρ hh j => hpn p.E p.η p.Lam n _ _ _ _ dt κ kit M F hdat hb1 hcont
        (fun ω g' hg' D' hD' hgen => (hpass run n hRun hI ω.1 ω.2 (dt ω) (hdat ω) (hcont ω)
          g' hg' D' hD' hgen).1 1 le_rfl) D J H g hg hρ hh j)
    exact hmeas.2.2 U

/-- **Measurability of the update of a run**, with the locality of the updated pair
(Section 11): the mask `𝒫_n^-` and the substep residuals for `F_{m_n}(ℝ^d)`, the updated pair for
`F_{m_{n+1}}(ℝ^d)`. -/
theorem uam_run_measurable (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
      (∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values)) ∧
      (∀ ν ≤ nSub d,
        let : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
        MeasVecField (fun (ω : RealSpace d p.Lam) x => run.subResid n ω.1 ν x)) ∧
      ∀ x : PDE.Vec d, MeasurableSet[realSigmaOn p.Lam (p.S.m n) univ]
        {ω : RealSpace d p.Lam | x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n} := by
  refine ((uam_run_step hd).and (update_a_local_of_measurable hd)).mono ?_
  rintro p kit Ω₀ _ P X ⟨hstep, hloc⟩ run n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hRun hInd hupd
    -- the updated pairs of the earlier stages are local
    have hprev : ∀ k < n,
        IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k) := fun k hk =>
      (ih k hk (hRun.restrict hk.le) (fun i hi => hInd i (hi.trans hk.le))
        fun ω hω => (hRun.step k hk ω hω).1).1
    obtain ⟨hmk, hres, hU⟩ := hstep run n hRun hInd hupd hprev
    exact ⟨hloc run n hRun hInd hupd hU, hU, hres, hmk⟩

end IsotropicDrift.Proofs.UpdateAMeas

end
