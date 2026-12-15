/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateD.Main
public import IsotropicDrift.Proofs.UpdateMeasMass.CellMeas
public import IsotropicDrift.Proofs.UpdateMeasMass.CellWindow
public import IsotropicDrift.Proofs.UpdateMeasMass.CellGeometry
import IsotropicDrift.Proofs.UpdateMeasMass.MaskEvent
import IsotropicDrift.Proofs.UpdateMeasMass.Window
import IsotropicDrift.Proofs.UpdateMeasMass.RunLocal
import IsotropicDrift.Foundations.Blackwell.Main
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.UpdateCleanCell.Excess
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.UpdateCovariance.State
import IsotropicDrift.Proofs.UpdateD.Local
import IsotropicDrift.Proofs.UpdateD.CellMassUnique
import IsotropicDrift.Proofs.UpdateConcentration.SubstepTail
import IsotropicDrift.Proofs.UpdateCells.Theorems
import IsotropicDrift.Proofs.UpdateMaskLocal.Main
import IsotropicDrift.Proofs.UpdateMeasGeometry.Assembly
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Foundations.Params.BaseRows

/-!
# The cell masses are Borel on `x_W + 0.4 D_ν □₀` (Section 11)
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.UpdateD

open IsotropicDrift.Proofs IsotropicDrift.Proofs.UpdateMeasMass

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.UpdateConcentration

variable {d : ℕ}

/-- **`hborel` of `update_d_of_inputs`** (Section 11): the cell mass is a Borel function
of `ω_{m_n}` on `x_W + 0.4 D_ν □₀`.  The hypotheses are the measurability
of the residuals `f_ν` (`hfres`) and the measurability of the points of the mask `𝒫_n^-`
(`hmask`: `{ω | x ∈ 𝒫_n^-(ω)}` is `F_{m_n}(ℝ^d)`-measurable). -/
theorem update_d_borel_of_inputs (hd : 3 ≤ d)
    (hfres : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, @Foundations.MeasFields.MeasVecField (RealSpace d p.Lam)
        (realSigmaOn p.Lam (p.S.m n) univ) d (Fin d) (fun ω x => run.subResid n ω.1 ν x))
    (hmask : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ x : PDE.Vec d, @MeasurableSet (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m n) univ)
        {ω | x ∈ (RepairCtx.ofRun p (good p kit run) run ω.1).mask n}) :
    ForConstructionsKC fun C₁ p kit _ _ P X => ∀ run : Run d, ∀ n,
      IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ν < nSub d, ∀ (z k : Fin d → ℤ), ∃ Yh : RealSpace d p.Lam → PDE.Vec d,
        (∀ ω : RealSpace d p.Lam, IsCellMass p kit n ν
          ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
            run ω.1).mask n) (run.state n ω.1) ω.1 (run.subResid n ω.1 ν)
          (cellCenter p n z k) (Yh ω)) ∧
        Measurable[realSigmaOn p.Lam (p.S.m n)
          (cube (cellCenter p n z k) (0.4 * updateRange p C₁ n ν))] Yh := by
  intro κ
  refine ⟨1300 * Real.sqrt d + 30, ?_⟩
  have hC₁ : (0 : ℝ) ≤ 1300 * Real.sqrt d + 30 := by positivity
  have hres := hfres κ
  have hmk := hmask κ
  have hdet := update_subResid_determined_upTo hd κ
  have hsubloc := forConstructionsK_subLocScales hd κ
  obtain ⟨Csol, -, hsol⟩ := UpdateCells.cell_solution_exists_unique hd κ
  obtain ⟨Cgeo, -, hgeo⟩ := cell_geometry hd κ
  have hlistS := UpdateMeasGeometry.updateGeometry_listings.{0} hd
  have hall := hres.and (hmk.and (hdet.and (hsubloc.and (hsol.and (hgeo.and (by
    unfold ForHierarchyScales at hlistS; exact hlistS))))))
  refine eventuallyDim_mono hall ?_
  rintro K E ⟨h1, h2, h3, h4, h5, h6, h7⟩ α hα hαd
  obtain ⟨Q, hQ⟩ := ScaleParameters.eventually_substep_scales K hd hα
  obtain ⟨M₃, hM₃⟩ := eventually_updateRange_le K hd hα hC₁
  obtain ⟨M₄, hM₄⟩ := eventually_cell_scale K hα
  have hS := (h1 α hα hαd).and ((h2 α hα hαd).and ((h3 α hα hαd).and ((h4 α hα hαd).and
    ((h5 α hα hαd).and ((h6 α hα hαd).and (h7 α hα hαd))))))
  unfold EventuallyScales at hS ⊢
  filter_upwards [hS, eventually_ge_atTop (max Q (max M₃ M₄))] with m hS hm
  filter_upwards [hS] with η hS
  intro S hSm Lam hL1 hL2 Ω _ P _ a bs henv hst hell hsc hsy kit hk
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hS S hSm
  intro run n hrun hind hsref hupd ν hν z k
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hresP := H1 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun hind hsref hupd ν hν
  have hmkP := H2 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun hind hsref hupd
  have hdetP := H3 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk run n hrun hind hupd
  obtain ⟨hΛ1, hΛ2, κ', F⟩ := H4 Lam hL1 hL2 Ω P a bs henv hst hell hsc hsy kit hk
  have hsolP := H5 Lam hL1 hL2 kit hk
  obtain ⟨γ, hγ0, hγ1, hgeoP⟩ := H6 Lam hL1 hL2 kit hk
  have hmb : max Q (max M₃ M₄) ≤ p.S.mBase := hSm ▸ hm
  have hπ : PartitionSpec κ.partition := κ.partition_spec
  have hkitpart : kit.partition = κ.partition := hk.2.2.2.2.2.2.2.2
  have hI := hind n le_rfl
  have hrepS : ∀ ω : RealSpace d p.Lam, (run.state n ω.1).fields.IsRepresentative :=
    fun ω => hrun.state_representative n le_rfl ω.1
  have hadmS : ∀ ω : RealSpace d p.Lam, IsAdmissibleHierarchy p.S n (run.state n ω.1).labels :=
    fun ω => (hI.h2 ω.1 ω.2).1
  have hρS : ∀ ω : RealSpace d p.Lam, ∀ x, 0 < (run.state n ω.1).fields.rho x :=
    fun ω => (hI.h3 ω.1 ω.2).2.2.1
  have hskewS : ∀ ω : RealSpace d p.Lam, ∀ x, ((run.state n ω.1).fields.h x).transpose =
      -(run.state n ω.1).fields.h x := fun ω => (hI.h3 ω.1 ω.2).2.2.2.1
  have hmeq : ∀ ω : Realization d, (RepairCtx.ofRun p
      (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False) run ω).mask n =
      (RepairCtx.ofRun p (good p kit run) run ω).mask n := fun ω =>
    maskLoc_truncated_mask_eq p kit run n (fun j _ => good p kit run j) (fun _ _ _ _ => Iff.rfl) ω
  let xW : PDE.Vec d := cellCenter p n z k
  let _mΩ : MeasurableSpace (RealSpace d p.Lam) := realSigmaOn p.Lam (p.S.m n) univ
  have hlab : @Measurable (RealSpace d p.Lam) (Set (Label d)) (realSigmaOn p.Lam (p.S.m n) univ)
      (configSigma (Label d)) (fun ω => (run.state n ω.1).labels) :=
    UpdateMeasurable.measurable_labels_configSigma hI.h1_state.1 le_rfl
      (fun ω β hβ => (((hadmS ω).1.1 β hβ).1))
  have hlist := (H7 p n (fun ω : RealSpace d p.Lam => run.state n ω.1) hadmS hlab).1
  have hopen : ∀ ω : RealSpace d p.Lam, IsOpen ((RepairCtx.ofRun p
      (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False) run ω.1).mask n) := by
    intro ω
    rw [hmeq]
    exact UpdateCovariance.updCov_isOpen_mask _ n fun D hD =>
      ((F.geom n _ (hadmS ω)).hole D hD).1
  have hmaskev : MeasurableSet {ω : RealSpace d p.Lam | Disjoint (cube xW (2 * p.rShifted (n + 1)))
      ((RepairCtx.ofRun p (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False)
        run ω.1).mask n)} :=
    measurableSet_disjoint_of_slices hopen (fun x => by simpa only [hmeq] using hmkP x) _
  have hgap' : ∀ H : Set (Label d), IsAdmissibleHierarchy p.S n H → ∀ β ∈ H, ∀ β' ∈ H,
      β.generation < β'.generation → cRad d * β.radius ≤ γ * (cRad d * β'.radius) :=
    fun H hH => (hgeoP n H hH).1
  have hsize' : ∀ H : Set (Label d), IsAdmissibleHierarchy p.S n H →
      8 * uStar H (cube xW (2 * p.rShifted (n + 1))) ≤ 2 * p.rShifted (n + 1) :=
    fun H hH => ((hgeoP n H hH).2.2 xW).1
  have hsolex : ∀ (ω : RealSpace d p.Lam) (j : Fin d), ∃ (u : PDE.Vec d → ℝ)
      (Du : PDE.Vec d → PDE.Vec d), IsCellSolution p kit n (run.state n ω.1) ω.1 xW j u Du :=
    fun ω j => (hsolP n (run.state n ω.1) ω.1 xW (hadmS ω) ω.2 (hrepS ω) (hρS ω) (hskewS ω) j).1
  obtain ⟨Yh, hYh1, hYh2⟩ := exists_measurable_cellMass (κ := κ') (p := p) (kit := kit) (n := n)
    (by omega) hI.h1_state.1 hΛ1 hrepS hadmS hρS hskewS (g := id) measurable_id hlist F.standing
    F.spec.2.2.2.1 F.spec.2.2.2.2.1 hγ0 hγ1 hgap' xW hsize' hsolex κ.partition_spec hkitpart ν
    (fun ω => (RepairCtx.ofRun p
      (fun j w ω' => if _h : j ≤ n then good p kit run j w ω' else False) run ω).mask n)
    (fun ω => run.subResid n ω ν) (hresP) hmaskev
  refine ⟨Yh, hYh1, ?_⟩
  have hmbQ : Q ≤ p.S.mBase := (le_max_left _ _).trans hmb
  have hmb3 : M₃ ≤ p.S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hmb)
  have hmb4 : M₄ ≤ p.S.mBase := (le_max_right _ _).trans ((le_max_right _ _).trans hmb)
  have hHs : 2 * Real.sqrt d * p.rShifted (n + 1) ≤ substepScale p n ν := hM₄ p rfl rfl hmb4 n ν
  have hsq : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ d by omega)
  have hHpos : 0 < p.rShifted (n + 1) := UpdateConcentration.rShifted_pos p (n + 1)
  have hH : p.rShifted (n + 1) ≤ substepScale p n ν := by nlinarith only [hHs, hsq, hHpos]
  have hrat : ∀ j < ν, 1000 * substepScale p n j ≤ substepScale p n (j + 1) := by
    intro j _
    have h : 1000 ≤ substepScale p n (j + 1) / substepScale p n j :=
      ((hQ p.S hmbQ n).2 j).1
    exact (le_div_iff₀ (substepScale_pos p n j)).mp h
  have hD0 : updateRange p (1300 * Real.sqrt d + 30) n 0 ≤ substepScale p n 1 :=
    hM₃ p rfl rfl hmb3 n 0
  have hN : (1 : ℝ) ≤ (p.S.capN (n + 8) : ℝ) :=
    Nat.one_le_cast.mpr (Construction.capN_pos hd p.S _)
  obtain ⟨hA1, hA2⟩ := window_arith p (ν := ν) (n := n) le_rfl hN hH hrat hD0
  have hVo : IsOpen (cube xW (0.4 * updateRange p (1300 * Real.sqrt d + 30) n ν)) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hrpos : 0 < p.S.r n := radius_pos p n
  have hV1 : thicken (30 * p.S.r n) (thicken (subLocMaskReach p n)
      (cube xW (8 * p.rShifted (n + 1)))) ⊆
      cube xW (0.4 * updateRange p (1300 * Real.sqrt d + 30) n ν) := by
    refine (subLoc_thicken_thicken (by positivity) (subLocMaskReach_nonneg p n) _).trans
      ((thicken_cube_subset xW (by have := subLocMaskReach_nonneg p n; positivity)).trans
        (UpdateCleanCell.cube_mono_side ?_))
    unfold subLocMaskReach
    linarith only [hA1]
  have hV2 : thicken (subLocReach p n ν +
      1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n)
      (eBall xW (3 * substepScale p n ν)) ⊆
      cube xW (0.4 * updateRange p (1300 * Real.sqrt d + 30) n ν) := by
    have hR0 : 0 ≤ subLocReach p n ν + 1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n +
        30 * p.S.r n := by
      have h1 := subLocReach_nonneg p n ν
      have h2 := subLocMaskReach_nonneg p n
      unfold subLocMaskReach at h2
      linarith only [h1, h2, hrpos]
    refine (subLoc_thicken_mono le_rfl (eBall_subset_cube xW _)).trans
      ((thicken_cube_subset xW hR0).trans (UpdateCleanCell.cube_mono_side ?_))
    linarith only [hA2]
  refine measurable_realSigmaOn_of_determined hVo hYh2 fun ω ω' ha hb => ?_
  have hag : SubLocRealAgree (p.S.m n) (cube xW (0.4 * updateRange p (1300 * Real.sqrt d + 30) n ν))
      ω.1 ω'.1 := ⟨ha, hb⟩
  refine cellMass_eq_of_agree F (by omega) hrun hind κ.partition_spec hkitpart
    (fun xW' H hH => ⟨((hgeoP n H hH).2.1), ((hgeoP n H hH).2.2 xW').2⟩)
    (fun U hU hUb hν' ω ω' hag => hdetP U hU hUb ν hν' ω ω' hag) hν.le xW (by linarith only [hHs, substepScale_pos p n ν])
    hV1 hV2 ω ω' hag
    (fun ω j u Du u' Du' h1 h2 => ((hsolP n (run.state n ω.1) ω.1 xW (hadmS ω) ω.2 (hrepS ω)
      (hρS ω) (hskewS ω) j).2 u Du u' Du' h1 h2).2) ?_ ?_
  · have := hYh1 ω
    rwa [hmeq] at this
  · have := hYh1 ω'
    rwa [hmeq] at this

end IsotropicDrift.UpdateD

end
