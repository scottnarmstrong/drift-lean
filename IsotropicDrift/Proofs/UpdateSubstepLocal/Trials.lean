/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Data
import IsotropicDrift.Proofs.UpdateSubstepLocal.Weak
import IsotropicDrift.Proofs.UpdateLocality.DirichletLocal
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# Locality of the trials of one substep (Section 11)

At two realizations whose inputs and `f_ν` agree within `8.1 S` of a point `w`, `S = s_{ν+1}`,
the trials `φ_z` centred within `2.08 S` of `w` agree on `B_{6S}(z)`, and so do the caps `ϑ_z`,
the capped currents `𝐪_z`, the annular means, the lifts `𝐰_{zi}`, `𝒲 φ_z` and `𝒥 𝐪_z`
("trials on `B_{6S}(z)`, annuli in `B_{4S}(z)`").
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem subLoc_euclid_tri (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  have h := vecEuclideanNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

/-- Points of `A_i` lie in `B_{4S}(z)` for `i ∈ I_z`, and so does the centre of `i`. -/
theorem subLoc_annIndex_geometry {p : ConstructionParams d} {st : State d} {S : ℝ}
    {z : Fin d → ℤ} {i : Label d} (hi : i ∈ annIndex p st S z) (hpos : 0 < i.radius) :
    vecEuclideanNorm (i.center - latticePoint z) < 4 * S ∧
      clearA i.center i.radius ⊆ eBall (latticePoint z) (4 * S) := by
  refine ⟨hi.2 (subset_closure (subLoc_mem_eBall_self _ (by linarith only [hpos]))),
    fun x hx => hi.2 (subset_closure ?_)⟩
  have h := hx.2
  change vecEuclideanNorm (x - i.center) < 1.62 * i.radius
  linarith only [h, hpos]

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {σ : ℝ} {Pm Pm' : Set (Vec d)} {st st' : State d}
  {ω ω' : Realization d} {dat dat' : UpdateData d} {V : Set (Vec d)} {ν : ℕ} {w : Vec d}

include F

theorem substep_scale (hH : IsAdmissibleHierarchy p.S n st.labels) (ν : ℕ) :
    0 < substepScale p n (ν + 1) ∧ 1000 * p.S.r n ≤ substepScale p n (ν + 1) := by
  have h := (F.geom n st hH).scale ν
  refine ⟨lt_of_lt_of_le one_pos h.1, ?_⟩
  linarith only [h.2.1]

/-- **The trials** (Section 11): `φ*_z` and its gradient agree on `B_{6S}(z)`. -/
theorem trial_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1)) :
    dat.phi ν z =ᵐ[volume.restrict
          (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] dat'.phi ν z ∧
      dat.dphi ν z =ᵐ[volume.restrict
          (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))] dat'.dphi ν z := by
  have hS := (F.substep_scale h.side.adm ν).1
  set S := substepScale p n (ν + 1) with hSdef
  set B := eBall (latticePoint z) (6 * S) with hBdef
  have h6 : 0 < 6 * S := by linarith only [hS]
  have hBo : IsOpen B := eBall_isOpen _ _
  have hK := Foundations.HarnackCore.eBall_closure_compact (latticePoint z) h6
  have hBb : Bornology.IsBounded B := hK.isBounded.subset subset_closure
  have hBV : ∀ x ∈ B, x ∈ V := by
    intro x hx
    have h1 : vecEuclideanNorm (x - latticePoint z) < 6 * S := hx
    have h2 := subLoc_euclid_tri x (latticePoint z) w
    exact h.mem (R := 8.1 * S) (by linarith only [h1, h2, hz, hS]) le_rfl
  have hρc := h.side.rep.1
  have hhc := h.side.rep.2.1
  obtain ⟨μ, M, hμ, hA⟩ := trialCoeff_isBoundedCoercive h.side.real h.side.lam h.side.sigma_pos
    h.side.mask hρc hhc h.side.pos h.side.skew hBo hBb
  have hAm : AEStronglyMeasurable (fun x => (trialCoeff σ Pm st ω x).transpose)
      (volume.restrict B) :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable
      ((trialCoeff_measurable_locBdd h.side.real h.side.lam h.side.sigma_pos h.side.mask
        h.side.rep h.side.pos h.side.skew).1.mono_measure Measure.restrict_le_self)
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by have := F.dim; omega)
  have hF : MemVectorL2On B (dat.f ν) := fun i =>
    ((h.side.data.2.1 ν h.lt.le _ hK i).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).mono_exponent hq
  have hAA : ∀ᵐ x ∂volume.restrict B, (trialCoeff σ Pm st ω x).transpose =
      (trialCoeff σ Pm' st' ω' x).transpose := by
    filter_upwards [ae_restrict_of_ae (h.agree.trialCoeff_ae σ),
      ae_restrict_mem hBo.measurableSet] with x hx hxB
    rw [hx (hBV x hxB)]
  have hFF : ∀ᵐ x ∂volume.restrict B, dat.f ν x = dat'.f ν x := by
    filter_upwards [ae_restrict_of_ae h.f, ae_restrict_mem hBo.measurableSet] with x hx hxB
    exact hx (hBV x hxB)
  exact isDirichletSolution_zero_local F.dim hBo hBb hμ hA hAm hF hAA hFF
    (((h.side.data.2.2.2.2.1 ν h.lt).1 z).1) (((h.side'.data.2.2.2.2.1 ν h.lt).1 z).1)

/-- **The cap** `ϑ_z` agrees (Section 11). -/
theorem capTheta_eq (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1)) :
    capTheta p dat n σ Pm st ω ν z = capTheta p dat' n σ Pm' st' ω' ν z := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  obtain ⟨hφ, hdφ⟩ := F.trial_ae h hz
  set S := substepScale p n (ν + 1) with hSdef
  have hsub (c : ℝ) (hc : c ≤ 6) :
      eBall (latticePoint z) (c * S) ⊆ eBall (latticePoint z) (6 * S) := fun x hx => by
    have h1 : vecEuclideanNorm (x - latticePoint z) < c * S := hx
    exact h1.trans_le (mul_le_mul_of_nonneg_right hc hS.le)
  have hmemV (x : Vec d) (hx : x ∈ eBall (latticePoint z) (6 * S)) : x ∈ V := by
    have h1 : vecEuclideanNorm (x - latticePoint z) < 6 * S := hx
    have h2 := subLoc_euclid_tri x (latticePoint z) w
    exact h.mem (R := 8.1 * S) (by linarith only [h1, h2, hz, hS]) le_rfl
  have hf6 : ∀ᵐ x ∂volume.restrict (eBall (latticePoint z) (6 * S)),
      dat.f ν x = dat'.f ν x := by
    filter_upwards [ae_restrict_of_ae h.f,
      ae_restrict_mem (eBall_isOpen _ _).measurableSet] with x hx hxB
    exact hx (hmemV x hxB)
  have e1 : eLpNorm (dat.phi ν z) ⊤ (volume.restrict (eBall (latticePoint z) (2 * S))) =
      eLpNorm (dat'.phi ν z) ⊤ (volume.restrict (eBall (latticePoint z) (2 * S))) :=
    eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (hsub 2 (by norm_num)) hφ)
  have e3 : vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * S)) (dat.f ν) =
      vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * S)) (dat'.f ν) :=
    subLoc_vecAvgLpNorm_congr hf6
  have e2 : vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
        (vecIndicator (Vext p st.labels) (fun x =>
          dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x))) =
      vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * S))
        (vecIndicator (Vext p st'.labels) (fun x =>
          dat'.f ν x + matTVec (trialCoeff σ Pm' st' ω' x) (dat'.dphi ν z x))) := by
    refine subLoc_vecAvgLpNorm_congr ?_
    have h4 := hsub 4 (by norm_num)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h4 hdφ,
      ae_restrict_of_ae_restrict_of_subset h4 hf6,
      ae_restrict_of_ae (h.agree.trialCoeff_ae σ),
      ae_restrict_mem (eBall_isOpen (latticePoint z) (4 * S)).measurableSet] with x h1 h2 h3 hx
    have hx4 : vecEuclideanNorm (x - latticePoint z) < 4 * S := hx
    have hxw := subLoc_euclid_tri x (latticePoint z) w
    have hlab : SubLocLabels st.labels st'.labels x (5 * p.S.r n) :=
      h.labelsAt (R := 6.08 * S) (by linarith only [hx4, hxw, hz])
        (by linarith only [hSr, hr, hS])
    have hV : x ∈ Vext p st.labels ↔ x ∈ Vext p st'.labels :=
      ⟨F.mem_Vext_transfer h.side.adm h.side'.adm hlab le_rfl,
        F.mem_Vext_transfer h.side'.adm h.side.adm hlab.symm le_rfl⟩
    unfold vecIndicator
    by_cases hxV : x ∈ Vext p st.labels
    · rw [ite_eq_left hxV, ite_eq_left (hV.mp hxV)]
      dsimp only
      rw [h1, h2, h3 (hmemV x (h4 hx))]
    · rw [ite_eq_right hxV, ite_eq_right (fun h' => hxV (hV.mpr h'))]
  unfold capTheta
  simp only [← hSdef, e1, e2, e3]

/-- `φ_z`, `∇φ_z` and `𝐪_z` agree on `B_{6S}(z)`. -/
theorem trialFields_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall (latticePoint z) (6 * substepScale p n (ν + 1)) →
        trialPhi p dat n σ Pm st ω ν z x = trialPhi p dat' n σ Pm' st' ω' ν z x ∧
        trialDPhi p dat n σ Pm st ω ν z x = trialDPhi p dat' n σ Pm' st' ω' ν z x ∧
        trialQ p dat n σ Pm st ω ν z x = trialQ p dat' n σ Pm' st' ω' ν z x := by
  have hS := (F.substep_scale h.side.adm ν).1
  obtain ⟨hφ, hdφ⟩ := F.trial_ae h hz
  have hm := (eBall_isOpen (latticePoint z) (6 * substepScale p n (ν + 1))).measurableSet
  have hcap := F.capTheta_eq h hz
  filter_upwards [(ae_restrict_iff' hm).mp hφ, (ae_restrict_iff' hm).mp hdφ, h.f,
    h.agree.trialCoeff_ae σ] with x h1 h2 h3 h4 hx
  have hxV : x ∈ V := by
    have h5 : vecEuclideanNorm (x - latticePoint z) < 6 * substepScale p n (ν + 1) := hx
    have h6 := subLoc_euclid_tri x (latticePoint z) w
    exact h.mem (R := 8.1 * substepScale p n (ν + 1)) (by linarith only [h5, h6, hz, hS])
      le_rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold trialPhi
    rw [hcap, h1 hx]
  · unfold trialDPhi
    rw [hcap, h2 hx]
  · unfold trialQ
    rw [hcap, h2 hx, h3 hxV, h4 hxV]

/-- The annular means `c_{zi}` agree (Section 11). -/
theorem meanPhiAnn_eq (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1))
    {i : Label d} (hi : i ∈ annIndex p st (substepScale p n (ν + 1)) z) :
    meanPhiAnn p dat n σ Pm st ω ν z i = meanPhiAnn p dat' n σ Pm' st' ω' ν z i := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  have hipos := (F.rootRadius n st h.side.adm i hi.1).1
  have hA := (subLoc_annIndex_geometry hi hipos).2
  set S := substepScale p n (ν + 1) with hSdef
  have hset : clearA i.center i.radius ∩ Vext p st.labels =
      clearA i.center i.radius ∩ Vext p st'.labels := by
    ext x
    refine and_congr_right fun hx => ?_
    have hx4 : vecEuclideanNorm (x - latticePoint z) < 4 * S := hA hx
    have hxw := subLoc_euclid_tri x (latticePoint z) w
    have hlab : SubLocLabels st.labels st'.labels x (5 * p.S.r n) :=
      h.labelsAt (R := 6.08 * S) (by linarith only [hx4, hxw, hz])
        (by linarith only [hSr, hr, hS])
    exact ⟨F.mem_Vext_transfer h.side.adm h.side'.adm hlab le_rfl,
      F.mem_Vext_transfer h.side'.adm h.side.adm hlab.symm le_rfl⟩
  unfold meanPhiAnn
  rw [← hset]
  have hm : MeasurableSet (clearA i.center i.radius ∩ Vext p st.labels) := by
    refine MeasurableSet.inter ?_ isClosed_closure.measurableSet.compl
    have hc : Continuous fun y : Vec d => vecEuclideanNorm (y - i.center) :=
      continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
    exact (isOpen_lt continuous_const hc).measurableSet.inter
      (isOpen_lt hc continuous_const).measurableSet
  refine average_congr ((ae_restrict_iff' hm).mpr ?_)
  filter_upwards [F.trialFields_ae h hz] with x hx hxm
  refine (hx ?_).1
  have h4 : vecEuclideanNorm (x - latticePoint z) < 4 * S := hA hxm.1
  change vecEuclideanNorm (x - latticePoint z) < 6 * S
  linarith only [h4, hS]

/-- The weak gradients `∇λ_i`, `i ∈ I_z`, agree on `B_{4.5 S}(z)`. -/
theorem dlam_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1))
    {i : Label d} (hi : i ∈ oldRoots p st) (hi' : i ∈ oldRoots p st') :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall (latticePoint z) (4.5 * substepScale p n (ν + 1)) →
        dat.dlam i x = dat'.dlam i x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  obtain ⟨hipos, -, hir⟩ := F.rootRadius n st h.side.adm i hi
  have hcont (s : State d) (hs : IsAdmissibleHierarchy p.S n s.labels) (hs' : i ∈ oldRoots p s) :
      LocallyIntegrable (lamAnn p s i) volume := by
    have hsupp := ((F.geom n s hs).root i hs').2.2
    have hpos := (F.rootRadius n s hs i hs').1
    have hL := (lamAnn_eucLip_of_ramp_support p s hs' hpos hsupp).1
    exact (hL.continuous (by positivity)).locallyIntegrable
  refine subLoc_weakGrad_ae (eBall_isOpen _ _) (hcont st h.side.adm hi)
    (hcont st' h.side'.adm hi') (h.side.data.2.2.1 i hi).1 (h.side'.data.2.2.1 i hi').1
    (h.side.data.2.2.1 i hi).2 (h.side'.data.2.2.1 i hi').2 fun x hx => ?_
  set S := substepScale p n (ν + 1) with hSdef
  have hx4 : vecEuclideanNorm (x - latticePoint z) < 4.5 * S := hx
  have hxw := subLoc_euclid_tri x (latticePoint z) w
  have hlab : SubLocLabels st.labels st'.labels x (40 * p.S.r n) :=
    h.labelsAt (R := 6.58 * S) (by linarith only [hx4, hxw, hz])
      (by linarith only [hSr, hr, hS])
  exact F.lamAnn_eq h.side.adm h.side'.adm hlab hipos hir

/-- **The lifts** `𝐰_{zi}`, `i ∈ I_z`, agree everywhere a.e. (Section 11,
Proposition `p.clearing`(i)). -/
theorem liftZI_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1))
    {i : Label d} (hi : i ∈ annIndex p st (substepScale p n (ν + 1)) z) :
    liftZI p kit dat n σ Pm st ω ν z i =ᵐ[volume]
      liftZI p kit dat' n σ Pm' st' ω' ν z i := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  obtain ⟨hipos, -, hir⟩ := F.rootRadius n st h.side.adm i hi.1
  obtain ⟨hic, hA⟩ := subLoc_annIndex_geometry hi hipos
  have hdl := F.dlam_ae h hz (i := i)
  have hIeq : annIndex p st (substepScale p n (ν + 1)) z =
      annIndex p st' (substepScale p n (ν + 1)) z := by
    refine F.annIndex_eq h.side.adm h.side'.adm (M := 4.5 * substepScale p n (ν + 1))
      (h.labelsAt hz (by linarith only [hS])) (by linarith only [hSr, hr, hS])
  have hi' : i ∈ annIndex p st' (substepScale p n (ν + 1)) z := hIeq ▸ hi
  have hdl := hdl hi.1 hi'.1
  have hq := F.trialFields_ae h hz
  have h1 := F.liftDomainOf h.side h.lt z i hi
  have h2 := F.liftDomainOf h.side' h.lt z i hi'
  set S := substepScale p n (ν + 1) with hSdef
  have hLift := F.spec.1 F.standing n (oldBalls p st.labels)
    (oldBalls_isFixedObstacleBalls p n st h.side.adm) i.center i.radius i.generation h1.1
  have hLift' := F.spec.1 F.standing n (oldBalls p st'.labels)
    (oldBalls_isFixedObstacleBalls p n st' h.side'.adm) i.center i.radius i.generation h2.1
  dsimp only at hLift hLift'
  have hicw := subLoc_euclid_tri i.center (latticePoint z) w
  -- the balls meeting `A⁺` agree
  have hmeet : labelsMeeting (clearAplus i.center i.radius) (oldBalls p st.labels) =
      labelsMeeting (clearAplus i.center i.radius) (oldBalls p st'.labels) := by
    have hlab : SubLocLabels st.labels st'.labels i.center (6 * p.S.r n) :=
      h.labelsAt (R := 6.08 * S) (by linarith only [hic, hicw, hz])
        (by linarith only [hSr, hr, hS])
    have hsub : clearAplus i.center i.radius ⊆ eBall i.center (2 * p.S.r n) := fun x hx => by
      have h3 := hx.2
      change vecEuclideanNorm (x - i.center) < 2 * p.S.r n
      linarith only [h3, hir, hr]
    have key {s s' : State d} (hs : IsAdmissibleHierarchy p.S n s.labels)
        (hs' : IsAdmissibleHierarchy p.S n s'.labels)
        (hl : SubLocLabels s.labels s'.labels i.center (6 * p.S.r n)) :
        labelsMeeting (clearAplus i.center i.radius) (oldBalls p s.labels) ⊆
          labelsMeeting (clearAplus i.center i.radius) (oldBalls p s'.labels) := by
      rintro β ⟨hβ, y, hyβ, hyA⟩
      exact ⟨F.mem_oldBalls_transfer hs hs' (s := 2 * p.S.r n) hl (by linarith only [hr]) hβ
        ⟨y, hyβ, hsub hyA⟩, y, hyβ, hyA⟩
    exact Subset.antisymm (key h.side.adm h.side'.adm hlab)
      (key h.side'.adm h.side.adm hlab.symm)
  -- the obstacles agree on `A`
  have hK : clearA i.center i.radius \ obstacleSet (oldBalls p st'.labels) =
      clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) := by
    ext x
    refine and_congr_right fun hx => not_congr ?_
    have hx4 : vecEuclideanNorm (x - latticePoint z) < 4 * S := hA hx
    have hxw := subLoc_euclid_tri x (latticePoint z) w
    have hlab : SubLocLabels st.labels st'.labels x (5 * p.S.r n) :=
      h.labelsAt (R := 6.08 * S) (by linarith only [hx4, hxw, hz])
        (by linarith only [hSr, hr, hS])
    rw [obstacleSet_oldBalls, obstacleSet_oldBalls]
    constructor
    · intro hx'
      by_contra hc
      exact F.mem_Vext_transfer h.side.adm h.side'.adm hlab le_rfl hc hx'
    · intro hx'
      by_contra hc
      exact F.mem_Vext_transfer h.side'.adm h.side.adm hlab.symm le_rfl hc hx'
  have hD := h1.2.1
  have hD' := h2.2.1
  have hloc := hLift.2.2.2.2.1 (oldBalls p st'.labels)
    (oldBalls_isFixedObstacleBalls p n st' h.side'.adm) hmeet _ hD
  have hDK : ClearDomain (obstacleSet (oldBalls p st'.labels)) i.center i.radius
      (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y)) := by
    unfold ClearDomain at hD ⊢
    rw [hK]
    exact hD
  have hae : (fun y => vecDot (dat.dlam i y) (trialQ p dat n σ Pm st ω ν z y))
      =ᵐ[volume.restrict (clearA i.center i.radius \ obstacleSet (oldBalls p st'.labels))]
      fun y => vecDot (dat'.dlam i y) (trialQ p dat' n σ Pm' st' ω' ν z y) := by
    have hAm : MeasurableSet
        (clearA i.center i.radius \ obstacleSet (oldBalls p st'.labels)) := by
      refine MeasurableSet.diff ?_ isClosed_closure.measurableSet
      have hc : Continuous fun y : Vec d => vecEuclideanNorm (y - i.center) :=
        continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
      exact (isOpen_lt continuous_const hc).measurableSet.inter
        (isOpen_lt hc continuous_const).measurableSet
    refine (ae_restrict_iff' hAm).mpr ?_
    filter_upwards [hdl, hq] with x h3 h4 hx
    have hx4 : vecEuclideanNorm (x - latticePoint z) < 4 * S := hA hx.1
    have e1 := h3 (show vecEuclideanNorm (x - latticePoint z) < 4.5 * S by
      linarith only [hx4, hS])
    have e2 := (h4 (show vecEuclideanNorm (x - latticePoint z) < 6 * S by
      linarith only [hx4, hS])).2.2
    rw [e1, e2]
  unfold liftZI
  exact hloc.trans (hLift'.2.2.1 _ _ hDK hD' hae)

/-- `𝒲 φ_z` agrees on `B_{4S}(z)` (Section 11). -/
theorem wPhi_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall (latticePoint z) (4 * substepScale p n (ν + 1)) →
        wPhi p dat n σ Pm st ω ν z x = wPhi p dat' n σ Pm' st' ω' ν z x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  have hIeq : annIndex p st (substepScale p n (ν + 1)) z =
      annIndex p st' (substepScale p n (ν + 1)) z := by
    refine F.annIndex_eq h.side.adm h.side'.adm (M := 4.5 * substepScale p n (ν + 1))
      (h.labelsAt hz (by linarith only [hS])) (by linarith only [hSr, hr, hS])
  filter_upwards [F.trialFields_ae h hz] with x hx hxB
  set S := substepScale p n (ν + 1) with hSdef
  have hx4 : vecEuclideanNorm (x - latticePoint z) < 4 * S := hxB
  have hxw := subLoc_euclid_tri x (latticePoint z) w
  have hlab : SubLocLabels st.labels st'.labels x (40 * p.S.r n) :=
    h.labelsAt (R := 6.08 * S) (by linarith only [hx4, hxw, hz])
      (by linarith only [hSr, hr, hS])
  unfold wPhi
  rw [F.piAnn_eq h.side.adm h.side'.adm hlab,
    (hx (show vecEuclideanNorm (x - latticePoint z) < 6 * S by linarith only [hx4, hS])).1,
    ← hSdef, ← hIeq]
  refine congrArg _ (finsum_mem_congr rfl fun i hi => ?_)
  obtain ⟨hipos, -, hir⟩ := F.rootRadius n st h.side.adm i hi.1
  rw [F.lamAnn_eq h.side.adm h.side'.adm hlab hipos hir, F.meanPhiAnn_eq h hz hi]

/-- `𝒥 𝐪_z` agrees on `B_{4S}(z)` (Section 11). -/
theorem jQ_ae (h : SubLocStep p kit n σ Pm Pm' st st' ω ω' dat dat' V ν w)
    {z : Fin d → ℤ}
    (hz : vecEuclideanNorm (latticePoint z - w) ≤ 2.08 * substepScale p n (ν + 1)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∈ eBall (latticePoint z) (4 * substepScale p n (ν + 1)) →
        jQ p kit dat n σ Pm st ω ν z x = jQ p kit dat' n σ Pm' st' ω' ν z x := by
  have hS := (F.substep_scale h.side.adm ν).1
  have hSr := (F.substep_scale h.side.adm ν).2
  have hr := F.r_pos n
  have hIeq : annIndex p st (substepScale p n (ν + 1)) z =
      annIndex p st' (substepScale p n (ν + 1)) z := by
    refine F.annIndex_eq h.side.adm h.side'.adm (M := 4.5 * substepScale p n (ν + 1))
      (h.labelsAt hz (by linarith only [hS])) (by linarith only [hSr, hr, hS])
  have hfin := (F.geom n st h.side.adm).index_finite (substepScale p n (ν + 1)) z
  have hlift : ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∀ i ∈ annIndex p st (substepScale p n (ν + 1)) z,
        liftZI p kit dat n σ Pm st ω ν z i x = liftZI p kit dat' n σ Pm' st' ω' ν z i x :=
    (ae_ball_iff hfin.countable).mpr fun i hi => F.liftZI_ae h hz hi
  filter_upwards [F.trialFields_ae h hz, hlift] with x hx hl hxB
  set S := substepScale p n (ν + 1) with hSdef
  have hx4 : vecEuclideanNorm (x - latticePoint z) < 4 * S := hxB
  have hxw := subLoc_euclid_tri x (latticePoint z) w
  have hlab : SubLocLabels st.labels st'.labels x (40 * p.S.r n) :=
    h.labelsAt (R := 6.08 * S) (by linarith only [hx4, hxw, hz])
      (by linarith only [hSr, hr, hS])
  unfold jQ
  rw [F.piAnn_eq h.side.adm h.side'.adm hlab,
    (hx (show vecEuclideanNorm (x - latticePoint z) < 6 * S by linarith only [hx4, hS])).2.2,
    ← hSdef, ← hIeq]
  exact congrArg _ (finsum_mem_congr rfl fun i hi => hl i hi)

end SubLocScales

end IsotropicDrift.Construction

end
