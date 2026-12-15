/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateNewResidual.Defs
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateWeights.CurrentField
import IsotropicDrift.Foundations.UpdatePartition.CurrentDivergence
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.TrialCoefficientSupport
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.UpdatePartition.PartitionLipschitz
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
public import IsotropicDrift.Proofs.KitMonotone.Order
import IsotropicDrift.Proofs.UpdateCompetitor.Scales
import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import IsotropicDrift.Proofs.UpdateNewResidual.CurrentDiff
import IsotropicDrift.Proofs.UpdateNewResidual.TrialL1
import IsotropicDrift.Proofs.UpdateTrialCap.Incoming
import IsotropicDrift.Proofs.UpdateTrialCap.Scales
import IsotropicDrift.Proofs.UpdateTrialCap.Norms
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.InstallProfile.Norms
import IsotropicDrift.Proofs.UpdateTrialClose.Currents
import IsotropicDrift.Proofs.UpdateWeights.FamilyScales
import IsotropicDrift.Proofs.UpdateNewResidual.PointBound
import IsotropicDrift.Proofs.UpdateNewResidual.ConvTerms
import IsotropicDrift.Proofs.UpdateNewResidual.NetGeometry
import IsotropicDrift.Proofs.UpdateNewResidual.Norms
import IsotropicDrift.Proofs.UpdateNewResidual.NewB0
import IsotropicDrift.Proofs.UpdateNewResidual.NewScales
import IsotropicDrift.Proofs.UpdateNewResidual.PartitionSum
import IsotropicDrift.Proofs.UpdateNewResidual.PhiTerm
import IsotropicDrift.Proofs.UpdateTrialClose.PassCapCubes

/-!
# The new residual: `S ‖𝐠_ν‖_{L^∞(Q_{R_ν+S})} ≤ C (1+n) r^{0.99δ₁} l^{-1/2} d_ν` (Section 11)

`e.upd.g`. Hypotheses, each a printed claim of the proof: `(H-inc)` `e.upd.incoming` at `ν`
(Section 11), `(H-ov)` `e.upd.overlap` (Section 11) for all pairs of centres at distance `≤ 2.1 S`,
`(H-cmp)` `e.upd.compare` (Section 11) for the test pairs of the smooth-current family, `(H-sub)`
the substep test `e.substep.tests` (Section 11).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem newres_vecDot_sum_sub {ι : Type*} (T : Finset ι) (D Q : ι → Vec d) (v : Vec d)
    (h : ∑ z ∈ T, D z = 0) :
    ∑ z ∈ T, vecDot (D z) (Q z - v) = ∑ z ∈ T, vecDot (D z) (Q z) := by
  have h0 : ∑ z ∈ T, vecDot (D z) v = 0 := by
    simp only [vecDot]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul]
    have := congrFun h i
    rw [Finset.sum_apply] at this
    rw [this, Pi.zero_apply, zero_mul]
  have e : ∀ z, vecDot (D z) (Q z - v) = vecDot (D z) (Q z) - vecDot (D z) v := fun z => by
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [e, Finset.sum_sub_distrib, h0, sub_zero]

private theorem newres_norm_four_le {a b c r : ℝ} (S : ℝ) (hS : 0 ≤ S) (T1 Pd P0 R : Vec d)
    (h1 : S * vecEuclideanNorm T1 ≤ a) (h2 : S * vecEuclideanNorm Pd ≤ b)
    (h3 : S * vecEuclideanNorm P0 ≤ c) (h4 : S * vecEuclideanNorm R ≤ r) :
    S * vecEuclideanNorm (T1 + Pd + P0 - R) ≤ a + b + c + r := by
  have h := (vecEuclideanNorm_add_le (T1 + Pd + P0) (-R))
  rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at h
  have h' := vecEuclideanNorm_add_le (T1 + Pd) P0
  have h'' := vecEuclideanNorm_add_le T1 Pd
  have := mul_le_mul_of_nonneg_left (h.trans (add_le_add (h'.trans (add_le_add h'' le_rfl))
    le_rfl)) hS
  nlinarith only [this, h1, h2, h3, h4]

/-- **Target (2) together with the cap test** (Section 11): the caps of all centres within
`R_ν/2 + 2.7 S` of `z` pass, and `S ‖𝐠_ν‖_{L^∞(Q_{R_ν+S})} ≤ C (1+n)(1+Cov) r^{0.99δ₁} l^{-1/2} d_ν`.
`newres_g_bound` is the second conjunct. -/
theorem newres_g_bound_caps (hd : 3 ≤ d) :
    ∃ κ₀ : KitConstants d, ∀ κ : KitConstants d, κ₀.NumLE κ →
      ∃ C₂ C : ℝ, 0 < C₂ ∧ 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ), 18 * C₂ ≤ E.cCap →
      ∀ (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) (Cov : ℝ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      kit.mollifier = κ.mollifier → LiftSpec κ p kit.lift → κ.Standing p →
      IsAdmissibleHierarchy T n st.labels → InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm → st.fields.IsRepresentative →
      (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d → 0 ≤ Cov →
      -- (H-inc): `e.upd.incoming` at `ν` (Section 11)
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) (workSideBefore p n ν) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      -- (H-ov): `e.upd.overlap` (Section 11)
      (∀ z₀ z'' : Fin d → ℤ,
        latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
        eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x - trialPhi p dat n σ Pm st ω ν z₀ x) ⊤
            (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) +
          ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.5 * S))
            (vecIndicator (Vext p st.labels) fun x =>
              trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
          ENNReal.ofReal (Cov * ovBound p n ν)) →
      -- (H-cmp): `e.upd.compare` (Section 11) for the test pairs `(0, S Φ_S(x - ·) e_i)`
      (∀ (z₀' : Fin d → ℤ), latticePoint z₀' ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        ∀ (x : Vec d) (i' : Fin d), vecEuclideanNorm (x - latticePoint z₀') ≤ S / 2 →
        ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d) (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d)
          (Y a : (Fin d → ℤ) → Vec d),
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (fun _ => 1)
          (currentTest kit.mollifier S i' x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw →
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (trialCoeff σ Pm st ω)
          (fun y => matVecMul (trialCoeff σ Pm st ω y)
            (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y))
          (fun _ => 0) (fun _ => 0) (fun _ => 0) Ψ DΨ →
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        (∀ k, (inSelector p n ν (latticePoint z₀') (cellCenter p n z k) →
            a k = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
              (currentTest kit.mollifier S i' x y + Dw y)) ∧
          (¬ inSelector p n ν (latticePoint z₀') (cellCenter p n z k) → a k = 0)) →
        |(∫ y in eBall (latticePoint z₀') (6 * S), vecDot (dat.f ν y)
              (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y + DΨ y)) -
            ∑ᶠ k, vecDot (a k) (Y k)| ≤
          p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν) →
      -- (H-sub): the substep test `e.substep.tests` at `z`
      substepTest p kit n ν Pm st ω (dat.f ν) z →
      (∀ z' : Fin d → ℤ, (∀ i, |(z' i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S) →
        capTheta p dat n σ Pm st ω ν z' = 1) ∧
      ∀ᵐ x ∂volume.restrict (cube (latticePoint z) (workSide p n ν + S)),
        S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤
          C * (1 + (n : ℝ)) * (1 + Cov) * ovBound p n ν := by
  obtain ⟨κ₁, C₂, hC₂, hcapF⟩ := trials_pass_cap_cubes_forHierarchyScales hd
  obtain ⟨κ₂, Cb₀, hCb₀, hb0F⟩ := newres_trial_b0 hd
  refine ⟨KitConstants.merge κ₁ κ₂, fun κ hκ => ?_⟩
  obtain ⟨Cpt, hCpt, hptF⟩ := newres_point_bound hd κ
  obtain ⟨Cdf, hCdf, hdfF⟩ := newres_current_diff hd κ
  obtain ⟨Ctl, hCtl, hL1F⟩ := newres_trial_L1 hd κ
  obtain ⟨Aw, hAw, hweightF⟩ := etaPart_weak_gradient_bounds hd
  obtain ⟨Awb, hAwb, hweightbF⟩ := etaPart_weight_bounds hd
  by_cases href : ∃ ref : Kit d, ref.mollifier = κ.mollifier
  swap
  · refine ⟨C₂, 0, hC₂, le_rfl, ?_⟩
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    exact ⟨0, fun S _ E η Λ _ kit _ _ _ _ _ _ _ _ _ hMoll => (href ⟨kit, hMoll⟩).elim⟩
  obtain ⟨ref, hRef⟩ := href
  have hΦref : MollifierSpec ref.mollifier := hRef ▸ κ.mollifier_spec
  obtain ⟨Ccv, hCcv, hconvF⟩ := newres_conv_terms hd ref hΦref
  -- the radii of the old roots
  have hbstarF : ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d), IsAdmissibleHierarchy T n st.labels →
      ∀ i ∈ oldRoots (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) st,
        i.radius ≤ 3 * T.r n ^ (1 - 2 * K.tau α) := by
    have hcmp : ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (n : ℕ) (H' : Set (Label d)),
        IsAdmissibleHierarchy T n H' → ∀ β ∈ H', cRad d * β.radius ≤ 3 * T.r n ^ (1 - 2 * K.tau α) := by
      apply forHierarchyScales_of_threshold 0
      intro K _ α hα _
      obtain ⟨M, hM⟩ := UpdateCompetitor.exists_cmpScale_threshold (K := K) hd hα
      exact ⟨M, fun T hT E n H' hH' β hβ =>
        ((hM T hT E 0 1 n 0).2.2.2.2.2.2.2 H' hH' β hβ).2⟩
    apply ForHierarchyScales.mono (ForHierarchyScales.and hcmp (oldRoots_subset_dilated_nominal hd))
    intro K α T ⟨hc, hroots⟩ E η Λ n st hH i hi
    obtain ⟨β, hβ, rfl⟩ := hroots n st hH _ hi
    have h6 : (6 : ℝ) ≤ cRad d := by
      unfold cRad
      have : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [this]
    have hrad : 0 < β.radius := (hH.1.1 β hβ).1
    have := hc E n st.labels hH β hβ
    change 2.50 * β.radius ≤ _
    nlinarith only [this, h6, hrad]
  set A : ℝ := max Aw Awb with hAdef
  have hA0 : 0 ≤ A := (hAw.le).trans (le_max_left _ _)
  set Cfin : ℝ := 2 * Aw + 2 * Ccv * 11 ^ d * A * 1.1 ^ d * Cdf +
    d * (2 + Cpt * Cb₀ * (1 + d / 4)) with hCfin
  have hCfin0 : 0 ≤ Cfin := by positivity
  refine ⟨C₂, Cfin, hC₂, hCfin0, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hcapF (ForHierarchyScales.and hb0F
    (ForHierarchyScales.and (newres_scale_facts hd) (ForHierarchyScales.and hweightF
    (ForHierarchyScales.and hweightbF (ForHierarchyScales.and (etaPart_eucLip hd)
    (ForHierarchyScales.and (etaPart_tsupport_subset hd)
    (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (trialCoeff_opNorm_le_on_partition_gradients hd)
    (ForHierarchyScales.and (removed_subset_holes hd)
    (ForHierarchyScales.and (divJ_ae_eq_partition_sum hd κ)
    (ForHierarchyScales.and hptF (ForHierarchyScales.and hdfF
    (ForHierarchyScales.and hL1F hbstarF))))))))))))))
  intro K' α T ⟨hcap, hb0, hsc, hw, hwb, hlip, hsupp, hmargin, hcoef, hrem, hdiv, hpt, hdf, hL1,
    hbs⟩ E η Λ hE kit dat n σ Pm st ω ν z Cov
  dsimp only
  intro hMoll hKit hstand hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat hν hCov hinc hov hcmp hsub
  set p : ConstructionParams d := ⟨K', E, α, T, η, Λ⟩ with hp
  set S := substepScale p n (ν + 1) with hSdef
  obtain ⟨hS25, hl5, hl1, hrl, hsa, hsb, hsc'⟩ := hsc E η Λ n ν
  obtain ⟨hS1, hrS, hcapR, -⟩ := hmargin E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hS1
  have hκ₁ : κ₁.Standing p := hstand.anti_num ((KitConstants.numLE_of_le
    (KitConstants.le_merge_left κ₁ κ₂)).trans hκ)
  have hκ₂ : κ₂.Standing p := hstand.anti_num ((KitConstants.numLE_merge_right κ₁ κ₂).trans hκ)
  have hm : p.S.m n ≤ p.S.m (n + 1) := r_mono_succ p n
  have hR' : workSide p n ν + 19 * S ≤ workSideBefore p n ν := by
    unfold workSideBefore
    by_cases hν0 : ν = 0
    · subst hν0
      simp only [ite_true]
      have : (0 : ℝ) ≤ substepScale p n 1 := by linarith only [hS]
      linarith only [this, hS]
    · simp only [hν0, ite_false]
      obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
      simpa using trialCap_workSide_margin p hm (by omega : ν' + 1 < nSub d)
  have hcapAll : ∀ z' : Fin d → ℤ, (∀ i, |(z' i : ℝ) - (z i : ℝ)| ≤
      workSide p n ν / 2 + 2.7 * S) → capTheta p dat n σ Pm st ω ν z' = 1 := fun z' hz' =>
    hcap E η Λ hE kit dat n σ Pm st ω hκ₁ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hdat ν hν z
      (workSideBefore p n ν) hR' hinc z' hz'
  refine ⟨hcapAll, ?_⟩
  have hdeta := hdat.2.2.2.1 ν hν
  have hdlam := hdat.2.2.1
  have hσ0 : 0 < σ := by linarith only [(abs_le.mp hσ).1, K'.cEff_le]
  have htrialQ := trialClose_trialQ_vecMemLp (p := p) hω hΛ1 hσ0 hPm hrep hρ hskew hdat ν hν
  have htrials : ∀ z' : Fin d → ℤ,
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z') (4 * S)) (trialQ p dat n σ Pm st ω ν z') ∧
      IsDirichletSolution (eBall (latticePoint z') (6 * S))
        (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z') (dat.dphi ν z') := fun z' =>
    ⟨htrialQ z', ((hdat.2.2.2.2.1 ν hν).1 z').1⟩
  have hη1 : ∀ x, ∑ᶠ z', etaPart st S z' x = 1 := fun x => ((hwb n st S hH hrS hcapR) x).2
  have hηb : ∀ x z', 0 ≤ etaPart st S z' x ∧ etaPart st S z' x ≤ Awb / S ^ d :=
    fun x z' => ((hwb n st S hH hrS hcapR) x).1 z'
  have hsupp' : ∀ z', tsupport (etaPart st S z') ⊆ eBall (latticePoint z') (1.02 * S) :=
    hsupp n st S hH hrS hcapR
  obtain ⟨L, hL0, hLlip⟩ := hlip n st S hH hS1 hrS hcapR
  have hsum0 := newres_sum_deta_eq_zero hS1 (etaPart st S) hη1 hsupp' hL0 hLlip (dat.deta ν) hdeta
  have hwx := hw n st S hH hrS hcapR (dat.deta ν) hdeta
  have hQmem4 : ∀ z' : Fin d → ℤ, VecMemLp (2 * d : ℕ) (eBall (latticePoint z') (4 * S))
      (jQ p kit dat n σ Pm st ω ν z') := fun z' =>
    (hL1 E η Λ kit dat n σ Pm st ω ν z' 0 hKit hstand hH hdlam (htrialQ z')
      ((hdat.2.2.2.2.1 ν hν).1 z').1).1
  have hQmem : ∀ z' : Fin d → ℤ, VecMemLp (2 * d : ℕ) (eBall (latticePoint z') (2 * S))
      (jQ p kit dat n σ Pm st ω ν z') := fun z' j =>
    (hQmem4 z' j).mono_measure (Measure.restrict_mono
      (newres_eBall_subset (by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; linarith only [hS])) le_rfl)
  have hdivF := hdiv E η Λ kit dat n σ Pm st ω ⟨ν, hν⟩ hKit hstand hH hdlam hdeta htrials hQmem
    (hdat.2.2.2.2.1 ν hν).2.1
  have hcoefx : ∀ᵐ x ∂(volume : Measure (Vec d)), (∃ z', dat.deta ν z' x ≠ 0) →
      OpNormLe (trialCoeff σ Pm st ω x) 2 := by
    obtain ⟨hU1, hU2⟩ := hrem n st.labels hH
    exact hcoef E η Λ dat n σ Pm st ω ⟨ν, hν⟩ hH ((hU1.trans hU2)) hΛ1 hΛ hω hσ hρ hH3 hdeta
  have hr0 : 0 < T.r n := by unfold ScaleParameters.r; positivity
  have hl0 : 0 < substepRatio p n ν := zero_lt_one.trans_le hl1
  have he0 : 0 ≤ ovBound p n ν := by
    unfold ovBound
    have := trialCap_substepD_pos p n ν
    have h1 := Real.rpow_pos_of_pos hr0 (0.99 * K'.delta1 α)
    have h2 := Real.rpow_pos_of_pos hl0 (-(1 / 2 : ℝ))
    positivity
  have hovx : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ z₀ z'' : Fin d → ℤ,
      latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
      vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
      y ∈ eBall (latticePoint z₀) (1.8 * S) →
      |trialPhi p dat n σ Pm st ω ν z'' y - trialPhi p dat n σ Pm st ω ν z₀ y| ≤
        Cov * ovBound p n ν := by
    rw [ae_all_iff]; intro z₀
    rw [ae_all_iff]; intro z''
    by_cases h1 : latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S)
    swap
    · exact ae_of_all _ fun y h => absurd h h1
    by_cases h2 : vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S
    swap
    · exact ae_of_all _ fun y _ h => absurd h h2
    have h3 : eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x -
        trialPhi p dat n σ Pm st ω ν z₀ x) ⊤
        (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) ≤
        ENNReal.ofReal (Cov * ovBound p n ν) := le_trans le_self_add (hov z₀ z'' h1 h2)
    have h4 := enorm_ae_le_eLpNormEssSup (fun x => trialPhi p dat n σ Pm st ω ν z'' x -
        trialPhi p dat n σ Pm st ω ν z₀ x) (volume.restrict (eBall (latticePoint z₀) (1.8 * S)))
    have hBm : MeasurableSet (eBall (latticePoint z₀) (1.8 * S)) :=
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    filter_upwards [(ae_restrict_iff' hBm).mp h4] with y hy _ _ hyB
    have h5 := (hy hyB).trans (eLpNormEssSup_le_eLpNorm_top.trans h3)
    rw [Real.enorm_eq_ofReal_abs] at h5
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCov he0)).mp h5
  have hQm : MeasurableSet (cube (latticePoint z) (workSide p n ν + S)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  filter_upwards [ae_restrict_mem hQm, ae_restrict_of_ae hovx, ae_restrict_of_ae hsum0,
    ae_restrict_of_ae hwx, ae_restrict_of_ae hdivF, ae_restrict_of_ae hcoefx] with x hxQ hov'
    hsum0' hwx' hdivF' hcoef'
  -- the net point and the integer point
  have hd0 : 0 < d := by omega
  obtain ⟨xS, z₀, hnet, hcube2, hnear, hz₀cube, hxz₀, hxxS⟩ := newres_net_geometry hd0 z hS hS25 hl5
    hxQ
  set l := substepRatio p n ν with hl
  set e := ovBound p n ν with he
  set dν := substepD p n ν with hdν
  have hdν0 : 0 ≤ dν := (trialCap_substepD_pos p n ν).le
  -- distances
  have hδS : (d : ℝ) * S / (4 * l ^ 2) ≤ S / 20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hl5, hS]
  have hxS' : vecEuclideanNorm (xS - latticePoint z₀) ≤ S / 2 := by
    have h1 := vecEuclideanNorm_add_le (xS - x) (x - latticePoint z₀)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm xS x] at h1
    linarith only [h1, hxxS, hδS, hxz₀, hS]
  have hxz₀' : vecEuclideanNorm (x - latticePoint z₀) ≤ S / 2 := by linarith only [hxz₀, hS]
  -- the caps pass at `z₀` and at the centres within `2.1 S`
  have hz₀cap' : ∀ i, |(z₀ i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 0.6 * S := by
    intro i
    have := Set.mem_pi.mp hz₀cube i (Set.mem_univ i)
    simp only [latticePoint, Set.mem_Ioo] at this
    rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hz₀cap : ∀ i, |(z₀ i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S := fun i => by
    linarith only [hz₀cap' i, hS, abs_nonneg ((z₀ i : ℝ) - (z i : ℝ))]
  have hz''cap : ∀ z'' : Fin d → ℤ, vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
      ∀ i, |(z'' i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * S := by
    intro z'' hz'' i
    have h1 := abs_apply_le_vecEuclideanNorm (latticePoint z'' - latticePoint z₀) i
    have h2 := hz₀cap' i
    simp only [Pi.sub_apply, latticePoint] at h1
    have : |(z'' i : ℝ) - (z i : ℝ)| ≤ |(z'' i : ℝ) - (z₀ i : ℝ)| + |(z₀ i : ℝ) - (z i : ℝ)| :=
      abs_sub_le _ _ _
    linarith only [this, h1, h2, hz'']
  have hcap₀ := hcapAll z₀ hz₀cap
  -- the bound `b₀` at `z₀`
  have hb₀ := hb0 E η Λ kit dat n σ Pm st ω ν z z₀ (workSideBefore p n ν) hκ₂ hH hω hΛ1 hΛ hσ hPm
    hrep hρ hskew hH3 hdat hν hR' hinc hz₀cap
  have hqeq : trialQ p dat n σ Pm st ω ν z₀ =
      fun y => dat.f ν y + matTVec (trialCoeff σ Pm st ω y) (dat.dphi ν z₀ y) := by
    funext y; simp [trialQ, hcap₀]
  have hb₀' : ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z₀) (4 * S))
      (vecIndicator (Vext p st.labels) (trialQ p dat n σ Pm st ω ν z₀)) ≤
      ENNReal.ofReal (Cb₀ * l * dν) := by rw [hqeq]; exact hb₀
  -- the smooth current at `x`
  set bstar : ℝ := 3 * T.r n ^ (1 - 2 * K'.tau α) with hbstar
  have hbstar0 : 0 ≤ bstar := by positivity
  set δ : ℝ := (d : ℝ) * S / (4 * l ^ 2) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hb₀0 : 0 ≤ Cb₀ * l * dν := by positivity
  have hpole : ∀ i : Fin d, |S * ∫ y, mollifierScaled kit.mollifier S (x - y) *
      jQ p kit dat n σ Pm st ω ν z₀ y i| ≤
      T.r n ^ (-(0.18 * K'.tau α)) * l * dν + e + Cpt * (1 + (n : ℝ)) * (bstar + δ) *
        (Cb₀ * l * dν) / S := fun i =>
    hpt E η Λ kit dat n σ Pm st ω ν z z₀ x xS i bstar (Cb₀ * l * dν) δ hMoll hKit hstand hH hω hΛ1
      hΛ hσ hPm hrep hρ hskew hH3 hdat hν hcap₀ hz₀cube hxS' hxz₀' hxxS hδ0 hnet hcube2 hnear
      (hbs E η Λ n st hH) hbstar0 hb₀0 (htrialQ z₀) hb₀' hcmp hsub
  -- the scale arithmetic
  have hpoleb : T.r n ^ (-(0.18 * K'.tau α)) * l * dν + e + Cpt * (1 + (n : ℝ)) * (bstar + δ) *
        (Cb₀ * l * dν) / S ≤ (2 + Cpt * Cb₀ * (1 + d / 4) * (1 + (n : ℝ))) * e := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : T.r n ^ (-(0.18 * K'.tau α)) * l * dν ≤ e :=
      mul_le_mul_of_nonneg_right hsa hdν0
    have h2 : 3 * T.r n ^ (1 - 2 * K'.tau α) / S * l * dν ≤ e :=
      mul_le_mul_of_nonneg_right hsb hdν0
    have h3 : 1 / l * dν ≤ e := mul_le_mul_of_nonneg_right hsc' hdν0
    have hSl : S ≠ 0 := hS.ne'
    have hl0' : l ≠ 0 := hl0.ne'
    have e1 : bstar * (l * dν) / S = 3 * T.r n ^ (1 - 2 * K'.tau α) / S * l * dν := by
      rw [hbstar]; ring
    have e2 : δ * (l * dν) / S = (d : ℝ) / 4 * (1 / l * dν) := by
      rw [hδdef]; field_simp
    have e3 : Cpt * (1 + (n : ℝ)) * (bstar + δ) * (Cb₀ * l * dν) / S =
        Cpt * Cb₀ * (1 + (n : ℝ)) * (bstar * (l * dν) / S + δ * (l * dν) / S) := by ring
    rw [e3, e1, e2]
    have h4 : 3 * T.r n ^ (1 - 2 * K'.tau α) / S * l * dν + (d : ℝ) / 4 * (1 / l * dν) ≤
        (1 + d / 4) * e := by
      have : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
      nlinarith only [h2, h3, this]
    have hC : 0 ≤ Cpt * Cb₀ * (1 + (n : ℝ)) := by positivity
    calc _ ≤ e + e + Cpt * Cb₀ * (1 + (n : ℝ)) * ((1 + d / 4) * e) := by
          have := mul_le_mul_of_nonneg_left h4 hC
          linarith only [h1, this]
      _ = _ := by ring
  -- the first term of `𝐠_ν`
  set T0 := Foundations.latticeBall (fun i => ⌊x i⌋) ⌈4 * S⌉₊ with hT0
  have hxball : x ∈ eBall x S := by
    show vecEuclideanNorm (x - x) < S
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hS
  have hDout : ∀ z' : Fin d → ℤ, z' ∉ T0 → dat.deta ν z' x = 0 := fun z' hz' =>
    hwx'.2.2.1 z' fun hb => hz' (lattice_mem_box_of_overlap hS1 hxball hb)
  have hηout : ∀ z' : Fin d → ℤ, z' ∉ T0 → etaPart st S z' x = 0 := fun z' hz' =>
    image_eq_zero_of_notMem_tsupport fun hm => hz'
      (lattice_mem_box_of_overlap hS1 hxball (hsupp' z' hm))
  have hfinD : (Function.support fun z' => dat.deta ν z' x).Finite :=
    (Finset.finite_toSet T0).subset fun z' hz' => by
      by_contra h; exact hz' (hDout z' h)
  have hfinη : (Function.support fun z' => etaPart st S z' x).Finite :=
    (Finset.finite_toSet T0).subset fun z' hz' => by
      by_contra h; exact hz' (hηout z' h)
  have hsumD : ∑ᶠ z', S * vecEuclideanNorm (dat.deta ν z' x) ≤ Aw := by
    have hs1 : Function.support (fun z' => S * vecEuclideanNorm (dat.deta ν z' x)) ⊆ ↑T0 := by
      intro z' hz'
      by_contra h
      exact hz' (by simp only [hDout z' h, vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero])
    have hs2 : Function.support (fun z' => etaPart st S z' x +
        S * vecEuclideanNorm (dat.deta ν z' x)) ⊆ ↑T0 := by
      intro z' hz'
      by_contra h
      exact hz' (by simp only [hDout z' h, hηout z' h, vecEuclideanNorm_eq_zero_iff.mpr rfl,
        mul_zero, add_zero])
    rw [finsum_eq_sum_of_support_subset _ hs1]
    calc ∑ z' ∈ T0, S * vecEuclideanNorm (dat.deta ν z' x)
        ≤ ∑ z' ∈ T0, (etaPart st S z' x + S * vecEuclideanNorm (dat.deta ν z' x)) :=
          Finset.sum_le_sum fun z' _ => le_add_of_nonneg_left (etaPart_nonneg st S z' x)
      _ = ∑ᶠ z', (etaPart st S z' x + S * vecEuclideanNorm (dat.deta ν z' x)) :=
          (finsum_eq_sum_of_support_subset _ hs2).symm
      _ ≤ Aw := hwx'.2.1
  have hz₀x : x ∈ eBall (latticePoint z₀) (1.8 * S) := by
    show vecEuclideanNorm (x - latticePoint z₀) < 1.8 * S
    linarith only [hxz₀, hS]
  have hb' : ∀ z' : Fin d → ℤ, dat.deta ν z' x ≠ 0 →
      |trialPhi p dat n σ Pm st ω ν z' x - trialPhi p dat n σ Pm st ω ν z₀ x| ≤ Cov * e := by
    intro z' hz'
    have hmem : x ∈ eBall (latticePoint z') (1.02 * S) := by
      by_contra hn; exact hz' (hwx'.2.2.1 z' hn)
    have h1 : vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S := by
      have h2 := vecEuclideanNorm_add_le (latticePoint z' - x) (x - latticePoint z₀)
      rw [sub_add_sub_cancel] at h2
      have h3 : vecEuclideanNorm (latticePoint z' - x) < 1.02 * S := by
        rw [vecEuclideanNorm_sub_comm]; exact hmem
      linarith only [h2, h3, hxz₀, hS]
    exact hov' z₀ z' hz₀cube h1 hz₀x
  have hB1 : S * vecEuclideanNorm (matTVec (trialCoeff σ Pm st ω x)
      (∑ᶠ z', trialPhi p dat n σ Pm st ω ν z' x • dat.deta ν z' x)) ≤ 2 * Aw * (Cov * e) :=
    newres_phi_term_le (trialCoeff σ Pm st ω x) S Aw (Cov * e)
      (trialPhi p dat n σ Pm st ω ν z₀ x) hS (mul_nonneg hCov he0)
      (fun z' => trialPhi p dat n σ Pm st ω ν z' x) (fun z' => dat.deta ν z' x) hfinD hsum0'
      hsumD hb' hcoef'
  -- the two convolution terms
  have hBm : MeasurableSet (eBall x S) :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  set T' : Finset (Fin d → ℤ) := T0.filter (fun z' =>
      vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S) with hT'
  have hout : ∀ y ∈ eBall x S, ∀ z', z' ∉ T' → y ∉ eBall (latticePoint z') (1.02 * S) := by
    intro y hy z' hz' hyz
    apply hz'
    rw [hT', Finset.mem_filter]
    refine ⟨lattice_mem_box_of_overlap hS1 hy hyz, ?_⟩
    have h1 := vecEuclideanNorm_add_le (latticePoint z' - y) (y - x)
    have h2 := vecEuclideanNorm_add_le (latticePoint z' - x) (x - latticePoint z₀)
    rw [sub_add_sub_cancel] at h1 h2
    have h3 : vecEuclideanNorm (latticePoint z' - y) < 1.02 * S := by
      rw [vecEuclideanNorm_sub_comm]; exact hyz
    have h4 : vecEuclideanNorm (y - x) < S := hy
    linarith only [h1, h2, h3, h4, hxz₀, hS]
  have hηzero : ∀ y ∈ eBall x S, ∀ z', z' ∉ T' → etaPart st S z' y = 0 := fun y hy z' hz' =>
    image_eq_zero_of_notMem_tsupport fun hm => hout y hy z' hz' (hsupp' z' hm)
  have hcardT' : (T'.card : ℝ) * (Aw / S ^ d) ≤ 11 ^ d * Aw := by
    have h1 : (T'.card : ℝ) ≤ T0.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 := card_lattice_box_le x hS1
    calc (T'.card : ℝ) * (Aw / S ^ d) ≤ (11 ^ d * S ^ d) * (Aw / S ^ d) := by
          gcongr
          exact h1.trans h2
      _ = 11 ^ d * Aw := by field_simp
  have hwts : ∀ᵐ y ∂volume.restrict (eBall x S), ∀ z' ∈ T', 0 ≤ etaPart st S z' y ∧
      etaPart st S z' y ≤ Aw / S ^ d ∧ S * vecEuclideanNorm (dat.deta ν z' y) ≤ Aw / S ^ d := by
    filter_upwards [ae_restrict_of_ae hwx] with y hy z' _
    have h := hy.1 z'
    exact ⟨etaPart_nonneg st S z' y,
      le_trans (le_add_of_nonneg_right (mul_nonneg hS.le (vecEuclideanNorm_nonneg _))) h,
      le_trans (le_add_of_nonneg_left (etaPart_nonneg st S z' y)) h⟩
  set Qd : (Fin d → ℤ) → Vec d → Vec d := fun z' y =>
    jQ p kit dat n σ Pm st ω ν z' y - jQ p kit dat n σ Pm st ω ν z₀ y with hQd
  have hball₁ : eBall x S ⊆ eBall (latticePoint z₀) (1.1 * S) :=
    newres_eBall_subset (by linarith only [hxz₀, hS])
  have hsub4 : ∀ z' : Fin d → ℤ, vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S →
      eBall x S ⊆ eBall (latticePoint z') (4 * S) := by
    intro z' hz'
    refine newres_eBall_subset ?_
    have h1 := vecEuclideanNorm_add_le (x - latticePoint z₀) (latticePoint z₀ - latticePoint z')
    rw [sub_add_sub_cancel] at h1
    rw [vecEuclideanNorm_sub_comm (latticePoint z₀) (latticePoint z')] at h1
    linarith only [h1, hxz₀, hz', hS]
  have hsub4₀ : eBall x S ⊆ eBall (latticePoint z₀) (4 * S) :=
    hsub4 z₀ (by rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]; linarith only [hS])
  have he1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  have hQb : ∀ z' ∈ T', ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) (Qd z') ≤
      ENNReal.ofReal (1.1 ^ d * (Cdf * (1 + (n : ℝ)) * Cov * e)) := by
    intro z' hz'
    have hz'2 : vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S :=
      (Finset.mem_filter.mp hz').2
    have hcapz' := hcapAll z' (hz''cap z' hz'2)
    have hD := hdf E η Λ kit dat n σ Pm st ω ν z₀ z' Cov hKit hstand hH hω hΛ1 hΛ hσ hρ hskew hH3
      hdlam (fun w hw => by
        rcases hw with h | h
        · rw [h]; exact htrials _
        · rw [Set.mem_singleton_iff.mp h]; exact htrials _)
      hz'2 hcap₀ hcapz' hCov (hov z₀ z' hz₀cube hz'2)
    have h1 := trialCap_avgLpNorm_ball_le (x := latticePoint z₀) (y := x) (s := 1.1 * S)
      (t := S) hS (by linarith only [hS]) hball₁ he1 (fun y => vecEuclideanNorm (Qd z' y))
    have hpos : 0 < volume (eBall (latticePoint z₀) (1.1 * S)) :=
      installProfile_volume_eBall_pos _ (by positivity)
    have hlt : volume (eBall (latticePoint z₀) (1.1 * S)) < ⊤ := (volume_eBall_ne_top _ _).lt_top
    have h2 := Foundations.PoincareForms.avgLpNorm_mono_exponent (p := ((2 * d : ℕ) : ℝ≥0∞))
      (q := ((4 * d : ℕ) : ℝ≥0∞)) (by exact_mod_cast (show 2 * d ≤ 4 * d by omega)) hpos hlt
      (fun y => vecEuclideanNorm (Qd z' y))
    have hr : (1.1 * S / S) ^ d = 1.1 ^ d := by
      rw [mul_div_assoc, div_self hS.ne', mul_one]
    rw [hr] at h1
    have h4 : ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.1 * S))
        (Qd z') ≤ ENNReal.ofReal (Cdf * (1 + (n : ℝ)) * Cov * e) := hD
    calc ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) (Qd z')
        ≤ ENNReal.ofReal S * (ENNReal.ofReal (1.1 ^ d) *
            vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.1 * S)) (Qd z')) :=
          mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl h2))
      _ = ENNReal.ofReal (1.1 ^ d) * (ENNReal.ofReal S *
            vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.1 * S)) (Qd z')) := by ring
      _ ≤ ENNReal.ofReal (1.1 ^ d) * ENNReal.ofReal (Cdf * (1 + (n : ℝ)) * Cov * e) :=
          mul_le_mul' le_rfl h4
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hjm : ∀ z' : Fin d → ℤ, vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S →
      ∀ j, AEMeasurable (fun y => jQ p kit dat n σ Pm st ω ν z' y j)
        (volume.restrict (eBall x S)) := fun z' hz' j =>
    (hQmem4 z' j).aemeasurable.mono_measure (Measure.restrict_mono (hsub4 z' hz') le_rfl)
  have hjm₀ : ∀ j, AEMeasurable (fun y => jQ p kit dat n σ Pm st ω ν z₀ y j)
      (volume.restrict (eBall x S)) := fun j =>
    (hQmem4 z₀ j).aemeasurable.mono_measure (Measure.restrict_mono hsub4₀ le_rfl)
  have hmeas : ∀ z' ∈ T', AEStronglyMeasurable (dat.deta ν z') (volume.restrict (eBall x S)) ∧
      AEStronglyMeasurable (Qd z') (volume.restrict (eBall x S)) := by
    intro z' hz'
    have hz'2 : vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S :=
      (Finset.mem_filter.mp hz').2
    refine ⟨(AEMeasurable.of_eval fun j => (((hdeta z').1 j).aemeasurable).mono_measure
      (Measure.restrict_mono (Set.subset_univ _) le_rfl)).aestronglyMeasurable, ?_⟩
    exact (AEMeasurable.of_eval fun j => (hjm z' hz'2 j).sub (hjm₀ j)).aestronglyMeasurable
  have hJ : ∀ᵐ y ∂volume.restrict (eBall x S), jNu p kit dat n σ Pm st ω ν y -
      jQ p kit dat n σ Pm st ω ν z₀ y = ∑ z' ∈ T', etaPart st S z' y • Qd z' y := by
    filter_upwards [ae_restrict_mem hBm] with y hy
    have hs1 : Function.support (fun z' => etaPart st S z' y •
        jQ p kit dat n σ Pm st ω ν z' y) ⊆ ↑T' := by
      intro z' hz'
      by_contra h
      exact hz' (by simp only [hηzero y hy z' h, zero_smul])
    have hs2 : Function.support (fun z' => etaPart st S z' y) ⊆ ↑T' := by
      intro z' hz'
      by_contra h
      exact hz' (hηzero y hy z' h)
    have e1 : jNu p kit dat n σ Pm st ω ν y =
        ∑ z' ∈ T', etaPart st S z' y • jQ p kit dat n σ Pm st ω ν z' y := by
      unfold jNu
      exact finsum_eq_sum_of_support_subset _ hs1
    have e2 : ∑ z' ∈ T', etaPart st S z' y = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ hs2]; exact hη1 y
    rw [e1]
    simp only [hQd, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, e2, one_smul]
  have hdivx : ∀ᵐ y ∂volume.restrict (eBall x S), dat.divJ ν y =
      ∑ z' ∈ T', vecDot (dat.deta ν z' y) (Qd z' y) := by
    filter_upwards [ae_restrict_mem hBm, ae_restrict_of_ae hdivF, ae_restrict_of_ae hsum0,
      ae_restrict_of_ae hwx] with y hy hdy hs0 hwy
    have hDz : ∀ z', z' ∉ T' → dat.deta ν z' y = 0 := fun z' hz' =>
      hwy.2.2.1 z' (hout y hy z' hz')
    have s1 : Function.support (fun z' => vecDot (dat.deta ν z' y)
        (jQ p kit dat n σ Pm st ω ν z' y)) ⊆ ↑T' := by
      intro z' hz'
      by_contra h
      refine hz' ?_
      simp only [hDz z' h]
      simp [vecDot]
    have s2 : Function.support (fun z' => dat.deta ν z' y) ⊆ ↑T' := by
      intro z' hz'
      by_contra h
      exact hz' (hDz z' h)
    have e3 : ∑ z' ∈ T', dat.deta ν z' y = 0 := by
      rw [← finsum_eq_sum_of_support_subset _ s2]; exact hs0
    rw [hdy, finsum_eq_sum_of_support_subset _ s1]
    exact (newres_vecDot_sum_sub T' (fun z' => dat.deta ν z' y)
      (fun z' => jQ p kit dat n σ Pm st ω ν z' y) _ e3).symm
  have hsubK : eBall x S ⊆ Metric.closedBall x S := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hS.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_vecEuclideanNorm (y - x) i).trans (le_of_lt hy)
  have hJm : VecMemLp (2 * d : ℕ) (eBall x S) (jNu p kit dat n σ Pm st ω ν) := fun j =>
    (((hdat.2.2.2.2.1 ν hν).2.2.1 _ (isCompact_closedBall x S)).1 j).mono_measure
      (Measure.restrict_mono hsubK le_rfl)
  have hJ₀m : VecMemLp (2 * d : ℕ) (eBall x S) (jQ p kit dat n σ Pm st ω ν z₀) := fun j =>
    (hQmem4 z₀ j).mono_measure (Measure.restrict_mono hsub4₀ le_rfl)
  have hWnn : 0 ≤ Aw / S ^ d := div_nonneg hAw.le (pow_nonneg hS.le _)
  have hbnn : 0 ≤ 1.1 ^ d * (Cdf * (1 + (n : ℝ)) * Cov * e) := by positivity
  obtain ⟨hPd, hRd⟩ := hconvF kit (hMoll.trans hRef.symm) hS x T' hWnn hcardT' hbnn
    (fun z' y => etaPart st S z' y) (fun z' y => dat.deta ν z' y) Qd
    (jNu p kit dat n σ Pm st ω ν) (jQ p kit dat n σ Pm st ω ν z₀) (dat.divJ ν)
    hwts hQb hmeas hJ hdivx hJm hJ₀m
  -- the smooth current at `x`
  have hP0 : S * vecEuclideanNorm (fun j => ∫ y, mollifierScaled kit.mollifier S (x - y) *
      jQ p kit dat n σ Pm st ω ν z₀ y j) ≤
      Real.sqrt d * ((2 + Cpt * Cb₀ * (1 + d / 4) * (1 + (n : ℝ))) * e) := by
    have hB0 : 0 ≤ (2 + Cpt * Cb₀ * (1 + d / 4) * (1 + (n : ℝ))) * e := by positivity
    have hcoord : ∀ i, |∫ y, mollifierScaled kit.mollifier S (x - y) *
        jQ p kit dat n σ Pm st ω ν z₀ y i| ≤
        ((2 + Cpt * Cb₀ * (1 + d / 4) * (1 + (n : ℝ))) * e) / S := by
      intro i
      rw [le_div_iff₀ hS]
      have h1 := (hpole i).trans hpoleb
      calc _ = |S * ∫ y, mollifierScaled kit.mollifier S (x - y) *
            jQ p kit dat n σ Pm st ω ν z₀ y i| := by rw [abs_mul, abs_of_pos hS]; ring
        _ ≤ _ := h1
    have h1 : ‖fun j => ∫ y, mollifierScaled kit.mollifier S (x - y) *
        jQ p kit dat n σ Pm st ω ν z₀ y j‖ ≤
        ((2 + Cpt * Cb₀ * (1 + d / 4) * (1 + (n : ℝ))) * e) / S :=
      (pi_norm_le_iff_of_nonneg (div_nonneg hB0 hS.le)).mpr fun i => by
        rw [Real.norm_eq_abs]; exact hcoord i
    have h2 := (vecEuclideanNorm_le_sqrt_natCast_mul_norm (fun j => ∫ y,
      mollifierScaled kit.mollifier S (x - y) * jQ p kit dat n σ Pm st ω ν z₀ y j)).trans
      (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    calc _ ≤ S * (Real.sqrt d * (((2 + Cpt * Cb₀ * (1 + d / 4) * (1 + (n : ℝ))) * e) / S)) :=
          mul_le_mul_of_nonneg_left h2 hS.le
      _ = _ := by field_simp
  have hg : gNu p kit dat n σ Pm st ω ν x =
      matTVec (trialCoeff σ Pm st ω x)
        (∑ᶠ z', trialPhi p dat n σ Pm st ω ν z' x • dat.deta ν z' x) +
      (fun j => (∫ y, mollifierScaled kit.mollifier S (x - y) * jNu p kit dat n σ Pm st ω ν y j) -
        ∫ y, mollifierScaled kit.mollifier S (x - y) * jQ p kit dat n σ Pm st ω ν z₀ y j) +
      (fun j => ∫ y, mollifierScaled kit.mollifier S (x - y) *
        jQ p kit dat n σ Pm st ω ν z₀ y j) -
      fun j => ∫ y, dGammaS kit S (x - y) j * dat.divJ ν y := by
    funext j
    simp only [gNu, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hg]
  have hfin := newres_norm_four_le S hS.le _ _ _ _ hB1 hPd hP0 hRd
  refine hfin.trans ?_
  have hn1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hY1 : (1 : ℝ) ≤ 1 + Cov := by linarith only [hCov]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsq : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hd1]
  have hAwA : Aw ≤ A := le_max_left _ _
  have hXY : 0 ≤ (1 + (n : ℝ)) * (1 + Cov) := by positivity
  set X : ℝ := 1 + (n : ℝ) with hX
  set Y : ℝ := 1 + Cov with hY
  set Q' : ℝ := Cpt * Cb₀ * (1 + d / 4) with hQ'
  have hQ0 : 0 ≤ Q' := by positivity
  have hX0 : 0 ≤ X := by linarith only [hn1]
  have hXY1 : 1 ≤ X * Y := by nlinarith only [hn1, hY1]
  have hh5 : Cov * e ≤ Y * e := mul_le_mul_of_nonneg_right (by linarith only [hY]) he0
  have hCovXY : Cov * e ≤ X * Y * e := by
    have : Y * e ≤ X * Y * e := mul_le_mul_of_nonneg_right
      (by nlinarith only [hn1, hY1]) he0
    exact hh5.trans this
  have t1 : 2 * Aw * (Cov * e) ≤ 2 * Aw * (X * Y * e) :=
    mul_le_mul_of_nonneg_left hCovXY (by positivity)
  have hK : 0 ≤ Ccv * 11 ^ d * 1.1 ^ d * Cdf := by positivity
  have h6 : X * (Cov * e) ≤ X * (Y * e) := mul_le_mul_of_nonneg_left hh5 hX0
  have h7 : Aw * (X * (Cov * e)) ≤ A * (X * (Y * e)) :=
    mul_le_mul hAwA h6 (mul_nonneg hX0 (mul_nonneg hCov he0)) hA0
  have t2 : Ccv * (11 ^ d * Aw) * (1.1 ^ d * (Cdf * X * Cov * e)) ≤
      (Ccv * 11 ^ d * 1.1 ^ d * Cdf) * (A * (X * Y * e)) := by
    have := mul_le_mul_of_nonneg_left h7 hK
    calc _ = (Ccv * 11 ^ d * 1.1 ^ d * Cdf) * (Aw * (X * (Cov * e))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h8 : 2 + Q' * X ≤ (2 + Q') * (X * Y) := by
    nlinarith only [mul_nonneg (mul_nonneg hQ0 hX0) (sub_nonneg.2 hY1), hXY1]
  have t3 : Real.sqrt d * ((2 + Q' * X) * e) ≤ d * ((2 + Q') * (X * Y) * e) := by
    have h9 : (2 + Q' * X) * e ≤ (2 + Q') * (X * Y) * e := mul_le_mul_of_nonneg_right h8 he0
    have h10 : 0 ≤ (2 + Q') * (X * Y) * e := by positivity
    calc _ ≤ Real.sqrt d * ((2 + Q') * (X * Y) * e) := mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq h10
  have hR : Cfin * X * Y * e = 2 * Aw * (X * Y * e) +
      2 * ((Ccv * 11 ^ d * 1.1 ^ d * Cdf) * (A * (X * Y * e))) +
      d * ((2 + Q') * (X * Y) * e) := by
    rw [hCfin]; ring
  linarith only [t1, t2, t3, hR]

/-- **`e.upd.g`** (Section 11), target (2): `S ‖𝐠_ν‖_{L^∞(Q_{R_ν+S})} ≤ C (1+n) r^{0.99δ₁} l^{-1/2} d_ν`,
under `(H-inc)`, `(H-ov)`, `(H-cmp)`, `(H-sub)`. The constant is `C (1 + Cov)`; `Cov` is the constant
of `(H-ov)`. -/
theorem newres_g_bound (hd : 3 ≤ d) :
    ∃ κ₀ : KitConstants d, ∀ κ : KitConstants d, κ₀.NumLE κ →
      ∃ C₂ C : ℝ, 0 < C₂ ∧ 0 ≤ C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ), 18 * C₂ ≤ E.cCap →
      ∀ (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
        (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) (Cov : ℝ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      kit.mollifier = κ.mollifier → LiftSpec κ p kit.lift → κ.Standing p →
      IsAdmissibleHierarchy T n st.labels → InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 →
      |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm → st.fields.IsRepresentative →
      (∀ x, 0 < st.fields.rho x) → (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω → ν < nSub d → 0 ≤ Cov →
      -- (H-inc): `e.upd.incoming` at `ν` (Section 11)
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) (workSideBefore p n ν) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (dat.f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      -- (H-ov): `e.upd.overlap` (Section 11)
      (∀ z₀ z'' : Fin d → ℤ,
        latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        vecEuclideanNorm (latticePoint z'' - latticePoint z₀) ≤ 2.1 * S →
        eLpNorm (fun x => trialPhi p dat n σ Pm st ω ν z'' x - trialPhi p dat n σ Pm st ω ν z₀ x) ⊤
            (volume.restrict (eBall (latticePoint z₀) (1.8 * S))) +
          ENNReal.ofReal S * vecAvgLpNorm (4 * d : ℕ) (eBall (latticePoint z₀) (1.5 * S))
            (vecIndicator (Vext p st.labels) fun x =>
              trialDPhi p dat n σ Pm st ω ν z'' x - trialDPhi p dat n σ Pm st ω ν z₀ x) ≤
          ENNReal.ofReal (Cov * ovBound p n ν)) →
      -- (H-cmp): `e.upd.compare` (Section 11) for the test pairs `(0, S Φ_S(x - ·) e_i)`
      (∀ (z₀' : Fin d → ℤ), latticePoint z₀' ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) →
        ∀ (x : Vec d) (i' : Fin d), vecEuclideanNorm (x - latticePoint z₀') ≤ S / 2 →
        ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d) (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d)
          (Y a : (Fin d → ℤ) → Vec d),
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (fun _ => 1)
          (currentTest kit.mollifier S i' x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw →
        IsDirichletSolution (eBall (latticePoint z₀') (6 * S)) (trialCoeff σ Pm st ω)
          (fun y => matVecMul (trialCoeff σ Pm st ω y)
            (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y))
          (fun _ => 0) (fun _ => 0) (fun _ => 0) Ψ DΨ →
        (∀ k, IsCellMass p kit n ν Pm st ω (dat.f ν) (cellCenter p n z k) (Y k)) →
        (∀ k, (inSelector p n ν (latticePoint z₀') (cellCenter p n z k) →
            a k = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
              (currentTest kit.mollifier S i' x y + Dw y)) ∧
          (¬ inSelector p n ν (latticePoint z₀') (cellCenter p n z k) → a k = 0)) →
        |(∫ y in eBall (latticePoint z₀') (6 * S), vecDot (dat.f ν y)
              (testVtilde p st S z₀' dat.dlam (currentTest kit.mollifier S i' x) y + DΨ y)) -
            ∑ᶠ k, vecDot (a k) (Y k)| ≤
          p.S.r n ^ (-(0.18 * p.K.tau p.α)) * substepRatio p n ν * substepD p n ν) →
      -- (H-sub): the substep test `e.substep.tests` at `z`
      substepTest p kit n ν Pm st ω (dat.f ν) z →
      ∀ᵐ x ∂volume.restrict (cube (latticePoint z) (workSide p n ν + S)),
        S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤
          C * (1 + (n : ℝ)) * (1 + Cov) * ovBound p n ν := by
  obtain ⟨κ₀, h⟩ := newres_g_bound_caps hd
  refine ⟨κ₀, fun κ hκ => ?_⟩
  obtain ⟨C₂, C, h1, h2, h⟩ := h κ hκ
  refine ⟨C₂, C, h1, h2, ForHierarchyScales.mono h ?_⟩
  intro K α T hK E η Λ hE kit dat n σ Pm st ω ν z Cov
  dsimp only
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
  exact (hK E η Λ hE kit dat n σ Pm st ω ν z Cov a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    a15 a16 a17 a18 a19 a20).2

end IsotropicDrift.Construction

end
