/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.LinDataAE
import IsotropicDrift.Proofs.UpdateExists.Trial
import IsotropicDrift.Proofs.UpdateExists.WeakUnique
import IsotropicDrift.Proofs.UpdateBounds.HoleCount
import IsotropicDrift.Proofs.UpdateExists.LinPatchUnique
import IsotropicDrift.Proofs.UpdateLifts.TrialLiftDomain
import IsotropicDrift.Proofs.UpdateLinear.HoleGeometry
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# One substep of `d.update` is unique (Section 11)

Two data satisfying the substep clause, with `f_N =ᵐ f'_N`, have a.e. equal trials, thresholds
`ϑ_z`, currents `𝐉_N`, divergences, forcings `𝐠_N`, linear corrections and `f_{N+1}`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The a.e. determination of the objects of one substep. -/
structure SliceAE (p : ConstructionParams d) (kit : Kit d) (dat dat' : UpdateData d) (n : ℕ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : ℕ) : Prop where
  trial : TrialAE p dat dat' n ν
  cap : ∀ z : Fin d → ℤ, capTheta p dat n σ Pm st ω ν z = capTheta p dat' n σ Pm st ω ν z
  jNu : jNu p kit dat n σ Pm st ω ν =ᵐ[volume] jNu p kit dat' n σ Pm st ω ν
  divJ : dat.divJ ν =ᵐ[volume] dat'.divJ ν
  gNu : gNu p kit dat n σ Pm st ω ν =ᵐ[volume] gNu p kit dat' n σ Pm st ω ν
  lin : ∀ D ∈ selectedHoles p n Pm st ω,
    (dat.lin ν D).w =ᵐ[volume] (dat'.lin ν D).w ∧ (dat.lin ν D).P =ᵐ[volume] (dat'.lin ν D).P ∧
      (dat.lin ν D).E =ᵐ[volume] (dat'.lin ν D).E
  fNext : dat.f (ν + 1) =ᵐ[volume] dat'.f (ν + 1)

theorem patchData_zero_off {D : Hole d} {c : Vec d → Mat d} {F : Vec d → Vec d} {v : Vec d → ℝ}
    {Dv ξ : Vec d → Vec d} (h : PatchData D c F v Dv ξ) :
    ∀ᵐ x ∂volume, x ∉ D.carrier → v x = 0 ∧ Dv x = 0 ∧ ξ x = 0 := by
  obtain ⟨S, -, hS, hz⟩ := h.2.2.2.2.2.1
  filter_upwards [hz] with x hx hxD
  exact hx fun h => hxD (hS h)

private theorem locInt_of_vecMemLp_top {F : Vec d → Vec d} (hF : VecMemLp ⊤ univ F) (i : Fin d) :
    LocallyIntegrable (fun x => F x i) volume := by
  have h := hF i
  rw [Measure.restrict_univ] at h
  exact h.locallyIntegrable le_top

/-- **One substep of `d.update` is unique** (Section 11). -/
def UpdateStepUniqueSpec (κ : KitConstants d) (K : DimensionalConstants d) (α : ℝ)
    (T : ScaleParameters K α) : Prop :=
  ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
    (st : State d) (ω : Realization d) (dat dat' : UpdateData d) (N : ℕ),
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  KitSpec κ p kit → IsAdmissibleHierarchy T n st.labels →
  InRealizationSpace Λ ω → 1 ≤ Λ → Λ ≤ 1 + K.c0 →
  |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
  st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
  (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
  (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
    vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
      (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
        vecEuclideanNorm ξ) →
  (∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm) →
  LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier) →
  (∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
    z ∉ closure D.carrier) →
  (∀ D ∈ selectedHoles p n Pm st ω, ∀ (F F' : Vec d → Vec d) (v v' : Vec d → ℝ)
    (Dv Dv' ξ ξ' : Vec d → Vec d),
    PatchData D (st.coeff ω) F v Dv ξ → PatchData D (st.coeff ω) F' v' Dv' ξ' →
    F =ᵐ[volume.restrict D.carrier] F' → v =ᵐ[volume] v' → Dv =ᵐ[volume] Dv' →
    ξ =ᵐ[volume] ξ' →
    ∀ out out' : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω) F v Dv ξ out →
      IsPatchOut p kit n st.labels 0 D (st.coeff ω) F' v' Dv' ξ' out' →
      out.w =ᵐ[volume] out'.w ∧ out.P =ᵐ[volume] out'.P ∧ out.E =ᵐ[volume] out'.E) →
  (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
    HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
  (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat'.dlam i) ∧
    HasWeakGradientOn univ (lamAnn p st i) (dat'.dlam i)) →
  (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta N z) ∧
    HasWeakGradientOn univ (etaPart st (substepScale p n (N + 1)) z) (dat.deta N z)) →
  (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat'.deta N z) ∧
    HasWeakGradientOn univ (etaPart st (substepScale p n (N + 1)) z) (dat'.deta N z)) →
  (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat.f N)) →
  (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat'.f N)) →
  dat.f N =ᵐ[volume] dat'.f N →
  SubstepClause p kit dat n σ Pm st ω N → SubstepClause p kit dat' n σ Pm st ω N →
  SliceAE p kit dat dat' n σ Pm st ω N

theorem update_step_unique (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
    ForHierarchyScales d fun K α T => 4 * K.cEff ≤ c₂ → UpdateStepUniqueSpec κ K α T := by
  classical
  obtain ⟨c₂, h0, H2⟩ := update_trial_unique hd
  refine ⟨c₂, h0, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
    (ForHierarchyScales.and H2 (ForHierarchyScales.and (updRes_geometry hd)
    (ForHierarchyScales.and (trial_lift_domain hd) (hole_subset_trial_ball hd)))))
  intro K α T ⟨hstand, htu, hgeo, hdomain, hhole⟩ hcE
  unfold UpdateStepUniqueSpec
  intro E η Λ kit n σ Pm st ω dat dat' N
  dsimp only
  intro hκ hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 hlinU hdl hdl' hde hde' hfL hfL' hff
    hcl hcl'
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  obtain ⟨⟨htr, hdiv, hJloc, hlinP⟩, hnext⟩ := hcl
  obtain ⟨⟨htr', hdiv', hJloc', hlinP'⟩, hnext'⟩ := hcl'
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  have hS := hG.scale_pos N
  -- the trials
  have hTA : TrialAE p dat dat' n N := by
    refine ⟨hff, fun z => ?_, fun z => ?_⟩
    · exact (htu hcE E η Λ n σ Pm st ω hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 (dat.f N)
        (dat'.f N) hfL hff N z _ _ _ _ (htr z).1 (htr' z).1).1
    · exact (htu hcE E η Λ n σ Pm st ω hH hω hΛ1 hΛ hσ hPm hrep hρ hskew hH3 hG1 hG2 hG3 (dat.f N)
        (dat'.f N) hfL hff N z _ _ _ _ (htr z).1 (htr' z).1).2
  -- the cutoff gradients
  have hdlam_ae : ∀ i ∈ oldRoots p st, dat.dlam i =ᵐ[volume] dat'.dlam i := fun i hi =>
    weakGradient_ae_unique (hdl i hi).2 (hdl' i hi).2 (locInt_of_vecMemLp_top (hdl i hi).1)
      (locInt_of_vecMemLp_top (hdl' i hi).1)
  have hdeta_ae : ∀ z : Fin d → ℤ, dat.deta N z =ᵐ[volume] dat'.deta N z := fun z =>
    weakGradient_ae_unique (hde z).2 (hde' z).2 (locInt_of_vecMemLp_top (hde z).1)
      (locInt_of_vecMemLp_top (hde' z).1)
  -- the annular lifts
  have hlift : ∀ z : Fin d → ℤ, ∀ i ∈ annIndex p st (substepScale p n (N + 1)) z,
      liftZI p kit dat n σ Pm st ω N z i =ᵐ[volume] liftZI p kit dat' n σ Pm st ω N z i := by
    intro z i hi
    have hD := hdomain E η Λ dat n σ Pm st ω N z hH hω hΛ1 hσ hPm hrep hρ hskew hdl hfL (htr z).1
      (htr z).2 i hi
    have hD' := hdomain E η Λ dat' n σ Pm st ω N z hH hω hΛ1 hσ hPm hrep hρ hskew hdl' hfL'
      (htr' z).1 (htr' z).2 i hi
    refine liftZI_ae_congr hκ.1 (hstand E η Λ) (oldBalls_isFixedObstacleBalls p n st hH) hD.1
      hD.2.1 hD'.2.1 ?_
    have hAB : clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) ⊆
        eBall (latticePoint z) (6 * substepScale p n (N + 1)) := fun x hx =>
      lt_trans (show vecEuclideanNorm (x - latticePoint z) < 4 * _ from
        clearA_subset_of_annIndex hi hx.1) (by linarith only [hS])
    have h1 := ae_restrict_of_ae_restrict_of_subset hAB
      (hTA.trialQ (σ := σ) (Pm := Pm) (st := st) (ω := ω) z)
    filter_upwards [h1, ae_restrict_of_ae (hdlam_ae i hi.1)] with x hx hx'
    rw [hx, hx']
  -- the currents
  have hJ := jNu_ae_congr (kit := kit) (σ := σ) (Pm := Pm) (ω := ω) hG hTA hlift
  have hdivJ : dat.divJ N =ᵐ[volume] dat'.divJ N := weakDivergence_ae_unique hdiv hdiv' hJ
  have hg := gNu_ae_congr (kit := kit) (σ := σ) (Pm := Pm) (ω := ω) hTA hJ hdivJ hdeta_ae
    (fun z => deta_ae_zero_off hG (hde z).2 (locInt_of_vecMemLp_top (hde z).1))
    (fun z => deta_ae_zero_off hG (hde' z).2 (locInt_of_vecMemLp_top (hde' z).1))
  have hcap : ∀ z, capTheta (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) dat n σ Pm st ω N z =
      capTheta (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) dat' n σ Pm st ω N z :=
    fun z => hTA.capTheta z
  -- the linear corrections
  have hlinE : ∀ D ∈ selectedHoles p n Pm st ω,
      (dat.lin N D).w =ᵐ[volume] (dat'.lin N D).w ∧ (dat.lin N D).P =ᵐ[volume] (dat'.lin N D).P ∧
        (dat.lin N D).E =ᵐ[volume] (dat'.lin N D).E := by
    intro D hD
    have hDz : ∀ z : Fin d → ℤ, etaPart st (substepScale p n (N + 1)) z D.rootCenter ≠ 0 →
        D.carrier ⊆ eBall (latticePoint z) (6 * substepScale p n (N + 1)) := fun z hz x hx =>
      lt_trans (show vecEuclideanNorm (x - latticePoint z) < 2 * _ from
        hhole E η Λ n st hH N D hD.1 z hz hx) (by linarith only [hS])
    have hpd := (hlinP D hD).1
    have hpd' := (hlinP' D hD).1
    have hlD := linData_ae_congr (kit := kit) (σ := σ) (Pm := Pm) (ω := ω) hTA hG D hDz hlift
      hdlam_ae
    have hz1 := patchData_zero_off hpd
    have hz2 := patchData_zero_off hpd'
    refine hlinU D hD _ _ _ _ _ _ _ _ hpd hpd' (ae_restrict_of_ae hg) ?_ ?_ ?_ _ _ (hlinP D hD)
      (hlinP' D hD)
    · filter_upwards [hlD, hz1, hz2] with x hx h1 h2
      by_cases hxD : x ∈ D.carrier
      · exact (hx hxD).1
      · rw [(h1 hxD).1, (h2 hxD).1]
    · filter_upwards [hlD, hz1, hz2] with x hx h1 h2
      by_cases hxD : x ∈ D.carrier
      · exact (hx hxD).2.1
      · rw [(h1 hxD).2.1, (h2 hxD).2.1]
    · filter_upwards [hlD, hz1, hz2] with x hx h1 h2
      by_cases hxD : x ∈ D.carrier
      · exact (hx hxD).2.2
      · rw [(h1 hxD).2.2, (h2 hxD).2.2]
  -- `f_{N+1}`
  have hEall : ∀ᵐ x ∂volume, ∀ D ∈ selectedHoles p n Pm st ω,
      (dat.lin N D).E x = (dat'.lin N D).E x :=
    (ae_ball_iff ((holes_countable hG).mono fun D hD => hD.1)).mpr fun D hD => (hlinE D hD).2.2
  refine ⟨hTA, hcap, hJ, hdivJ, hg, hlinE, ?_⟩
  refine hnext.trans (EventuallyEq.trans ?_ hnext'.symm)
  filter_upwards [hff, hg, hEall] with x hx1 hx2 hx3
  unfold vecIndicator
  by_cases hxU : x ∈ (Pm ∪ holeUnion p st)ᶜ
  · rw [ite_eq_left hxU, ite_eq_left hxU]
    beta_reduce
    rw [hx1, hx2, finsum_mem_congr rfl hx3]
    simp only [hcap]
    rfl
  · rw [ite_eq_right hxU, ite_eq_right hxU]

end IsotropicDrift.Construction

end
