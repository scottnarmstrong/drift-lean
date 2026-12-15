/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Block
public import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
public import IsotropicDrift.Proofs.UpdateBounds.VLinBound
public import IsotropicDrift.Proofs.UpdateBounds.PatchScalarBound
public import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm
public import IsotropicDrift.Proofs.UpdateBounds.DfArithmetic
public import IsotropicDrift.Proofs.UpdateBounds.ScaleArith
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Prefixes
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Proofs.UpdateTrialClose.Representative
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateSolve.TrialFields
import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Coefficient
import IsotropicDrift.Foundations.PatchCore.Uniqueness
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.UpdateBounds.EnergyBound
import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Proofs.UpdateBounds.PrefixCombine
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Foundations.UpdatePartition.CurrentK3
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.UpdateBounds.ChiCore
import IsotropicDrift.Proofs.UpdateBounds.LinearW
import IsotropicDrift.Proofs.UpdateBounds.LinearBounds
import IsotropicDrift.Proofs.UpdateBounds.LinearChi
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Currents
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.UpdateBounds.HoleCount

/-!
# `‖w_{ν,D}‖_∞ ≤ 3 C_cap M` and `‖χ_lin - 1‖_∞ ≤ ¼ Λ_n M` for the linear block (Section 11)

The results `linear_w_core`, `linear_w_bound`, `trialClose_linear_w_bound_of_trialQ`,
`trialClose_linear_chi_bound_of_trialQ` with the hypothesis `IsUpdateData` replaced by its linear
block `UpdateLinearBlock` (the proofs use no other clause).
Ported from `UpdateBounds/LinearW`, `UpdateBounds/LinearBounds`, `UpdateTrialClose/Linear` of this library.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations RoughDrift

variable {d : ℕ}

/-- Continuous representatives of all the trials of a run, simultaneously. -/
theorem linb_continuous_trials (hd : 2 ≤ d) {p : ConstructionParams d}
    {kit : Kit d} {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} (hdat : UpdateLinearBlock p kit dat n σ Pm st ω) {ν : ℕ} (hν : ν < nSub d) :
    ∃ φ : (Fin d → ℤ) → Vec d → ℝ, ∀ z : Fin d → ℤ, φ z =ᵐ[volume] dat.phi ν z ∧
      ContinuousOn (φ z) (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
  have h : ∀ z : Fin d → ℤ, ∃ v : Vec d → ℝ, v =ᵐ[volume] dat.phi ν z ∧
      ContinuousOn v (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
    intro z
    have h6 : 0 < 6 * substepScale p n (ν + 1) := by
      unfold substepScale ScaleParameters.r
      positivity
    exact trialClose_exists_continuousOn_of_dirichlet hd (HarnackCore.isOpen_eBall _ h6)
      ((hdat.2.2.2.2 ν hν).1 z).1 ((hdat.2.2.2.2 ν hν).1 z).2
  choose φ hφ using h
  exact ⟨φ, hφ⟩


/-- **The current bounds of a substep** (Section 11), as
`update_current_skew_gradient_bounds` but without the continuity of the stored trial values. -/
theorem linb_current_skew_gradient_bounds (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ → ℝ, (∀ a > 0, 0 ≤ C a) ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      let J := jNu p kit dat n σ Pm st ω ν
      let b := C E.cCap * (1 + (n : ℝ)) * M
      kit.mollifier = κ.mollifier →
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      1 ≤ Λ → Λ ≤ 1 + K.c0 → InRealizationSpace Λ ω →
      |σ - 1| ≤ 2 * K.cEff →
      (∀ x, 0 < st.fields.rho x) →
      (∀ᵐ x ∂volume, x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      UpdateLinearBlock p kit dat n σ Pm st ω →
      (∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z)) →
      (∀ x, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) J ≤ ENNReal.ofReal b) ∧
      (∀ x, matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ b) ∧
      (∀ᵐ x ∂volume, S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ b) := by
  obtain ⟨C, hC, h⟩ := update_current_skew_gradient_bounds hd κ
  refine ⟨C, hC, ?_⟩
  apply ForHierarchyScales.mono h
  intro K α T h E η Λ kit dat n σ Pm st ω ν p S M J b hMoll hLift hStanding hH hΛ₁ hΛ hω hσ hρ
    hh hdat hq
  obtain ⟨φ, hφ⟩ := linb_continuous_trials (by omega) hdat ν.isLt
  -- the data with the continuous representatives of the trials of substep `ν`
  let dat' : UpdateData d := { dat with phi := Function.update dat.phi ν.val φ }
  have hphi : dat'.phi ν.val = φ := Function.update_self ..
  have hae : ∀ (μ : ℕ) (z : Fin d → ℤ), dat'.phi μ z =ᵐ[volume] dat.phi μ z := by
    intro μ z
    by_cases hμ : μ = ν.val
    · subst hμ
      rw [hphi]
      exact (hφ z).1
    · exact Filter.EventuallyEq.of_eq (congrFun (Function.update_of_ne hμ _ _) z)
  have hcap : ∀ (μ : ℕ) (z : Fin d → ℤ),
      capTheta p dat' n σ Pm st ω μ z = capTheta p dat n σ Pm st ω μ z := by
    intro μ z
    have he : eLpNorm (dat'.phi μ z) ⊤
          (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (μ + 1)))) =
        eLpNorm (dat.phi μ z) ⊤
          (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (μ + 1)))) :=
      eLpNorm_congr_ae (ae_restrict_of_ae (hae μ z))
    unfold capTheta
    rw [he]
  have hQ : ∀ z : Fin d → ℤ,
      trialQ p dat' n σ Pm st ω ν z = trialQ p dat n σ Pm st ω ν z := by
    intro z
    funext x
    unfold trialQ
    rw [hcap]
  have hJ : jNu p kit dat' n σ Pm st ω ν = jNu p kit dat n σ Pm st ω ν := by
    funext x
    unfold jNu jQ liftZI
    simp only [hQ]
    rfl
  have hjj : jjNu p kit dat' n σ Pm st ω ν = jjNu p kit dat n σ Pm st ω ν := by
    funext x
    unfold jjNu
    rw [hJ]
  have hg : gNu p kit dat' n σ Pm st ω ν =ᵐ[volume] gNu p kit dat n σ Pm st ω ν := by
    have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ z : Fin d → ℤ,
        dat'.phi ν z x = dat.phi ν z x := ae_all_iff.mpr fun z => hae ν z
    filter_upwards [hall] with x hx
    have ht : ∀ z : Fin d → ℤ, trialPhi p dat' n σ Pm st ω ν z x =
        trialPhi p dat n σ Pm st ω ν z x := by
      intro z
      unfold trialPhi
      rw [hcap, hx]
    unfold gNu
    simp only [ht, hJ]
    rfl
  have hres := h E η Λ kit dat' n σ Pm st ω ν hMoll hLift hStanding hH hΛ₁ hΛ hω hσ hρ hh
    hdat.2.2.1 (fun z => hdat.2.2.2.1 ν.val ν.isLt z) (fun z => by
      have hsol := ((hdat.2.2.2.2 ν.val ν.isLt).1 z).1
      refine ⟨?_, ?_, ?_⟩
      · rw [hphi]
        exact (hφ z).2
      · rw [hQ]
        exact hq z
      · exact trialClose_isDirichletSolution_congr_value hsol
          (ae_restrict_of_ae (hae ν z)))
    (by
      rw [hJ]
      exact (hdat.2.2.2.2 ν.val ν.isLt).2.1)
  obtain ⟨h1, h2, h3⟩ := hres
  rw [hJ] at h1
  rw [hjj] at h2
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3, hg] with x hx hx'
  rw [hx'] at hx
  exact hx


/-- `1_D F ∈ L²(B)` for `F ∈ L^{2d}(D)`. -/
theorem linb_memVectorL2On_vecIndicator_hole (hd : 3 ≤ d) {D : Hole d} {R : ℝ} (hDo : IsOpen D.carrier)
    (hRpos : 0 < R) {F : Vec d → Vec d} (hF : VecMemLp (2 * d : ℕ) D.carrier F) :
    MemVectorL2On (eBall D.rootCenter (1.8 * R)) (vecIndicator D.carrier F) := by
  classical
  let B := eBall D.rootCenter (1.8 * R)
  have hB : Bornology.IsBounded B :=
    (Foundations.HarnackCore.eBall_closure_compact D.rootCenter
      (by linarith only [hRpos] : 0 < 1.8 * R)).isBounded.subset subset_closure
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  intro i
  have hI : MemLp (D.carrier.indicator (fun x => F x i)) (2 * d : ℕ) volume :=
    (memLp_indicator_iff_restrict hDo.measurableSet).mpr (hF i)
  have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  apply ((hI.mono_measure Measure.restrict_le_self).mono_exponent hq).ae_eq
  exact ae_of_all _ fun x => by
    change D.carrier.indicator (fun y => F y i) x = vecIndicator D.carrier F x i
    by_cases hx : x ∈ D.carrier
    · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
    · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]


/-- **The sup bound of the linear correction at fixed parameters** (Section 11): given the
consequence of `l.patch`(a) used there (the `L^∞` bound of `d_F`), the geometry of the
hierarchy, the cap bound `|v| ≤ 2 C_cap M` and `S|𝐠_ν| ≤ c₃ (1+n) M`, one has `|w_{ν,D}| ≤ 3 C_cap M`
when `((1.01)^{1/2} C_d ω_d^{1/(2d)} c₃ / C_cap)(1+n) r^{2δ₁} r_n ≤ s_{ν+1}`. -/
theorem linb_w_core (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d} {C : ℝ}
    (hC : 1 ≤ C) {dat : UpdateData d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} {ν : ℕ} {D : Hole d} {M c3 : ℝ} (hM : 0 ≤ M) (hc3 : 0 ≤ c3)
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hrep : st.fields.IsRepresentative) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hdat : UpdateLinearBlock p kit dat n σ Pm st ω) (hν : ν < nSub d)
    (hD : D ∈ selectedHoles p n Pm st ω) (hG : UpdResGeom p n st)
    (hpatch : ∀ D ∈ holes p st.labels,
      PatchHyp p C n st.labels 0 D ω.a st.fields.rho st.fields.drho st.fields.h st.fields.dh →
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D (st.coeff ω) F v Dv ξ →
        ∀ out : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω) F v Dv ξ out →
        ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius))
            (fun x => (st.coeff ω x).transpose) (vecIndicator D.carrier F)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
          ENNReal.ofReal (D.rootRadius ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume ≤
            ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F)
    (hwsup : ∀ (tr : ℕ) (c : Vec d → Mat d) (F : Vec d → Vec d) (v : Vec d → ℝ)
      (Dv ξ : Vec d → Vec d) (out : PatchOut d),
      IsPatchOut p kit n st.labels tr D c F v Dv ξ out →
      ∃ (dF : Vec d → ℝ) (DdF : Vec d → Vec d),
        IsDirichletSolution (eBall D.rootCenter (1.8 * D.rootRadius)) (fun x => (c x).transpose)
          (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
        ∀ (Av B : ℝ), 0 ≤ B → (∀ᵐ x ∂volume, |v x| ≤ Av) →
          (∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)), |dF x| ≤ B) →
          ∀ᵐ x ∂volume, |out.w x| ≤ Av + B)
    (hv : ∀ᵐ x ∂(volume : Measure (Vec d)),
      |vLin p dat n σ Pm st ω ν D x| ≤ 2 * (p.E.cCap * M))
    (hgb : ∀ᵐ x ∂(volume : Measure (Vec d)),
      substepScale p n (ν + 1) * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤
        c3 * (1 + (n : ℝ)) * M)
    (harith : (Real.sqrt 1.01 * p.E.cDepth * (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * c3 /
        p.E.cCap) * (1 + (n : ℝ)) * p.S.r n ^ (2 * p.K.delta1 p.α) * p.S.r n ≤
      substepScale p n (ν + 1)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), |(dat.lin ν D).w x| ≤ 3 * (p.E.cCap * M) := by
  classical
  have hd0 : 0 < d := by omega
  have hDholes : D ∈ holes p st.labels := hD.1
  obtain ⟨hDo, hDc, hRpos, hRle, hDsub, -⟩ := hG.hole D hDholes
  have hlin := (hdat.2.2.2.2 ν hν).2.2.2.1 D hD
  have hPH := patchHyp_of_state hd hC hω hΛ1 hΛ hrep hρ hskew hH3 hDo hRpos
    (fun x hx => (hD.2.2.2 x hx).1)
  have hData : PatchData D (st.coeff ω) (gNu p kit dat n σ Pm st ω ν)
      (vLin p dat n σ Pm st ω ν D) (dvLin p dat n σ Pm st ω ν D)
      (xiLin p kit dat n σ Pm st ω ν D) := hlin.1
  obtain ⟨dF', DdF', hsol', hbound⟩ := hpatch D hDholes hPH _ _ _ _ hData _ hlin
  obtain ⟨dF, DdF, hsolW, hsup⟩ := hwsup 0 _ _ _ _ _ _ hlin
  have hcapnn : 0 ≤ p.E.cCap * M := mul_nonneg p.E.cCap_pos.le hM
  have hS : 0 < substepScale p n (ν + 1) := by
    unfold substepScale ScaleParameters.r
    positivity
  set R := D.rootRadius with hRdef
  set S := substepScale p n (ν + 1) with hSdef
  have hBo : IsOpen (eBall D.rootCenter (1.8 * R)) :=
    Foundations.HarnackCore.isOpen_eBall _ (by linarith only [hRpos])
  have hBb : Bornology.IsBounded (eBall D.rootCenter (1.8 * R)) :=
    (Foundations.HarnackCore.eBall_closure_compact D.rootCenter
      (by linarith only [hRpos] : 0 < 1.8 * R)).isBounded.subset subset_closure
  -- the two `d_F` agree
  obtain ⟨μ, Mc, hμ, hcoer⟩ := Foundations.PatchCore.patch_coeff_transpose_boundedCoercive hPH
  have hF2 := linb_memVectorL2On_vecIndicator_hole hd hDo hRpos hData.1
  have huniq := Foundations.PatchCore.patch_dirichlet_unique hd hBo hBb hμ hcoer hF2 hsolW hsol'
  -- Hölder
  have hg : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ D.carrier →
      vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ c3 * (1 + (n : ℝ)) * M / S := by
    filter_upwards [hgb] with x hx _
    rw [le_div_iff₀ hS]
    linarith only [hx]
  have hLp := vecLpNorm_le_of_sup hd0 hDo.measurableSet (by linarith only [hRpos] : 0 < 1.01 * R)
    hDsub hData.1 hg
  set Z := R ^ (1 / 2 : ℝ) * (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
    ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
      (c3 * (1 + (n : ℝ)) * M / S)) with hZ
  have hrn : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hZcap : Z ≤ p.E.cCap * M := by
    refine dF_arith hRpos hRle hS p.E.cCap_pos hM (zero_le_one.trans p.E.one_le_cDepth)
      (unitBallVolume_nonneg d |> fun h => Real.rpow_nonneg h _) hc3
      (Real.rpow_nonneg hrn.le _) (Nat.cast_nonneg n) harith
  have hE : eLpNorm dF' ⊤ volume ≤ ENNReal.ofReal Z := by
    have hs0 : 0 ≤ R ^ (1 / 2 : ℝ) := Real.rpow_nonneg hRpos.le _
    have hcDρ : 0 ≤ p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) :=
      mul_nonneg (zero_le_one.trans p.E.one_le_cDepth) (Real.rpow_nonneg hrn.le _)
    have hGnn : 0 ≤ c3 * (1 + (n : ℝ)) * M / S := by positivity
    have hωnn : 0 ≤ (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) :=
      Real.rpow_nonneg (unitBallVolume_nonneg d) _
    have h1 : ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF' ⊤ volume ≤
        ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          ENNReal.ofReal ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
            (c3 * (1 + (n : ℝ)) * M / S)) := by
      refine hbound.trans ?_
      gcongr
    have h2 : eLpNorm dF' ⊤ volume = ENNReal.ofReal (R ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF' ⊤ volume) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hs0, ← Real.rpow_add hRpos]
      norm_num
    rw [h2]
    calc ENNReal.ofReal (R ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF' ⊤ volume)
        ≤ ENNReal.ofReal (R ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
          ENNReal.ofReal ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * (1.01 * R) ^ (1 / 2 : ℝ) *
            (c3 * (1 + (n : ℝ)) * M / S))) := by gcongr
      _ = ENNReal.ofReal Z := by
        rw [← ENNReal.ofReal_mul hcDρ, ← ENNReal.ofReal_mul hs0, hZ]
        congr 1
        ring

  have hdF' : ∀ᵐ x ∂(volume : Measure (Vec d)), |dF' x| ≤ p.E.cCap * M :=
    ae_abs_le_of_eLpNorm_top_le hcapnn (hE.trans (ENNReal.ofReal_le_ofReal hZcap))
  have hdF : ∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * R)), |dF x| ≤ p.E.cCap * M := by
    filter_upwards [huniq.1, ae_restrict_of_ae hdF'] with x hx hx'
    rw [hx]
    exact hx'
  have := hsup (2 * (p.E.cCap * M)) (p.E.cCap * M) hcapnn hv hdF
  filter_upwards [this] with x hx
  linarith only [hx]


/-- **`p.update`, Step 2, `Linear corrections`** (Section 11): `‖w_{ν,D}‖_{L^∞} ≤ 3 C_cap M` on a
selected hole `D`, with `M = L^{1/n_sub} ε_n L^{-5/4}`. The hypothesis `hpatch` is the statement
`patch_a` (Patch.lean), written out. The standing hypotheses are those of
`update_current_skew_gradient_bounds` (continuous trial values; the `L^{2d}`
integrability of the trial currents, Section 11). -/
theorem linb_w_bound (hd : 3 ≤ d)
    (hpatch :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      -- linear in `(F, v, ξ)`
      (∀ (F F' : PDE.Vec d → PDE.Vec d) (v v' : PDE.Vec d → ℝ) (Dv Dv' ξ ξ' : PDE.Vec d → PDE.Vec d)
        (out out' : PatchOut d) (t : ℝ),
        PatchData D c F v Dv ξ → PatchData D c F' v' Dv' ξ' →
        IsPatchOut p kit n H tr D c F v Dv ξ out → IsPatchOut p kit n H tr D c F' v' Dv' ξ' out' →
        IsPatchOut p kit n H tr D c (fun x => F x + t • F' x) (fun x => v x + t * v' x)
          (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x)
          ⟨fun x => out.w x + t * out'.w x, fun x => out.P x + t • out'.P x,
            fun x => out.E x + t • out'.E x⟩) ∧
      ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d),
        PatchData D c F v Dv ξ →
        (∃ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out) ∧
        ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          (∀ (v' : PDE.Vec d → ℝ) (Dv' ξ' : PDE.Vec d → PDE.Vec d) (out' : PatchOut d),
            PatchData D c F v' Dv' ξ' → IsPatchOut p kit n H tr D c F v' Dv' ξ' out' →
              out'.E =ᵐ[volume] out.E) ∧
          ∃ (dF : PDE.Vec d → ℝ) (DdF Dw : PDE.Vec d → PDE.Vec d)
            (P₀ : PDE.Vec d → PDE.Mat d) (DP : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
            IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
              (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
            IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) dF DdF ∧
            (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
            (∀ D' ∈ holes p H, D' ≠ D → ∃ c' : ℝ, out.w =ᵐ[volume.restrict D'.carrier] fun _ => c') ∧
            (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * R) → out.w x = 0) ∧
            out.P =ᵐ[volume] P₀ ∧
            IsW10pMat (2 * d : ℕ) (eBall D.rootCenter (1.65 * R)) P₀ DP ∧
            (∀ᵐ x ∂volume, IsSkew (out.P x)) ∧
            IsW1pMat (2 * d : ℕ) Set.univ out.P DP ∧
            MemLp out.w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) Set.univ Dw ∧
            PDE.HasWeakGradientOn Set.univ out.w Dw ∧
            (∀ᵐ x ∂volume, matTVec (c x) (Dw x) - colDiv DP x =
              -(vecIndicator D.carrier F x) - ξ x + out.E x) ∧
            (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * R) \ ⋃ D' ∈ holes p H, D'.carrier) ∨
              out.E x = 0) ∧
            ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume +
              vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * R))
                (vecIndicator (Vext p H) DdF) +
              ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
            ENNReal.ofReal (p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ)) *
                  (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier F +
                    vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                      (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                      (fun y => matTVec (c y) (Dv y) + ξ y)))
    ) :
    ForParamsK fun κ C p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (D : Hole d),
      κ.Standing p → IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ, ContinuousOn (dat.phi ν' z)
        (eBall (latticePoint z) (6 * substepScale p n (ν' + 1)))) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      UpdateLinearBlock p kit dat n σ Pm st ω → ν < nSub d → D ∈ selectedHoles p n Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), |(dat.lin ν D).w x| ≤
        3 * (p.E.cCap * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine forParamsK_of_and_threshold (Γ := ℝ → ℝ) (P := fun γ => ∀ a > 0, 0 ≤ γ a) hpatch
    (fun κ => (update_current_skew_gradient_bounds hd κ).imp fun C₃ h => ⟨h.1,
      ForHierarchyScales.and h.2 (ForHierarchyScales.and (updRes_geometry hd)
        (ForHierarchyScales.and (update_partition_scale_margins hd)
        (ForHierarchyScales.and (Foundations.PatchCore.patch_out_w_sup hd) (vLin_bound hd))))⟩) ?_
  · intro κ γ C K E α hγ hC hα hαd
    obtain ⟨M₀, hM₀⟩ := substep_absorb hd K hα
      (Real.sqrt 1.01 * E.cDepth * (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * γ E.cCap / E.cCap)
    refine ⟨M₀, fun S hS η Lam hηc0 hLam hLamη kit hkit hΨ₁ hΨ₂ => ?_⟩
    obtain ⟨hK3, hgeo, hmarg, hwsup, hvlin⟩ := hΨ₂
    intro dat n σ Pm st ω ν D hStanding hH hω hσ hrep hρ hskew hH3 hcont hq hdat hν hD
    let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
    have hG : UpdResGeom p n st := hgeo E η Lam n st hH
    have hη : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [hηc0])
    set M := S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
    have hMnn : 0 ≤ M := by
      have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
      have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
      have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
      exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
    -- the bound for `𝐠_ν`
    have hgb := (hK3 E η Lam kit dat n σ Pm st ω ⟨ν, hν⟩ hkit.2.2.2.2.2.2.2.1 hkit.1 hStanding
      hH hLam hη hω hσ hρ hH3 hdat.2.2.1 (fun z => hdat.2.2.2.1 ν hν z)
      (fun z => ⟨hcont ν hν z, hq ν hν z, ((hdat.2.2.2.2 ν hν).1 z).1⟩)
      (hdat.2.2.2.2 ν hν).2.1).2.2
    refine linb_w_core hd hC hMnn (hγ _ p.E.cCap_pos) hω hLam hη hrep hρ hskew hH3 hdat hν hD
      hG ?_ ?_ (hvlin E η Lam dat n σ Pm st ω ν hH D hD.1) ?_ ?_
    · intro D' hD' hPH F v Dv ξ hPD out hout
      obtain ⟨-, hrest⟩ := hΨ₁ n st.labels hH D' 0 hD' (Or.inl rfl) ω.a st.fields.rho
        st.fields.drho st.fields.h st.fields.dh hPH
      obtain ⟨-, hmain⟩ := hrest F v Dv ξ hPD
      obtain ⟨-, dF, DdF, Dw, P₀, DP, hsol, -, -, -, -, -, -, -, -, -, -, -, -, -, hbound, -⟩ :=
        hmain out hout
      exact ⟨dF, DdF, hsol, (le_self_add.trans le_self_add).trans hbound⟩
    · intro tr c F v Dv ξ out hout
      obtain ⟨dF, DdF, h1, h2, -⟩ :=
        hwsup E η Lam n st.labels hH D hD.1 kit tr c F v Dv ξ out hout
      exact ⟨dF, DdF, h1, h2⟩
    · filter_upwards [hgb] with x hx
      exact hx
    · exact hM₀ S hS E η Lam n ν


/-- **`‖w_{ν,D}‖_∞ ≤ 3 C_cap M`** (Section 11) on a selected hole `D`, with
`M = L^{1/n_sub} ε_n L^{-5/4}`: `linb_w_bound` without `l.patch`(a), the standing assumptions
and the continuity of the trial values as premises. -/
theorem linb_w_bound_of_trialQ (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d) (ν : ℕ) (D : Hole d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      UpdateLinearBlock p kit dat n σ Pm st ω → ν < nSub d → D ∈ selectedHoles p n Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), |(dat.lin ν D).w x| ≤
        3 * (p.E.cCap * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine forParamsK_of_and_threshold (Γ := ℝ → ℝ) (P := fun γ => ∀ a > 0, 0 ≤ γ a) (patch_a hd)
    (fun κ => (linb_current_skew_gradient_bounds hd κ).imp fun C₃ h => ⟨h.1,
      ForHierarchyScales.and h.2 (ForHierarchyScales.and (updRes_geometry hd)
        (ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
        (ForHierarchyScales.and (Foundations.PatchCore.patch_out_w_sup hd) (vLin_bound hd))))⟩) ?_
  intro κ γ C K E α hγ hC hα hαd
  obtain ⟨M₀, hM₀⟩ := substep_absorb hd K hα
    (Real.sqrt 1.01 * E.cDepth * (unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * γ E.cCap / E.cCap)
  refine ⟨M₀, fun S hS η Lam hηc0 hLam hLamη kit hkit hΨ₁ hΨ₂ => ?_⟩
  obtain ⟨hK3, hgeo, hstand, hwsup, hvlin⟩ := hΨ₂
  intro dat n σ Pm st ω ν D hH hω hσ hrep hρ hskew hH3 hq hdat hν hD
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hG : UpdResGeom p n st := hgeo E η Lam n st hH
  have hη : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [hηc0])
  set M := S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
  have hMnn : 0 ≤ M := by
    have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
    have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
    have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
  -- the bound for `𝐠_ν`
  have hgb := (hK3 E η Lam kit dat n σ Pm st ω ⟨ν, hν⟩ hkit.2.2.2.2.2.2.2.1 hkit.1
    (hstand E η Lam) hH hLam hη hω hσ hρ hH3 hdat (fun z => hq ν hν z)).2.2
  refine linb_w_core hd hC hMnn (hγ _ p.E.cCap_pos) hω hLam hη hrep hρ hskew hH3 hdat hν hD
    hG ?_ ?_ (hvlin E η Lam dat n σ Pm st ω ν hH D hD.1) ?_ ?_
  · intro D' hD' hPH F v Dv ξ hPD out hout
    obtain ⟨-, hrest⟩ := hΨ₁ n st.labels hH D' 0 hD' (Or.inl rfl) ω.a st.fields.rho
      st.fields.drho st.fields.h st.fields.dh hPH
    obtain ⟨-, hmain⟩ := hrest F v Dv ξ hPD
    obtain ⟨-, dF, DdF, Dw, P₀, DP, hsol, -, -, -, -, -, -, -, -, -, -, -, -, -, hbound, -⟩ :=
      hmain out hout
    exact ⟨dF, DdF, hsol, (le_self_add.trans le_self_add).trans hbound⟩
  · intro tr c F v Dv ξ out hout
    obtain ⟨dF, DdF, h1, h2, -⟩ :=
      hwsup E η Lam n st.labels hH D hD.1 kit tr c F v Dv ξ out hout
    exact ⟨dF, DdF, h1, h2⟩
  · filter_upwards [hgb] with x hx
    exact hx
  · exact hM₀ S hS E η Lam n ν


/-- **`‖χ_lin - 1‖_∞ ≤ ¼ Λ_n M`** (Section 11), `Λ_n = C_d^{n+1}`: `linear_chi_bound` without
`l.patch`(a), the standing assumptions and the continuity of the trial values as premises. -/
theorem linb_chi_bound_of_trialQ (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      (∀ ν' < nSub d, ∀ z : Fin d → ℤ,
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν' + 1)))
          (trialQ p dat n σ Pm st ω ν' z)) →
      UpdateLinearBlock p kit dat n σ Pm st ω →
      ∀ᵐ x ∂(volume : Measure (Vec d)), |chiLin p dat n σ Pm st ω x - 1| ≤
        (1 / 4) * (p.E.cDepth ^ (n + 1) * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
          p.S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  refine trialClose_forParamsK_of_hierarchy_depth
    (fun cCap => max 16 (16 * (nSub d : ℝ) * cCap))
    (linb_w_bound_of_trialQ hd)
    (fun _ => ForHierarchyScales.and (updRes_geometry hd)
      (ForHierarchyScales.and (Foundations.PatchCore.patch_out_w_sup hd)
      (ForHierarchyScales.and (psiNu_bound hd)
      (ForHierarchyScales.and (same_generation_balls_disjoint hd) (holeRootGen_le hd))))) ?_
  intro κ _ K E α S η Lam kit hdepth _ hw ⟨hgeo, hwsup, hpsi, hdis, hgenle⟩ dat n σ Pm st ω hH
    hω hσ hrep hρ hskew hH3 hq hdat
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hG : UpdResGeom p n st := hgeo E η Lam n st hH
  set M := S.bigL n ^ (1 / ((nSub d) : ℝ)) * S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)) with hMdef
  have hMnn : 0 ≤ M := by
    have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
    have hL : 0 < S.bigL n := div_pos (hr _) (hr _)
    have he : 0 < S.eps n := div_pos (Real.rpow_pos_of_pos (hr _) _) (by norm_num)
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hL _) he) (Real.rpow_pos_of_pos hL _)).le
  have hcap0 : 0 ≤ E.cCap * M := mul_nonneg E.cCap_pos.le hMnn
  -- the support of `w_{ν,D}`
  have hsupp : ∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        x ∉ eBall D.rootCenter (1.41 * D.rootRadius) → (dat.lin ν D).w x = 0 := by
    intro ν hν D hD
    have hlin := (hdat.2.2.2.2 ν hν).2.2.2.1 D hD
    obtain ⟨-, -, -, -, hs⟩ := hwsup E η Lam n st.labels hH D hD.1 kit 0 _ _ _ _ _ _ hlin
    exact hs
  have hcount : (selectedHoles p n Pm st ω).Countable :=
    (holes_countable hG).mono fun D hD => hD.1
  have hbound := chiLin_sub_one_le (Aψ := E.cCap * M) (Aw := 3 * (E.cCap * M))
    (by linarith only [hcap0]) hcount
    (fun D hD D' hD' hne hg => hdis n st.labels hH D hD.1 D' hD'.1 hne hg)
    (fun D hD => hgenle n st.labels hH D hD.1)
    (fun ν _ => hpsi E η Lam dat n σ Pm st ω ν hH)
    (fun ν hν D hD => hw dat n σ Pm st ω ν D hH hω hσ hrep hρ hskew hH3 hq hdat hν hD) hsupp
  filter_upwards [hbound] with x hx
  refine hx.trans ?_
  have hc16 : (16 : ℝ) ≤ E.cDepth := (le_max_left _ _).trans hdepth
  have hc2 : 16 * (nSub d : ℝ) * E.cCap ≤ E.cDepth := (le_max_right _ _).trans hdepth
  have hpow : (16 : ℝ) ^ n ≤ E.cDepth ^ n := pow_le_pow_left₀ (by norm_num) hc16 n
  have h3 := three_n_add_four_le n
  have hnS : (0 : ℝ) ≤ nSub d := Nat.cast_nonneg _
  have hcc : 0 < E.cCap := E.cCap_pos
  have e1 : (nSub d : ℝ) * (E.cCap * M + ((n : ℝ) + 1) * (3 * (E.cCap * M))) =
      ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) * M := by ring
  rw [e1]
  have e2 : ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) ≤
      (1 / 4) * E.cDepth ^ (n + 1) := by
    calc (nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)
        ≤ (nSub d : ℝ) * E.cCap * (4 * 16 ^ n) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 / 4) * ((16 * (nSub d : ℝ) * E.cCap) * 16 ^ n) := by ring
      _ ≤ (1 / 4) * (E.cDepth * E.cDepth ^ n) := by
          gcongr
      _ = (1 / 4) * E.cDepth ^ (n + 1) := by rw [pow_succ]; ring
  calc ((nSub d : ℝ) * E.cCap * (3 * (n : ℝ) + 4)) * M
      ≤ ((1 / 4) * E.cDepth ^ (n + 1)) * M := mul_le_mul_of_nonneg_right e2 hMnn
    _ = _ := by ring


end IsotropicDrift.Construction

end
