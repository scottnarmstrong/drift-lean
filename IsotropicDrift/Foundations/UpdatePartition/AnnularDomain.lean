/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.AnnularCurrent
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PDEFoundation.Sobolev.Ch4.LipschitzH1
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Admissibility of the annular lift datum

The test with the annular cutoff in Section 11 gives the
mean-zero datum required by Section 8.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

private theorem isOpen_update_eBall (z : Vec d) (R : ℝ) : IsOpen (eBall z R) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- The trial equation in Section 11, tested by an element of
the zero-boundary energy space, is unchanged by the cap. -/
theorem integral_trialQ_dot_grad_eq_zero (p : ConstructionParams d) (dat : UpdateData d)
    (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
    (ν : ℕ) (z : Fin d → ℤ) :
    let B := eBall (latticePoint z) (6 * substepScale p n (ν + 1))
    IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
    ∀ ψ : H10Function B,
      ∫ x in B, vecDot (trialQ p dat n σ Pm st ω ν z x) (ψ.grad x) = 0 := by
  dsimp only
  intro hsolve ψ
  let θ := capTheta p dat n σ Pm st ω ν z
  let q (x : Vec d) := matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x) + dat.f ν x
  have hq := (hsolve.2.2.2.2.2.2.2 ψ).2.2
  change (∫ x in _, vecDot (q x) (ψ.grad x)) = _ at hq
  simp only [zero_mul, integral_zero] at hq
  have he : (fun x => vecDot (trialQ p dat n σ Pm st ω ν z x) (ψ.grad x)) =
      fun x => θ * vecDot (q x) (ψ.grad x) := by
    funext x
    unfold trialQ
    rw [add_comm]
    change (∑ i, (θ * q x i) * ψ.grad x i) = θ * ∑ i, q x i * ψ.grad x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [he, integral_const_mul, hq, mul_zero]

/-- The weak annular gradient vanishes off the lift's exterior domain
(Section 11). -/
theorem dlam_eq_zero_off_clearing_exterior (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels → ∀ (p : ConstructionParams d) (i : Label d),
      i ∈ oldRoots p st → 0 < i.radius → ∀ D : Vec d → Vec d,
      VecMemLp ⊤ univ D → HasWeakGradientOn univ (lamAnn p st i) D →
      ∀ᵐ x ∂volume,
        x ∉ clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) → D x = 0 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (ForHierarchyScales.and (oldObstacle_near_root_cases hd) (oldObstacle_closure_ae_subset hd)))
  intro K α T ⟨hRamp, hNear, hClosure⟩ n st hH p i hi hr D hD hgrad
  have hsupp := hRamp n st hH p i hi
  filter_upwards [lamAnn_weak_gradient_le_of_ramp_support p st hi hr hsupp hD hgrad,
    hClosure n st hH p] with x hx hxc hxB
  apply hx.2
  by_cases hxA : x ∈ clearA i.center i.radius
  · have hxK : x ∈ obstacleSet (oldBalls p st.labels) := by
      by_contra hn
      exact hxB ⟨hxA, hn⟩
    have hxOld := hxc (by rwa [← obstacleSet_oldBalls p st])
    have hxNear : x ∈ eBall i.center (1.62 * i.radius) :=
      (show vecEuclideanNorm (x - i.center) < 1.60 * i.radius from hxA.2).trans
        (by linarith only [hr])
    exact Or.inr (hNear n st hH p i hi x hxOld hxNear)
  · exact Or.inl hxA

/-- On the domain of the annular lift in Section 11, the test
datum is in (L^{2d}) and has integral zero (Section 11). -/
theorem update_lift_clearDomain (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels →
      ∀ (p : ConstructionParams d) (dat : UpdateData d) (σ : ℝ) (Pm : Set (Vec d))
        (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) (i : Label d),
      let S := substepScale p n (ν + 1)
      let B := eBall (latticePoint z) (6 * S)
      i ∈ annIndex p st S z →
      0 < i.radius →
      VecMemLp ⊤ univ (dat.dlam i) →
      HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
        (fun x => vecDot (dat.dlam i x) (trialQ p dat n σ Pm st ω ν z x)) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (dlam_eq_zero_off_clearing_exterior hd))
  intro K α T ⟨hRamp, hSupport⟩ n st hH p dat σ Pm ω ν z i
  dsimp only
  intro hi hr hD hgrad hq htrial
  let S := substepScale p n (ν + 1)
  let B4 := eBall (latticePoint z) (4 * S)
  let B := eBall (latticePoint z) (6 * S)
  let O := obstacleSet (oldBalls p st.labels)
  let A := clearA i.center i.radius
  let q := trialQ p dat n σ Pm st ω ν z
  let g (x : Vec d) := vecDot (dat.dlam i x) (q x)
  have hS : 0 < S := by unfold S substepScale ScaleParameters.r; positivity
  have hA : A ⊆ B4 := by
    intro x hx
    apply hi.2 (subset_closure ?_)
    exact (show vecEuclideanNorm (x - i.center) < 1.60 * i.radius from hx.2).trans
      (by linarith only [hr])
  have hB4 : B4 ⊆ B :=
    fun x hx => (show vecEuclideanNorm (x - latticePoint z) < 4 * S from hx).trans
      (by linarith only [hS])
  have hO : IsClosed O := isClosed_closure
  have hsupp := hRamp n st hH p i hi.1
  obtain ⟨hLip, hsub, _⟩ := lamAnn_eucLip_of_ramp_support p st hi.1 hr hsupp
  refine ⟨?_, ?_⟩
  · have hDm (j : Fin d) : MemLp (fun x => dat.dlam i x j) ⊤ (volume.restrict (A \ O)) :=
      (hD j).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
    have hqm (j : Fin d) : MemLp (fun x => q x j) (2 * d : ℕ) (volume.restrict (A \ O)) :=
      (hq j).mono_measure (Measure.restrict_mono (sdiff_subset.trans hA) le_rfl)
    change MemLp g _ _
    unfold g vecDot
    refine memLp_finsetSum (f := fun j x => dat.dlam i x j * q x j) Finset.univ ?_
    intro j _
    exact (hDm j).mul (r := (2 * d : ℕ)) (hqm j)
  · have hBopen := isOpen_update_eBall (latticePoint z) (6 * S)
    have hsB : tsupport (lamAnn p st i) ⊆ B := by
      intro x hx
      apply hB4 (hi.2 (subset_closure ?_))
      exact (show vecEuclideanNorm (x - i.center) < 1.39 * i.radius from hsub hx).trans
        (by linarith only [hr])
    have hcompact : HasCompactSupport (lamAnn p st i) := by
      apply IsCompact.of_isClosed_subset (PDE.isCompact_euclideanClosedBall (latticePoint z)
        (by positivity : 0 ≤ 6 * S)) (isClosed_tsupport _)
      intro x hx
      exact (PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le
        (by positivity : 0 ≤ 6 * S)).mpr (hsB hx).le
    have hL : 0 ≤ 5 / i.radius := by positivity
    let ψ := lipH10 hBopen hLip hL hcompact hsB
    have hzero := integral_trialQ_dot_grad_eq_zero p dat n σ Pm st ω ν z htrial ψ
    have hDsame := weak_gradient_ae_eq_fderiv_of_eucLip hL hLip hD hgrad
    have htest : (∫ x in B, g x) = 0 := by
      rw [← hzero]
      apply integral_congr_ae
      filter_upwards [hDsame.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
      change vecDot (dat.dlam i x) (q x) = vecDot (q x) (ψ.grad x)
      rw [hx, vecDot_comm]
      rfl
    have hsmall : A \ O ⊆ B := sdiff_subset.trans (hA.trans hB4)
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := g)
      hBopen.measurableSet.nullMeasurableSet hsmall ?_).symm.trans htest
    filter_upwards [hSupport n st hH p i hi.1 hr (dat.dlam i) hD hgrad] with x hx hxB
    have hzeroD : dat.dlam i x = 0 := hx hxB.2
    change vecDot (dat.dlam i x) (q x) = 0
    rw [hzeroD]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end IsotropicDrift.Construction

end
