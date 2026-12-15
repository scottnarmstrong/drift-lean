/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Foundations.UpdatePartition.AnnularDomain
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Sobolev.Ch4.LipschitzH1

/-!
# The datum of the lift `𝐰*_i = L_{A_i}(∇λ_i·𝐪*)` is admissible (Section 11)

For the uncapped trial current `𝐪* = f + a_n^{Z,t}∇φ*` in `L^{2d}(B_{4S}(z))`, and `i ∈ I_z`, the
datum `∇λ_i·𝐪*` is in `L^{2d}(A_i ∖ K)` with mean zero and vanishes off `A_i ∖ K`
(Section 11). This repeats `update_lift_clearDomain`, whose statement is for the capped
trial `ϑ_z 𝐪*_z` of `UpdateData`; here there is no cap.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

/-- The datum `∇λ_i·𝐪*` of the lift `𝐰*_i` is admissible and supported in `A_i ∖ K`. -/
theorem testQstar_clearDomain (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels →
      ∀ (p : ConstructionParams d) (σ : ℝ) (Pm : Set (Vec d)) (ω : Realization d)
        (f dphi : Vec d → Vec d) (φ : Vec d → ℝ) (dlam : Label d → Vec d → Vec d)
        (z : Fin d → ℤ) {S : ℝ} (i : Label d), 0 < S →
      i ∈ annIndex p st S z → 0 < i.radius →
      VecMemLp ⊤ univ (dlam i) → HasWeakGradientOn univ (lamAnn p st i) (dlam i) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (testQstar σ Pm st ω f dphi) →
      IsDirichletSolution (eBall (latticePoint z) (6 * S))
        (fun x => (trialCoeff σ Pm st ω x).transpose) f
        (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dphi →
      ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius
        (fun x => vecDot (dlam i x) (testQstar σ Pm st ω f dphi x)) ∧
      ∀ᵐ x ∂volume, x ∉ clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) →
        vecDot (dlam i x) (testQstar σ Pm st ω f dphi x) = 0 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (annularRamp_tsupport_subset hd)
    (dlam_eq_zero_off_clearing_exterior hd))
  intro K α T ⟨hRamp, hSupport⟩ n st hH p σ Pm ω f dphi φ dlam z S i hS hi hr hD hgrad hq htrial
  let B4 := eBall (latticePoint z) (4 * S)
  let B := eBall (latticePoint z) (6 * S)
  let O := obstacleSet (oldBalls p st.labels)
  let A := clearA i.center i.radius
  let q := testQstar σ Pm st ω f dphi
  let g (x : Vec d) := vecDot (dlam i x) (q x)
  have hA : A ⊆ B4 := by
    intro x hx
    apply hi.2 (subset_closure ?_)
    exact (show vecEuclideanNorm (x - i.center) < 1.60 * i.radius from hx.2).trans
      (by linarith only [hr])
  have hB4 : B4 ⊆ B := testPair_eBall_mono _ (by linarith only [hS])
  have hsupp := hRamp n st hH p i hi.1
  obtain ⟨hLip, hsub, _⟩ := lamAnn_eucLip_of_ramp_support p st hi.1 hr hsupp
  have hD0 := hSupport n st hH p i hi.1 hr (dlam i) hD hgrad
  have hg0 : ∀ᵐ x ∂volume, x ∉ A \ O → g x = 0 := by
    filter_upwards [hD0] with x hx h
    change vecDot (dlam i x) (q x) = 0
    rw [hx h]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  refine ⟨⟨?_, ?_⟩, hg0⟩
  · have hDm (j : Fin d) : MemLp (fun x => dlam i x j) ⊤ (volume.restrict (A \ O)) :=
      (hD j).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
    have hqm (j : Fin d) : MemLp (fun x => q x j) (2 * d : ℕ) (volume.restrict (A \ O)) :=
      (hq j).mono_measure (Measure.restrict_mono (sdiff_subset.trans hA) le_rfl)
    change MemLp g _ _
    unfold g vecDot
    refine memLp_finsetSum (f := fun j x => dlam i x j * q x j) Finset.univ ?_
    intro j _
    exact (hDm j).mul (r := (2 * d : ℕ)) (hqm j)
  · have hBopen := testPair_isOpen_eBall (latticePoint z) (6 * S)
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
    have hzero : ∫ x in B, vecDot (q x) (ψ.grad x) = 0 := by
      have h := (htrial.2.2.2.2.2.2.2 ψ).2.2
      simp only [zero_mul, integral_zero] at h
      rw [← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change vecDot (f x + matTVec (trialCoeff σ Pm st ω x) (dphi x)) (ψ.grad x) =
        vecDot (matVecMul (trialCoeff σ Pm st ω x).transpose (dphi x) + f x) (ψ.grad x)
      rw [add_comm]
      rfl
    have hDsame := weak_gradient_ae_eq_fderiv_of_eucLip hL hLip hD hgrad
    have htest : (∫ x in B, g x) = 0 := by
      rw [← hzero]
      apply integral_congr_ae
      filter_upwards [hDsame.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
      change vecDot (dlam i x) (q x) = vecDot (q x) (ψ.grad x)
      rw [hx, vecDot_comm]
      rfl
    have hsmall : A \ O ⊆ B := sdiff_subset.trans (hA.trans hB4)
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := g)
      hBopen.measurableSet.nullMeasurableSet hsmall ?_).symm.trans htest
    filter_upwards [hD0] with x hx hxB
    change vecDot (dlam i x) (q x) = 0
    rw [hx hxB.2]
    simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end IsotropicDrift.Construction

end
