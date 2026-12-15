/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.Hierarchy.Volume
import PDEFoundation.Sobolev.W1p.Basic
import PDEFoundation.Sobolev.ClassicalGradient

/-!
# The lift against an affine function (Section 11)

For the datum `g` of the annular lift `L_{A_i}` and an affine function
`ℓ(y) = c·(y - m)`, the weak identity of `p.clearing(i)` (`∫ 𝐰·∇v = ∫ g v` for
`v ∈ W^{1,(4d)'}(A⁺ ∖ K)`) gives `∫ c·𝐰 = ∫ g ℓ`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The continuous linear form `y ↦ c·y`. -/
private noncomputable def testPairDot (c : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ k, c k • ContinuousLinearMap.proj k

private theorem testPairDot_apply (c y : Vec d) : testPairDot c y = vecDot c y := by
  simp [testPairDot, vecDot]

private theorem testPair_affine_eq (c m : Vec d) :
    (fun y : Vec d => vecDot c (y - m)) = fun y => testPairDot c y - testPairDot c m := by
  funext y
  rw [testPairDot_apply, testPairDot_apply]
  simp [vecDot, mul_sub, Finset.sum_sub_distrib]

private theorem testPair_affine_contDiff (c m : Vec d) :
    ContDiff ℝ 1 (fun y : Vec d => vecDot c (y - m)) := by
  rw [testPair_affine_eq]
  exact (testPairDot c).contDiff.sub contDiff_const

private theorem testPair_affine_grad (c m : Vec d) :
    classicalGradient (fun y : Vec d => vecDot c (y - m)) = fun _ => c := by
  funext y j
  rw [testPair_affine_eq]
  change fderiv ℝ (fun y => testPairDot c y - testPairDot c m) y (basisVec j) = c j
  rw [fderiv_sub_const, ContinuousLinearMap.fderiv]
  simp [testPairDot, basisVec, Pi.single_apply]

/-- **The lift against an affine function** (Section 11): for the datum `g` of `L_{A_i}` and
`ℓ(y) = c·(y - m)`, `∫_W c·L_{A_i}g = ∫_W g ℓ` for every open `W ⊇ A ∪ A⁺`. -/
theorem testPair_lift_affine_pairing (κ : KitConstants d) (p : ConstructionParams d)
    (kit : Kit d) (n : ℕ) (st : State d) (i : Label d) {W : Set (Vec d)}
    (hKit : LiftSpec κ p kit.lift) (hstand : κ.Standing p)
    (hFixed : IsFixedObstacleBalls p n (oldBalls p st.labels))
    (hClear : ClearHyp p n (oldBalls p st.labels) i.center i.radius i.generation)
    {g : Vec d → ℝ} (hg : ClearDomain (obstacleSet (oldBalls p st.labels)) i.center i.radius g)
    (hg0 : ∀ᵐ x ∂volume,
      x ∉ clearA i.center i.radius \ obstacleSet (oldBalls p st.labels) → g x = 0)
    (hWo : IsOpen W) (hAp : clearAplus i.center i.radius ⊆ W) (hA : clearA i.center i.radius ⊆ W)
    (c m : Vec d) :
    (∫ x in W, vecDot c (kit.lift (oldBalls p st.labels) i.center i.radius i.generation g x)) =
      ∫ x in W, g x * vecDot c (x - m) := by
  classical
  let O := obstacleSet (oldBalls p st.labels)
  let A := clearA i.center i.radius
  let Ap := clearAplus i.center i.radius
  let P := Ap \ O
  let w := kit.lift (oldBalls p st.labels) i.center i.radius i.generation g
  let ℓ : Vec d → ℝ := fun y => vecDot c (y - m)
  have hR : 0 < i.radius := hClear.1
  have hP : P ⊆ W := sdiff_subset.trans hAp
  have hPopen : IsOpen P := by
    refine IsOpen.sdiff ?_ isClosed_closure
    exact (isOpen_lt continuous_const (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const))).inter (testPair_isOpen_eBall _ _)
  have hPball : P ⊆ eBall i.center (1.62 * i.radius) := fun x hx => hx.1.2
  have : IsFiniteMeasure (volume.restrict P) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hPball).trans_lt (volume_eBall_ne_top _ _).lt_top⟩
  -- the affine function as a Sobolev function on `P`
  have hcont : ContDiff ℝ 1 ℓ := testPair_affine_contDiff c m
  obtain ⟨Cb, hCb⟩ := (isCompact_euclideanClosedBall i.center
    (by positivity : 0 ≤ 1.62 * i.radius)).exists_bound_of_continuousOn
      hcont.continuous.continuousOn
  have hℓ : MemLp ℓ (conjExp (4 * (d : ℝ))) (volume.restrict P) := by
    refine MemLp.of_bound hcont.continuous.aestronglyMeasurable Cb ?_
    refine (ae_restrict_iff' hPopen.measurableSet).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    refine hCb y ?_
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)]
    exact (show vecEuclideanNorm (y - i.center) < 1.62 * i.radius from hPball hy).le
  have hgrad : HasWeakGradientOn P ℓ (fun _ => c) := by
    have h := HasWeakGradientOn.of_contDiff (U := P) hcont
    rwa [show (fun x i => (fderiv ℝ ℓ x) (basisVec i)) = fun _ => c from
      testPair_affine_grad c m] at h
  let v : W1pFunction P (conjExp (4 * (d : ℝ))) :=
    ⟨ℓ, fun _ => c, hℓ, fun j => memLp_const (c j), hgrad⟩
  obtain ⟨_, hwK, ⟨C, _, hC, hwS⟩, hwtest, _⟩ :=
    (hKit hstand n _ hFixed _ _ _ hClear).1 g hg
  have htest := hwtest v
  change (∫ x in P, vecDot (w x) c) = ∫ x in A \ O, g x * ℓ x at htest
  have hLeft : (∫ x in W, vecDot c (w x)) = ∫ x in P, vecDot (w x) c := by
    rw [← integral_congr_ae (g := fun x => vecDot c (w x))
      (Filter.Eventually.of_forall fun x => vecDot_comm (w x) c)]
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hWo.measurableSet.nullMeasurableSet hP
    filter_upwards [hwK, hwS] with x hxK hxS hx
    have hz : w x = 0 := by
      by_cases h : x ∈ O
      · exact hxK h
      · exact hxS fun hc => hx.2 ⟨hC hc, h⟩
    rw [hz]
    simp [vecDot]
  have hRight : (∫ x in W, g x * ℓ x) = ∫ x in A \ O, g x * ℓ x := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hWo.measurableSet.nullMeasurableSet
      (sdiff_subset.trans hA)
    filter_upwards [hg0] with x hzero hx
    rw [hzero hx.2, zero_mul]
  exact hLeft.trans (htest.trans hRight.symm)

end IsotropicDrift.Construction

end
