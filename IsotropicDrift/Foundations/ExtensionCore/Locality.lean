/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Geometry
public import IsotropicDrift.Foundations.ExtensionCore.Kernel
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Locality of the fixed-obstacle average

The kernel for a point of the target ball sees only the data in the
padded target ball. The boundary has zero volume, as used at Section 8.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory GoodLambda

variable {d : ℕ}

/-- The dependence clause in Section 8. The hypotheses on the retained balls
are the covering used at Section 8 and the depth bound at Section 8. -/
theorem extend_locality (hd : 3 ≤ d) {Bs : Set (Label d)}
    (hne : (obstacleSet Bs)ᶜ.Nonempty) (hwall : volume (frontier (obstacleSet Bs)) = 0)
    (hcover : ∀ x ∈ interior (obstacleSet Bs),
      ∃ β ∈ Bs, x ∈ closure (eBall β.center β.radius))
    (hdepth : ∀ β ∈ Bs, ∀ x ∈ closure (eBall β.center β.radius),
      exteriorDepth (obstacleSet Bs)ᶜ x ≤ 2.1 * β.radius)
    {z : Vec d} {R : ℝ} (hR : 0 < R)
    (hsmall : ∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall z R).Nonempty →
      β.radius ≤ etaExt d * R)
    {u v : Vec d → ℝ} (hdata : u =ᵐ[volume.restrict (eBall z (1.05 * R) \ obstacleSet Bs)] v) :
    extend Bs u =ᵐ[volume.restrict (eBall z R)] extend Bs v := by
  let S := euclideanBall z R
  let V := euclideanBall z (1.05 * R)
  have hR' : 0 < 1.05 * R := by positivity
  rw [eBall_eq_roundBall z hR'] at hdata
  rw [eBall_eq_roundBall z hR]
  apply exteriorFill_ae_eq_of_ae_eq (U := S) (V := V) hne isClosed_closure.isOpen_compl
    (isOpen_euclideanBall _ _).measurableSet (isOpen_euclideanBall _ _).measurableSet
    _ _ cutoff_eq_zero _ hdata
  · exact euclideanBall_subset_of_center_norm_add_le hR hR' (by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
      linarith only [hR])
  · rwa [frontier_compl]
  · intro x hx
    have hx' : x ∈ eBall z R ∩ interior (obstacleSet Bs) := by
      rw [eBall_eq_roundBall z hR]
      refine ⟨hx.1, ?_⟩
      simpa only [closure_compl, notMem_compl_iff] using hx.2
    have hp := padded_ball_subset hd hne hcover hdepth hR hsmall hx'
    have ht := exteriorDepth_pos hne hx.2
    have hsub : euclideanBall x (3 * exteriorDepth (obstacleSet Bs)ᶜ x) ⊆
        euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) := by
      have hA := four_thirds_le_cZero hd
      have hApos : 0 < cZero d := by linarith only [hA]
      apply euclideanBall_subset_of_center_norm_add_le (mul_pos (by norm_num) ht)
        (mul_pos (mul_pos (by norm_num) hApos) ht)
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
      gcongr
      linarith only [hA]
    exact hsub.trans (hp.trans (euclideanBall_subset_of_center_norm_add_le (by positivity) hR' (by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
      linarith only [hR])))

end IsotropicDrift.Foundations.ExtensionCore

end
