/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.DistributionPoisson
public import IsotropicDrift.Foundations.Neumann.ScaledGradientProjection
import PDEFoundation.Sobolev.H1.GradientLpUpgrade
import PDEFoundation.Sobolev.W1p.Smooth
import PDEFoundation.Sobolev.W1p.Algebra

/-!
# Interior second derivatives with scalar data

Subtract a flux solution from each first derivative. The
difference is distributionally harmonic and hence smooth on the
smaller ball.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

/-- Every derivative of a scalar Poisson solution with finite (L^p)
data, (pge2), has a (W^{1,p}) representative on the concentric half-ball. -/
theorem IsWeakPoissonOn.exists_coordinate_w1p_on_halfBall
    (hd : 2 ≤ d) {z : Vec d} {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p)
    {u : H1Function (euclideanBall z R)} {g : Vec d → ℝ}
    (hu : IsWeakPoissonOn u g)
    (hg : MemLp g (ENNReal.ofReal p) (volumeOn (euclideanBall z R))) (i : Fin d) :
    ∃ v : W1pFunction (euclideanBall z (R/2)) (ENNReal.ofReal p),
      v.toFun =ᵐ[volumeOn (euclideanBall z (R/2))] fun x => u.grad x i := by
  let A := euclideanBall z R
  let B := euclideanBall z (R/2)
  have hR' : 0 < R/2 := by positivity
  have hBA : B ⊆ A := euclideanBall_mono hR'.le (by linarith)
  have hA := isOpenBoundedConvexDomain_euclideanBall z hR
  have hB := isOpenBoundedConvexDomain_euclideanBall z hR'
  let : IsFiniteMeasure (volumeOn A) := hA.isBoundedDomain.isFiniteMeasure_volumeOn
  have hp₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_two.trans hp₂⟩
  let F : Vec d → Vec d := fun x => (-g x) • basisVec i
  have hF : GradMemLpOn A (ENNReal.ofReal p) F := by
    intro j
    change MemLp (fun x => -g x * basisVec i j) (ENNReal.ofReal p) (volumeOn A)
    exact hg.neg.mul_const _
  have hF₂ : GradMemLpOn A 2 F := fun j => (hF j).mono_exponent hp₂
  obtain ⟨w, _, hw, _⟩ := exists_weakSolution_on_euclideanBall z hR (f := 0) MemLp.zero
    (by simp only [MeanZeroOn, Pi.zero_apply, integral_zero]) hF₂
  obtain ⟨_, _, hproj⟩ := exists_gradient_projection_bound_on_euclideanBall hd hp
  obtain ⟨hgrad, _⟩ := hproj z hR w hw hF
  let wₚ := w.toW1pOfGradMemLp (by omega : 0 < d) hA (volume_euclideanBall_pos z hR) p hp hgrad
  have hH := hu.sub_flux_isDistributionallyHarmonicOn hA.isOpen
    hA.isBoundedDomain.isBounded i hw
  let H : Vec d → ℝ := fun x => u.grad x i - w.toFun x
  have hLoc : LocallyIntegrable (A.indicator H) volume := by
    apply MemLp.locallyIntegrable (p := 2) _ (by norm_num)
    rw [memLp_indicator_iff_restrict hA.isOpen.measurableSet]
    exact (u.grad_memL2 i).sub w.memL2
  obtain ⟨v, _, hv, hvalue⟩ := exists_distributionWeylRepresentative (by omega : 0 < d) hR hLoc hH
  have hδ : 0 < R/8 := by positivity
  have hEq : Set.EqOn v (distributionMollify A H (R/8)) B := by
    intro x hx
    have hNorm := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR').mp hx
    exact hvalue x (hBA hx) (R/8) hδ (by linarith)
  let ψ : W1pFunction B (ENNReal.ofReal p) :=
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hB
      ((contDiff_distributionMollify hLoc hδ).of_le (by simp))
  let wB : W1pFunction B (ENNReal.ofReal p) := wₚ.restrict hB.isOpen hBA
  refine ⟨ψ + wB, ?_⟩
  filter_upwards [ae_restrict_mem hB.isOpen.measurableSet,
    hv.filter_mono (ae_mono (Measure.restrict_mono_set _ hBA))] with x hx he
  change distributionMollify A H (R/8) x + w.toFun x = u.grad x i
  rw [← hEq hx, he]
  exact sub_add_cancel _ _

end IsotropicDrift.Foundations.Neumann
