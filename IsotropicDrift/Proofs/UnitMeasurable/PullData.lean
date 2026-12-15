/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitMeasurable.Affine
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Bounded coercive coefficients and `L^{2d}` drifts under the pull-back (Section 13)

If `a` is bounded and coercive on `B_s(z)` and `F ∈ L^{2d}(B_s(z))`, then `a ∘ T` is bounded and
coercive on `B_1(0)` with the same constants and `s F ∘ T ∈ L^{2d}(B_1(0))`, for `T y = z + s y`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

theorem isBoundedCoercive_affMap (z : Vec d) {s : ℝ} (hs : 0 < s) {a : Vec d → Mat d}
    {κ M : ℝ} (ha : IsBoundedCoercive a (eBall z s) κ M) :
    IsBoundedCoercive (fun y => a (affMap z s y)) (eBall (0 : Vec d) 1) κ M where
  meas i j := (ha.meas i j).comp_quasiMeasurePreserving (quasiMeasurePreserving_affMap z hs)
  bound_nonneg := ha.bound_nonneg
  bound := (ae_affMap_iff z hs).2 ha.bound
  coercive := (ae_affMap_iff z hs).2 ha.coercive

theorem memDriftLpOn_affMap (z : Vec d) {s : ℝ} (hs : 0 < s) {F : Vec d → Vec d}
    (hF : MemDriftLpOn (eBall z s) F) :
    MemDriftLpOn (eBall (0 : Vec d) 1) (fun y => s • F (affMap z s y)) := by
  obtain ⟨h1, h2⟩ := hF
  have hm : AEStronglyMeasurable (fun y => s • F (affMap z s y))
      (volume.restrict (eBall (0 : Vec d) 1)) :=
    (h1.comp_quasiMeasurePreserving (quasiMeasurePreserving_affMap z hs)).const_smul s
  refine ⟨hm, ?_⟩
  have h3 := (memLp_comp_affMap z hs h2).const_mul |s|
  refine h3.congr_norm ?_ ?_
  · exact PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hm
  · exact Filter.Eventually.of_forall fun y => by
      simp only [vecEuclideanNorm_smul, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg
        (vecEuclideanNorm_nonneg _)]

end IsotropicDrift.Proofs.UnitMeasurable

end
