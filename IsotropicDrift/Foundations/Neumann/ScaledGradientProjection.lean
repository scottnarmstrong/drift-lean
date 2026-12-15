/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.FluxAffine
public import IsotropicDrift.Foundations.Neumann.ProjectionClosedGraph
import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# Scale-invariant gradient bounds for Neumann flux data

The flux projection on round balls and annuli has the same bound on
every translate and dilate, as used in Section 4 of an earlier version.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem transport_projection_bound {p C : ℝ}
    (hC : ∀ (v : H1Function U) {F : Vec d → Vec d} (_ : IsWeakSolution v 0 F)
      (hF : GradMemLpOn U (ENNReal.ofReal p) F),
      ∃ hG : GradMemLpOn U (ENNReal.ofReal p) v.grad,
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hF.toHilbertVectorLp‖)
    (z : Vec d) {R : ℝ} (hR : 0 < R)
    {u : H1Function (translateSet z (R • U))} {F : Vec d → Vec d}
    (hu : IsWeakSolution u 0 F)
    (hF : GradMemLpOn (translateSet z (R • U)) (ENNReal.ofReal p) F) :
    ∃ hG : GradMemLpOn (translateSet z (R • U)) (ENNReal.ofReal p) u.grad,
      ‖hG.toHilbertVectorLp‖ ≤ C * ‖hF.toHilbertVectorLp‖ := by
  obtain ⟨v, hv, hvSol⟩ := hu.pullback_affine_flux z hR
  have hF' : GradMemLpOn U (ENNReal.ofReal p) (fun x => F (R • x + z)) :=
    fun i => (memLp_comp_affine_iff z hR (fun x => F x i)).mpr (hF i)
  obtain ⟨hG', h⟩ := hC v hvSol hF'
  have hG : GradMemLpOn (translateSet z (R • U)) (ENNReal.ofReal p) u.grad :=
    fun i => (memLp_comp_affine_iff z hR (fun x => u.grad x i)).mp
      (by simpa only [hv] using hG' i)
  refine ⟨hG, ?_⟩
  let k : ℝ≥0∞ := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)
  have hk₀ : 0 < ENNReal.ofReal ((R ^ d)⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
  have hk : 0 < k.toReal := ENNReal.toReal_pos
    (ENNReal.rpow_pos hk₀ ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  have hn (g : Vec d → Vec d) :
      eLpNorm (fun x => vecEuclideanNorm (g (R • x + z)))
          (ENNReal.ofReal p) (volumeOn U) =
        k * eLpNorm (fun x => vecEuclideanNorm (g x)) (ENNReal.ofReal p)
          (volumeOn (translateSet z (R • U))) :=
    eLpNorm_comp_affine_eq z hR _ (fun x => vecEuclideanNorm (g x))
  simp only [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm, hv, hn, ENNReal.toReal_mul] at h
  rw [← mul_assoc, mul_comm C k.toReal, mul_assoc] at h
  simpa only [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] using
    (le_of_mul_le_mul_left h hk)

/-- The round-annulus gradient projection estimate is uniform in the
center and dilation, for each fixed pair of template radii. -/
theorem exists_gradient_projection_bound_on_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ} (_ : 0 < R),
      let U := roundAnnulus z (R * a) (R * b)
      ∀ (u : H1Function U) {F : Vec d → Vec d} (_ : IsWeakSolution u 0 F)
        (hF : GradMemLpOn U (ENNReal.ofReal p) F),
        ∃ hG : GradMemLpOn U (ENNReal.ofReal p) u.grad,
          ‖hG.toHilbertVectorLp‖ ≤ C * ‖hF.toHilbertVectorLp‖ := by
  obtain ⟨C, hC, h⟩ := exists_gradient_projection_bound_on_roundAnnulus_zero hd ha hab hp
  refine ⟨C, hC, fun z R hR => ?_⟩
  dsimp only
  rw [← translate_roundAnnulus z, ← smul_roundAnnulus_zero hR]
  exact fun _ _ hu hF => transport_projection_bound h z hR hu hF

/-- The round-ball gradient projection estimate is uniform in the
center and radius. -/
theorem exists_gradient_projection_bound_on_euclideanBall
    (hd : 2 ≤ d) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ} (_ : 0 < R),
      let U := euclideanBall z R
      ∀ (u : H1Function U) {F : Vec d → Vec d} (_ : IsWeakSolution u 0 F)
        (hF : GradMemLpOn U (ENNReal.ofReal p) F),
        ∃ hG : GradMemLpOn U (ENNReal.ofReal p) u.grad,
          ‖hG.toHilbertVectorLp‖ ≤ C * ‖hF.toHilbertVectorLp‖ := by
  obtain ⟨C, hC, h⟩ := exists_gradient_projection_bound_on_euclideanBall_zero hd one_pos hp
  refine ⟨C, hC, fun z R hR => ?_⟩
  dsimp only
  rw [euclideanBall_eq_translateSet_smul_unit_of_pos z hR]
  exact fun _ _ hu hF => transport_projection_bound h z hR hu hF

end IsotropicDrift.Foundations.Neumann
