/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Global
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceDensity

/-!
# Density of restrictions of ambient smooth functions

In Section 8, restrictions of ambient compactly supported smooth
functions are dense in the exterior Sobolev space. This follows by
approximating the global extension and restricting the approximation.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Filter Construction Extension
open scoped ENNReal Topology

/-- Ambient smooth compactly supported approximation in the unnormalized
exterior Sobolev norms (Section 8). Convergence of each native gradient
coordinate is equivalent to convergence in the Euclidean vector norm. -/
theorem exists_smooth_approx_on_exterior {d : ℕ} (hd : 3 ≤ d) {θ P p : ℝ}
    (hθ : 0 < θ) (hP : 0 ≤ P) (hp : 3 / 2 < p)
    {Bs : Set (Label d)} (hne : (obstacleSet Bs)ᶜ.Nonempty)
    (hwall : volume (frontier (obstacleSet Bs)) = 0)
    (hdens : ∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0,
      θ * (volume (euclideanBall z r)).toReal ≤ (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    (hclear : ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
        (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
          (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
            ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad)
    (u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p)) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u.toFun) (ENNReal.ofReal p) (volumeOn (obstacleSet Bs)ᶜ)) atTop (𝓝 0) ∧
      ∀ i : Fin d, Tendsto (fun n => eLpNorm (fun x => classicalGradient (φ n) x i - u.grad x i)
        (ENNReal.ofReal p) (volumeOn (obstacleSet Bs)ᶜ)) atTop (𝓝 0) := by
  obtain ⟨_, _, hT⟩ := extension_global hd hθ hP hp hp
  obtain ⟨w, _, _, hwe, hwg, _, _, _⟩ := hT hne hwall hdens hclear u u.gradMemLp
  have hp₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith only [hp])
  obtain ⟨a⟩ := w.hasSupportedSmoothApproximation_univ hp₁ ENNReal.ofReal_ne_top
  have hE : MeasurableSet (obstacleSet Bs)ᶜ := isClosed_closure.measurableSet.compl
  have hsub : volumeOn (obstacleSet Bs)ᶜ ≤ volumeOn (univ : Set (Vec d)) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  refine ⟨a.approx, fun n => ⟨a.approx_smooth n, a.approx_hasCompactSupport n⟩, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a.tendsto_value
      (fun _ => bot_le) fun n => ?_
    have heq : (a.approx n - w.toFun) =ᵐ[volumeOn (obstacleSet Bs)ᶜ] (a.approx n - u.toFun) :=
      ae_restrict_of_forall_mem hE fun x hx => congrArg (a.approx n x - ·) (hwe hx)
    rw [← eLpNorm_congr_ae heq]
    exact eLpNorm_mono_measure _ hsub
  · intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (a.tendsto_grad i)
      (fun _ => bot_le) fun n => ?_
    have heq : (fun x => classicalGradient (a.approx n) x i - w.grad x i) =ᵐ[volumeOn (obstacleSet Bs)ᶜ]
        (fun x => classicalGradient (a.approx n) x i - u.grad x i) :=
      ae_restrict_of_forall_mem hE fun x hx => congrArg (fun v : Vec d => classicalGradient (a.approx n) x i - v i) (hwg hx)
    rw [← eLpNorm_congr_ae heq]
    exact eLpNorm_mono_measure _ hsub

end IsotropicDrift.Foundations.ExtensionCore

end
