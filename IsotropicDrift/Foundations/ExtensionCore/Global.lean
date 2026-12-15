/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.WeakGradient

/-!
# Global Sobolev extension across the fixed obstacle

This gives Section 8, including the case of (H^1) data with a
higher-integrability gradient. All the norms in these lines are
unnormalized.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Construction Extension
open scoped ENNReal

/-- Global extension including preservation of the exterior Sobolev
representative, which gives the exterior trace identity in Section 8.
The value and gradient exponents may be different, as in Section 8. -/
theorem extension_global {d : ℕ} (hd : 3 ≤ d) {θ P p q : ℝ}
    (hθ : 0 < θ) (hP : 0 ≤ P) (hp : 3 / 2 < p) (hq : 3 / 2 < q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {Bs : Set (Label d)}, (obstacleSet Bs)ᶜ.Nonempty →
        volume (frontier (obstacleSet Bs)) = 0 →
        (∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
          (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal) →
        (∀ (z : Vec d) (r : ℝ), 0 < r →
          ∀ v : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
            (⨅ a : ℝ, eLpNorm (fun y => v y - a) (3 / 2)
              (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
                ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) v.grad) →
        ∀ u : W1pFunction (obstacleSet Bs)ᶜ (ENNReal.ofReal p),
          GradMemLpOn (obstacleSet Bs)ᶜ (ENNReal.ofReal q) u.grad →
          ∃ w : W1pFunction (univ : Set (Vec d)) (ENNReal.ofReal p),
            w.toFun = extend Bs u ∧ w.grad = piecewiseGradient Bs u u.grad ∧
            EqOn w.toFun u.toFun (obstacleSet Bs)ᶜ ∧ EqOn w.grad u.grad (obstacleSet Bs)ᶜ ∧
            GradMemLpOn (univ : Set (Vec d)) (ENNReal.ofReal q) w.grad ∧
            vecLpNorm (ENNReal.ofReal q) univ w.grad ≤
              C * vecLpNorm (ENNReal.ofReal q) (obstacleSet Bs)ᶜ u.grad ∧
            eLpNorm w (ENNReal.ofReal p) volume ≤ C * eLpNorm u (ENNReal.ofReal p) (volumeOn (obstacleSet Bs)ᶜ) := by
  obtain ⟨C, hC, hN⟩ := extend_piecewise_norms hd hθ hP hp hq
  obtain ⟨_, _, hP'⟩ := extend_piecewise_norms hd hθ hP hp hp
  refine ⟨C, hC, ?_⟩
  intro Bs hne hwall hdens hclear u hu
  have h := hN (Bs := Bs) (U := univ) (V := univ) isOpen_univ isOpen_univ Subset.rfl
    hne hwall hdens hclear (fun _ _ => subset_univ _)
  have h' := hP' (Bs := Bs) (U := univ) (V := univ) isOpen_univ isOpen_univ Subset.rfl
    hne hwall hdens hclear (fun _ _ => subset_univ _)
  rw [univ_inter] at h h'
  obtain ⟨hval, hg, hL, hD⟩ := h u hu
  obtain ⟨_, hg', _, _⟩ := h' u u.gradMemLp
  have hw := extend_hasWeakGradient hd hθ hP hp hne hwall hdens hclear u
  refine ⟨⟨extend Bs u, piecewiseGradient Bs u u.grad, hval, hg', hw⟩, rfl, rfl,
    (fun _ hx => extend_eq Bs u hx), ?_, hg, hD, ?_⟩
  · intro x hx
    change piecewiseGradient Bs u u.grad x = u.grad x
    rw [piecewiseGradient, ite_eq_right (fun hi => hx (interior_subset hi))]
  · simpa only [volumeOn, Measure.restrict_univ] using hL

end IsotropicDrift.Foundations.ExtensionCore

end
