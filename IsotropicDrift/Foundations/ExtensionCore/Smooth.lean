/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.Norms
import IsotropicDrift.Foundations.Extension.ExteriorSobolev
import IsotropicDrift.Foundations.Extension.ExteriorTrace

/-!
# Extension of smooth ambient data

The continuous boundary identity and the weak gradient of the
kernel fill of compactly supported smooth ambient data are the
smooth-input step in Section 8.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open Construction Extension PDE Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ}

/-- For continuous ambient data, the extension takes the same limiting value
on the obstacle boundary (Section 8). -/
theorem extend_continuousAt_boundary {Bs : Set (Label d)} (hne : (obstacleSet Bs)ᶜ.Nonempty)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0,
      θ * (volume (euclideanBall z r)).toReal ≤ (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    {u : Vec d → ℝ} (hu : Continuous u) {x : Vec d} (hx : x ∈ frontier (obstacleSet Bs)) :
    ContinuousAt (extend Bs u) x ∧ extend Bs u x = u x := by
  obtain ⟨hsm, _, hb, hone, _⟩ := cutoff_properties d
  have hx' : x ∈ closure (obstacleSet Bs)ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hx
    exact hx.2
  refine ⟨continuousAt_exteriorFill_of_mem_closure hx' hne isClosed_closure.measurableSet.compl hu
    hsm.continuous hb hone cutoff_eq_zero hθ (fun z hz => hdens z (subset_closure hz)), ?_⟩
  rw [extend, exteriorFill, ite_eq_left hx']

/-- The normalised-kernel fill of an ambient compactly supported smooth
function has the expected weak gradient on the entire target patch,
including across the obstacle boundary (Section 8). -/
theorem extend_smooth_hasWeakGradient (hd : 3 ≤ d) {θ P p : ℝ}
    (hθ : 0 < θ) (hP : 0 ≤ P) (hp : 3 / 2 < p)
    {Bs : Set (Label d)} {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (hne : (obstacleSet Bs)ᶜ.Nonempty)
    (hwall : volume (frontier (obstacleSet Bs)) = 0)
    (hdens : ∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0,
      θ * (volume (euclideanBall z r)).toReal ≤ (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    (hclear : ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ w : W1pFunction (eBall z (cZero d * r) \ obstacleSet Bs) (3 / 2),
        (⨅ a : ℝ, eLpNorm (fun y => w y - a) (3 / 2)
          (volume.restrict (eBall z r \ obstacleSet Bs))) ≤
            ENNReal.ofReal (P * r) * vecLpNorm (3 / 2) (eBall z (cZero d * r) \ obstacleSet Bs) w.grad)
    (hobs : ∀ x ∈ U ∩ interior (obstacleSet Bs),
      euclideanBall x (3 * cZero d * exteriorDepth (obstacleSet Bs)ᶜ x) ⊆ V)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    HasWeakGradientOn U (extend Bs φ) (piecewiseGradient Bs φ (classicalGradient φ)) := by
  let K := obstacleSet Bs
  let E := Kᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hfront : volume (frontier E) = 0 := by rwa [frontier_compl]
  have hobs' : ∀ x ∈ U \ closure E, euclideanBall x (3 * cZero d * exteriorDepth E x) ⊆ V := by
    intro x hx
    apply hobs x ⟨hx.1, ?_⟩
    simpa only [E, closure_compl, notMem_compl_iff] using hx.2
  let u := W1pFunction.ofContDiff (hV.inter hE) hφ hφc (ENNReal.ofReal p)
  obtain ⟨hsm, ⟨L, hL⟩, hb, hone, _⟩ := cutoff_properties d
  obtain ⟨_, _, hs⟩ := exists_w1p_exteriorFill_of_contDiff d L hθ
    (by norm_num : (1 : ℝ) ≤ 3 / 2) hp (four_thirds_le_cZero hd)
    (show 0 ≤ 6 * P by positivity)
  obtain ⟨w, hw, _, hwe, hwo, _, _⟩ := hs hne hE hU hV hUV hfront hL (hsm.of_le (by simp))
    hb hone cutoff_eq_zero (fun z hz => hdens z (subset_closure hz)) hobs' hφ hφc
    (fun x hx => clearing_oscillation hd hne hclear hp.le hx.2 (hobs' x hx) u)
  let G := piecewiseGradient Bs φ (classicalGradient φ)
  have hG : w.grad =ᵐ[volumeOn U] G := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hwall)] with x hx hxf
    by_cases hxi : x ∈ interior K
    · have hxc : x ∉ closure E := by simpa only [E, closure_compl, notMem_compl_iff] using hxi
      change w.grad x = piecewiseGradient Bs φ (classicalGradient φ) x
      rw [piecewiseGradient, ite_eq_left hxi]
      exact hwo ⟨hx, hxc⟩
    · have hxe : x ∈ E := fun hxK => hxf (by
        exact ⟨subset_closure hxK, hxi⟩)
      change w.grad x = piecewiseGradient Bs φ (classicalGradient φ) x
      rw [piecewiseGradient, ite_eq_right hxi]
      exact hwe ⟨hx, hxe⟩
  intro i f hfs hfc hft
  have hwf := integral_congr_ae (hw.mono fun x hx =>
    congrArg (fun z => z * fderiv ℝ f x (basisVec i)) hx)
  have hGf := integral_congr_ae (hG.mono fun x hx => congrArg (fun z : Vec d => z i * f x) hx)
  change (∫ x, exteriorFill E cutoff φ x * fderiv ℝ f x (basisVec i) ∂volumeOn U) =
    -∫ x, G x i * f x ∂volumeOn U
  rw [← hwf, ← hGf]
  exact w.hasWeakGradient i f hfs hfc hft

end IsotropicDrift.Foundations.ExtensionCore

end
