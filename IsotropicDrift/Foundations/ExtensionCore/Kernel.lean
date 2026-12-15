/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorCutoff
public import IsotropicDrift.Foundations.Extension.ExteriorLinear
public import IsotropicDrift.Construction.KitObstacle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The fixed-obstacle extension kernel

Section 8 defines the operator by averaging over the exterior with a
smooth radial cutoff that is one on the radius-two ball and compactly
supported in the radius-three ball.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Construction Extension
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The cutoff in Section 8. Composing the existing squared-distance cutoff
with a second transition keeps its closed support strictly inside the
radius-three ball. -/
@[expose] noncomputable def cutoff (x : Vec d) : ℝ :=
  Real.smoothTransition (2 * exteriorCutoff x - 1)

/-- Properties of the radial test function specified at Section 8. -/
theorem cutoff_properties (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoff (d := d)) ∧
      (∃ L : ℝ≥0, LipschitzWith L (cutoff (d := d))) ∧
      (∀ x : Vec d, cutoff x ∈ Icc (0 : ℝ) 1) ∧
      EqOn cutoff 1 (euclideanBall (0 : Vec d) 2) ∧
      tsupport cutoff ⊆ euclideanBall (0 : Vec d) 3 := by
  obtain ⟨hη, _, _, hone, hzero⟩ := exteriorCutoff_properties d
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (cutoff (d := d)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hη).sub contDiff_const)
  have hsub : tsupport (cutoff (d := d)) ⊆ {x | (1 / 2 : ℝ) ≤ exteriorCutoff x} := by
    apply closure_minimal _ (isClosed_le continuous_const hη.continuous)
    intro x hx
    by_contra hn
    change ¬ (1 / 2 : ℝ) ≤ exteriorCutoff x at hn
    apply hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [lt_of_not_ge hn])
  have hsub' : tsupport (cutoff (d := d)) ⊆ euclideanBall 0 3 :=
    hsub.trans fun x hx => by
      by_contra hn
      have hz := hzero hn
      change exteriorCutoff x = 0 at hz
      change (1 / 2 : ℝ) ≤ exteriorCutoff x at hx
      linarith only [hx, hz]
  have hcomp : HasCompactSupport (cutoff (d := d)) :=
    (isCompact_euclideanClosedBall (0 : Vec d) (by norm_num : (0 : ℝ) ≤ 3)).of_isClosed_subset
      (isClosed_tsupport _) (hsub'.trans (euclideanBall_subset_euclideanClosedBall _ _))
  refine ⟨hsm, ContDiff.lipschitzWith_of_hasCompactSupport hcomp hsm (by norm_num),
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, hsub'⟩
  intro x hx
  unfold cutoff
  rw [hone hx]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The cutoff vanishes outside the open support ball of Section 8. -/
theorem cutoff_eq_zero :
    EqOn (cutoff (d := d)) 0 (euclideanBall (0 : Vec d) 3)ᶜ :=
  fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx ((cutoff_properties d).2.2.2.2 h))

/-- The extension of Section 8, evaluated on a scalar representative. The
extant averaging formula uses the input representative on the null boundary. -/
@[expose] noncomputable def extend (Bs : Set (Label d)) (u : Vec d → ℝ) : Vec d → ℝ :=
  exteriorFill (obstacleSet Bs)ᶜ cutoff u

/-- The extension fixes the input on the exterior, as in Section 8. -/
theorem extend_eq (Bs : Set (Label d)) (u : Vec d → ℝ) {x : Vec d} (hx : x ∉ obstacleSet Bs) :
    extend Bs u x = u x :=
  exteriorFill_eq hx

/-- The extension preserves constants (Section 8). -/
theorem extend_const {Bs : Set (Label d)} (hne : (obstacleSet Bs)ᶜ.Nonempty)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ closure (obstacleSet Bs)ᶜ, ∀ r > 0,
      θ * (volume (euclideanBall z r)).toReal ≤
        (volume (euclideanBall z r ∩ (obstacleSet Bs)ᶜ)).toReal)
    (a : ℝ) :
    extend Bs (fun _ => a) = fun _ => a := by
  obtain ⟨hsm, _, hb, hone, _⟩ := cutoff_properties d
  funext x
  apply exteriorFill_const (U := univ) a _ (mem_univ x)
  intro y hy
  have ht := exteriorDepth_pos hne hy.2
  exact (mul_pos (div_pos hθ (by positivity)) (volume_euclideanBall_toReal_pos _ (by positivity))).trans_le
    (exteriorMass_lower_bound hne isClosed_closure.measurableSet.compl ht hsm.continuous
      hb hone cutoff_eq_zero (fun z hz => hdens z (subset_closure hz)))

/-- Linearity of the average on data integrable on its observation balls
(Section 8). -/
theorem extend_linear {Bs : Set (Label d)} (hne : (obstacleSet Bs)ᶜ.Nonempty)
    {u v : Vec d → ℝ}
    (hu : ∀ x ∈ interior (obstacleSet Bs),
      IntegrableOn u (euclideanBall x (3 * exteriorDepth (obstacleSet Bs)ᶜ x) ∩ (obstacleSet Bs)ᶜ))
    (hv : ∀ x ∈ interior (obstacleSet Bs),
      IntegrableOn v (euclideanBall x (3 * exteriorDepth (obstacleSet Bs)ᶜ x) ∩ (obstacleSet Bs)ᶜ))
    (a : ℝ) :
    extend Bs (u + a • v) = extend Bs u + a • extend Bs v := by
  obtain ⟨hsm, _, hb, _, _⟩ := cutoff_properties d
  have hi : ∀ x ∉ closure (obstacleSet Bs)ᶜ, x ∈ interior (obstacleSet Bs) := by
    intro x hx
    rwa [closure_compl, notMem_compl_iff] at hx
  funext x
  have hadd := exteriorFill_add_on (U := univ) hne hsm.continuous hb cutoff_eq_zero
    (fun y hy => hu y (hi y hy.2)) (fun y hy => (hv y (hi y hy.2)).smul a) (mem_univ x)
  rw [exteriorFill_smul] at hadd
  exact hadd

end IsotropicDrift.Foundations.ExtensionCore

end
