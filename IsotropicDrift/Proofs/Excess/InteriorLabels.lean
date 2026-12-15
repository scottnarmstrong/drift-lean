/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # The finite family of labels interior to the cube in Step 2 -/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem detector_radius_pos (K : DimensionalConstants d) {β : Label d} (hβ : 0 < β.radius) :
    0 < K.rSep * β.radius := by
  have hc : 0 < cRad d := by unfold cRad; positivity
  exact mul_pos ((mul_pos (by norm_num) hc).trans_le K.rSep_ge) hβ

private theorem interior_detector_subset {Q : Set (Vec d)} (hQ : IsOpen Q)
    {z : Vec d} {r : ℝ} (hint : (eBall z r ∩ Q).Nonempty)
    (hface : ¬ (eBall z r ∩ frontier Q).Nonempty) : eBall z r ⊆ Q := by
  apply (eBall_preconnected z r).subset_of_closure_inter_subset hQ hint
  rintro x ⟨hxcl, hball⟩
  by_contra hx
  exact hface ⟨x, hball, by rw [frontier, hQ.interior_eq]; exact ⟨hxcl, hx⟩⟩

/-- The detector definition of interior labels gives a finite set and closed
(9hat r)-balls inside the cube, as used in Section 12. -/
theorem finite_interior_labels {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H)
    (y : Vec d) {R : ℝ} (hR : 0 < R) :
    let Q := cube y R
    let I := {β ∈ H | (eBall β.center (K.rSep * β.radius) ∩ Q).Nonempty ∧
      ¬ (eBall β.center (K.rSep * β.radius) ∩ frontier Q).Nonempty}
    I.Finite ∧
      (∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ Q) ∧
      ∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ Q := by
  intro Q I
  have hQ : IsOpen Q := Foundations.PoincareForms.isOpen_cube y R
  have hQb : Bornology.IsBounded Q := by
    change Bornology.IsBounded (cube y R)
    rw [Foundations.PoincareForms.cube_eq_metric_ball y hR]
    exact Metric.isBounded_ball
  have hin (β : Label d) (hβ : β ∈ I) : eBall β.center (K.rSep * β.radius) ⊆ Q :=
    interior_detector_subset hQ hβ.2.1 hβ.2.2
  refine ⟨(hH.1.2 Q hQb).subset ?_, hin, ?_⟩
  · intro β hβ
    refine ⟨hβ.1, hin β hβ ?_⟩
    change vecEuclideanNorm (β.center - β.center) < K.rSep * β.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact detector_radius_pos K (hH.1.1 β hβ.1).1
  · intro β hβ x hx
    apply hin β hβ
    have hr := (hH.1.1 β hβ.1).1
    have hc : 0 < cRad d := by unfold cRad; positivity
    have ht : 9 * cRad d < K.rSep :=
      (mul_lt_mul_of_pos_right (by norm_num : (9 : ℝ) < 24) hc).trans_le K.rSep_ge
    have hn : vecEuclideanNorm (x - β.center) ≤ 9 * (cRad d * β.radius) := hx
    change vecEuclideanNorm (x - β.center) < K.rSep * β.radius
    rw [← mul_assoc] at hn
    exact hn.trans_lt (mul_lt_mul_of_pos_right ht hr)

end IsotropicDrift.Construction

end
