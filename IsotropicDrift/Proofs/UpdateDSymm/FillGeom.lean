/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Geometry
public import IsotropicDrift.Foundations.ConstitutiveCore.FillGeometry

/-!
# The fill domains under a motion (Section 8, Section 11)

For a motion `T` with label action `lab`: `H_{lab I}(c) = T H_I(c)`, the union of the components of
`H(3.6)` meeting a window moves with the window, and so do the labels inside a set.
-/

public section

open Set PDE

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} (g : UpdCovMotion d)

namespace UpdCovMotion

theorem fillBalls_lab (I : Set (Label d)) (c : ℝ) :
    fillBalls (g.lab '' I) c = g.T '' fillBalls I c := by
  unfold fillBalls
  rw [Set.image_iUnion₂, Set.biUnion_image]
  refine iUnion₂_congr fun β _ => ?_
  rw [g.image_eBall]
  simp only [lab_center, lab_radius]

theorem fillComponents_lab (H : Set (Label d)) (U : Set (Vec d)) :
    fillComponents (g.lab '' H) (g.T '' U) = g.T '' fillComponents H U := by
  unfold fillComponents
  rw [g.fillBalls_lab, ← Set.image_inter g.T.injective, Set.biUnion_image, Set.image_iUnion₂]
  refine iUnion₂_congr fun x hx => ?_
  exact (g.image_connectedComponentIn _ hx.1).symm

theorem labelsInside_lab (I : Set (Label d)) (c : ℝ) (C : Set (Vec d)) :
    labelsInside (g.lab '' I) c (g.T '' C) = g.lab '' labelsInside I c C := by
  ext β'
  obtain ⟨β, rfl⟩ := g.lab.surjective β'
  have hI : g.lab β ∈ g.lab '' I ↔ β ∈ I := g.lab.injective.mem_set_image
  have hJ : g.lab β ∈ g.lab '' labelsInside I c C ↔ β ∈ labelsInside I c C :=
    g.lab.injective.mem_set_image
  rw [hJ]
  unfold labelsInside
  simp only [mem_ofPred_eq, hI]
  refine and_congr_right fun _ => ?_
  rw [lab_center, lab_radius, ← g.image_eBall, Set.image_subset_image_iff g.T.injective]

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
