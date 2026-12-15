/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.ComponentDescent
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Roots
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.Tactic.Positivity

/-!
# The fixed obstacle is an attached union
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.fixed`, main claim** (Section 7): at most one ball per member, either `B_{tρ}(z)` or a
ball centered on the boundary of the higher retained union; `K^{(t)}(𝓛)` is an attached union on
`ℋ` with offset `0`, whose roots are the retained balls `B_{tρ}(z)`. -/
theorem fixed_obstacle_attached (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S _ H _ L t =>
      (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
      (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
        (Q.ball = c.dilate t ∨ Q.ball.center ∈
          frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
      IsAttachedUnion S H 0 (obstacleBalls t L) ∧
      ∀ Q ∈ retained t L,
        (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
        (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅) := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht'
  obtain ⟨hunique, hcenters, hscaled, hI, hroots⟩ :=
    fixed_local_attachment_data hd hH hL hA ht ht' hsep hm hg hgs
  refine ⟨hunique, hcenters, ⟨hscaled, hI, ?_⟩, hroots⟩
  let M := cAttach d * (gammaStar S * S.r n)
  have hb {B : LBall d} (hB : B ∈ obstacleBalls t L) :=
    retained_member_bounds hd hH hL hA ht ht' hB
  have hstage (B : LBall d) (hB : B ∈ obstacleBalls t L) : B.label.generation ≤ n :=
    (hH.1.1 _ (hb hB).1).2.2
  have hM (B : LBall d) (hB : B ∈ obstacleBalls t L) : B.radius ≤ M := by
    have hR := ((hb hB).2.2.1)
    rw [mul_comm (cRad d), mul_assoc] at hR
    have hupper := label_radius_le_stage_mul S hH (hb hB).1
    have hmono := mul_le_mul_of_nonneg_left ((stage_radius_strictMono S).monotone (hstage B hB))
      (gammaStar_pos S).le
    exact hR.trans (mul_le_mul_of_nonneg_left (hupper.trans hmono)
      (zero_le_one.trans (one_le_cAttach d)))
  refine attachedClauseII_of_spacing (by omega) (fun _ hB => retained_member_pos hd hH hL ht ht' hB)
    hM hstage hg.le (small_gHole hg hgs) ?_ ?_ hI
  · intro B hB C hC hlt
    exact retained_radius_gap hd hH hL hA ht ht' hm hB hC hlt
  · intro B hB C hC hne he
    exact retained_centers_separated hd hH hL hA ht ht' hsep hB hC
      (fun he' => hne (hscaled.1 hB hC he')) he

end IsotropicDrift.Construction
