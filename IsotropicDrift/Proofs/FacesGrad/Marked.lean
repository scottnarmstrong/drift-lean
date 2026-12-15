/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.State
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.ContractionStep.Gluing
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.GaugeSens.MarkedClosure
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-! # The marked set for parent and child coefficients

The marked set of Section 10 gives (S1) for the parent cube and preserves
agreement of the face-modified coefficients off the marked set.
-/

public section

open Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem closed_nine_subset_of_detector {K : DimensionalConstants d} {β : Label d}
    {W : Set (PDE.Vec d)} (hr : 0 < β.radius)
    (hdet : eBall β.center (K.rSep * β.radius) ⊆ W) :
    closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W := by
  intro x hx
  apply hdet
  have hrad : 9 * cRad d < K.rSep :=
    (show 9 * cRad d < 24 * cRad d by linarith only [cRad_pos d]).trans_le K.rSep_ge
  have hle : PDE.vecEuclideanNorm (x - β.center) ≤ 9 * (cRad d * β.radius) := hx
  exact hle.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hrad hr)

/-- For the marked seed covering the child frontier strips, the restricted
marked closure separates the interior labels as in (S1). On each child outside
this set the parent and child coefficients agree (Section 10). -/
theorem marked_cubeCoeff_agreement (hd : 3 ≤ d) :
    ForHierarchyScales d fun K _ S =>
    ∀ (n : ℕ) (D : Set (Hole d)) (st : State d) (ω : Realization d) (σ : ℝ),
    IsAdmissibleHierarchy S n st.labels →
    ∀ (z : PDE.Vec d) (R : ℝ), 0 < R →
    ∀ (seed : Set (PDE.Vec d)), IsClosed seed →
    ∀ (I : Finset (Label d)), (I : Set (Label d)) ⊆ st.labels →
    let W := cube z R
    (∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ W) →
    ∀ b : ℝ, (∀ β ∈ st.labels, K.rSep * β.radius + 4 * (cRad d * β.radius) ≤ b) →
    let F := markedClosure st.labels n seed ∩ closure W
    let M := markedLabels st.labels n seed
    IsClosed F ∧ F ⊆ closure W ∧
    (∀ β ∈ (I : Set (Label d)) ∩ M, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ W) ∧
    (∀ β ∈ (I : Set (Label d)) \ M, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ F) ∧
    ∀ Q : Set (PDE.Vec d), IsOpen Q → Q ⊆ W →
      (∀ x ∈ Q, (∃ y ∈ frontier Q, dist x y < b) → x ∈ seed) →
      EqOn (cubeCoeff K D st ω σ W) (cubeCoeff K D st ω σ Q) (Q \ F) := by
  apply (marked_closure_props hd).mono
  intro K α S hmark n D st ω σ hH z R hR seed hs I hI W hdet b hb F M
  obtain ⟨hF, hseed, _, _, _, hS1⟩ := hmark n st.labels hH seed hs
  have hr β (hβ : β ∈ st.labels) : 0 < β.radius := (hH.1.1 β hβ).1
  obtain ⟨hm, hu⟩ := hS1 z R hR I hI fun β hβ =>
    closed_nine_subset_of_detector (hr β (hI hβ)) (hdet β hβ)
  refine ⟨hF.inter isClosed_closure, inter_subset_right, hm, hu, ?_⟩
  intro Q hQ hQW hstrip x hx
  refine cubeCoeff_eqOn_away_child_frontier K D st ω σ b hQ
    (Foundations.PoincareForms.isOpen_cube z R) hQW hr hb ?_
  refine ⟨hx.1, fun y hy => le_of_not_gt fun hxy => hx.2 ?_⟩
  exact ⟨hseed (hstrip x hx.1 ⟨y, hy, hxy⟩), subset_closure (hQW hx.1)⟩

end IsotropicDrift.Construction

end
