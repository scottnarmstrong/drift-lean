/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Foundations.Gluing.LevelInterface
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The marked and unmarked exteriors

The paper, Section 12. The ball containment
and null-set conclusions use only the displayed parts of (S1) and (S2).
-/

public section

open PDE MeasureTheory Filter Set

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ}

private theorem closedEBall_six_subset_nine (z : Vec d) (r : ℝ) :
    Construction.closedEBall z (6 * r) ⊆ Construction.closedEBall z (9 * r) := by
  intro x hx
  change vecEuclideanNorm (x - z) ≤ 6 * r at hx
  change vecEuclideanNorm (x - z) ≤ 9 * r
  linarith only [hx, vecEuclideanNorm_nonneg (x - z)]

private theorem closure_ball_union_subset (I : Finset (Label d)) :
    closure (⋃ β ∈ I, eBall β.center (9 * (cRad d * β.radius))) ⊆
      ⋃ β ∈ I, Construction.closedEBall β.center (9 * (cRad d * β.radius)) := by
  refine closure_minimal ?_ (isClosed_biUnion_finset fun i _ => ?_)
  · exact iUnion_mono fun i => iUnion_mono fun _ x hx => by
      change vecEuclideanNorm (x - i.center) < 9 * (cRad d * i.radius) at hx
      exact hx.le
  · exact isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const

private theorem ae_mem_closedEBall_imp_mem_eBall (hd : 3 ≤ d) (z : Vec d) (r : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Construction.closedEBall z r → x ∈ eBall z r := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · exact ae_of_all _ fun x hx =>
      False.elim ((vecEuclideanNorm_nonneg (x - z)).not_gt (lt_of_le_of_lt hx hneg))
  · subst r
    have hz : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ ({z} : Set (Vec d)) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using (measure_singleton z : volume {z} = 0)
    filter_upwards [hz] with x hx h
    have hnorm : vecEuclideanNorm (x - z) = 0 :=
      le_antisymm h (vecEuclideanNorm_nonneg _)
    exact False.elim (hx (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp hnorm)))
  · have hnull : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ euclideanSphere z r := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using Gluing.volume_euclideanSphere z hpos
    exact hnull.mono fun x hx h => by
      change vecEuclideanNorm (x - z) < r
      refine lt_of_le_of_ne h fun he => hx ?_
      change euclideanSqDist x z = r ^ 2
      rw [euclideanSqDist, ← vecEuclideanNorm_sq, he]

/-- Section 12. The marked and unmarked sampling neighborhoods
lie in their assigned sets, and outside their cores both exterior bounds
apply. Open marked cores give the same containment almost everywhere in Q. -/
theorem marked_unmarked_exteriors (hd : 3 ≤ d) {Q F KPlus KMinus : Set (Vec d)}
    (Im Iu : Finset (Label d))
    (hm : ∀ β ∈ Im, Construction.closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ Q)
    (hu : ∀ β ∈ Iu, Construction.closedEBall β.center (9 * (cRad d * β.radius)) ⊆ Q \ F)
    (hKPlus : KPlus ⊆ ⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
      Construction.closedEBall β.center (6 * (cRad d * β.radius)))
    (hKMinus : KMinus ⊆ ⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
      Construction.closedEBall β.center (6 * (cRad d * β.radius))) :
    let D := Q \ F
    let E := (Q \ KPlus) ∩ (Q \ KMinus)
    closure (⋃ β ∈ Im, eBall β.center (9 * (cRad d * β.radius))) ⊆ F ∩ Q ∧
    closure (⋃ β ∈ Iu, eBall β.center (9 * (cRad d * β.radius))) ⊆ D ∧
    (D \ (⋃ β ∈ Iu, Construction.closedEBall β.center (6 * (cRad d * β.radius)))) ⊆ E ∧
    ∀ᵐ x ∂volume, x ∈ (Q ∩ F) \ (⋃ β ∈ Im, eBall β.center (6 * (cRad d * β.radius))) → x ∈ E := by
  dsimp only
  have hcl {I : Finset (Label d)} {S : Set (Vec d)}
      (h : ∀ β ∈ I, Construction.closedEBall β.center (9 * (cRad d * β.radius)) ⊆ S) :
      closure (⋃ β ∈ I, eBall β.center (9 * (cRad d * β.radius))) ⊆ S :=
    (closure_ball_union_subset I).trans (iUnion₂_subset h)
  refine ⟨hcl hm, hcl hu, ?_, ?_⟩
  · intro x hx
    have hnot : x ∉ ⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        Construction.closedEBall β.center (6 * (cRad d * β.radius)) := by
      intro h
      obtain ⟨β, hβ, hball⟩ := mem_iUnion₂.mp h
      rcases hβ with hβ | hβ
      · exact hx.1.2 (hm β hβ (closedEBall_six_subset_nine _ _ hball)).1
      · exact hx.2 (mem_iUnion₂.mpr ⟨β, hβ, hball⟩)
    exact ⟨⟨hx.1.1, fun h => hnot (hKPlus h)⟩, ⟨hx.1.1, fun h => hnot (hKMinus h)⟩⟩
  · classical
    have hb := ae_all_iff.2 fun β : ↥Im =>
      ae_mem_closedEBall_imp_mem_eBall hd β.1.center (6 * (cRad d * β.1.radius))
    filter_upwards [hb] with x hx hF
    have hnot : x ∉ ⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        Construction.closedEBall β.center (6 * (cRad d * β.radius)) := by
      intro h
      obtain ⟨β, hβ, hball⟩ := mem_iUnion₂.mp h
      rcases hβ with hβ | hβ
      · exact hF.2 (mem_iUnion₂.mpr ⟨β, hβ, hx ⟨β, hβ⟩ hball⟩)
      · exact (hu β hβ (closedEBall_six_subset_nine _ _ hball)).2 hF.1.2
    exact ⟨⟨hF.1.1, fun h => hnot (hKPlus h)⟩, ⟨hF.1.1, fun h => hnot (hKMinus h)⟩⟩

end IsotropicDrift.Foundations.GaugeSens
