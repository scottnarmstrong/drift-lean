/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.Motion
public import IsotropicDrift.Foundations.SweepCore.Attachment
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Transport of the ball and segment-center geometry

The geometric operations of Section 8 commute with the point action
of Section 8, including formation of the star-center set.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ} {O : Mat d} (hO : Homogenization.IsSignedPermutationMatrix O)
variable (z : Fin d → ℤ)

local notation "T" => sweepMotion hO z

/-- The round solve ball transforms by the point action. -/
theorem sweepMotion_image_euclideanBall (x : Vec d) {R : ℝ} (hR : 0 < R) :
    T '' euclideanBall x R = euclideanBall (T x) R := by
  rw [← GoodLambda.eBall_eq_roundBall x hR, ← GoodLambda.eBall_eq_roundBall (T x) hR,
    sweepMotion_image_eBall, sweepMotion_apply]

/-- The sweep radius and the exceptional generation are preserved. -/
theorem sweepMotion_image_sweepBall (β : Label d) :
    T '' sweepBall n β = sweepBall n (Label.act O z β) := by
  unfold sweepBall
  change T '' (if β.generation = n + 1 then _ else _) = (if β.generation = n + 1 then _ else _)
  split
  · exact sweepMotion_image_eBall hO z _ _
  · exact sweepMotion_image_eBall hO z _ _

/-- The underlying open set transforms with the ball labels. -/
theorem sweepMotion_image_ballsSet (Us : Set (Label d)) :
    T '' ballsSet Us = ballsSet (Label.act O z '' Us) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨β, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hβ, h⟩ := mem_iUnion.mp hy
    have hx : T y ∈ eBall (actPoint O z β.center) β.radius := by
      rw [← sweepMotion_image_eBall hO z]
      exact mem_image_of_mem _ h
    exact mem_iUnion.mpr ⟨Label.act O z β, mem_iUnion.mpr ⟨⟨β, hβ, rfl⟩, hx⟩⟩
  · intro hx
    obtain ⟨β', hx⟩ := mem_iUnion.mp hx
    obtain ⟨⟨β, hβ, rfl⟩, hx⟩ := mem_iUnion.mp hx
    change x ∈ eBall (actPoint O z β.center) β.radius at hx
    rw [← sweepMotion_image_eBall hO z] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact mem_image_of_mem _ (mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, hy⟩⟩)

/-- The observation domain is mapped to the domain of the moved ball. -/
theorem sweepMotion_image_sweepBprime (c : Vec d) (dom : SweepDomain) :
    T '' sweepBprime c dom = sweepBprime (T c) dom := by
  cases dom
  · change T '' univ = univ
    rw [Set.image_univ, Set.range_eq_univ.mpr (T).surjective]
  · rename_i r
    change T '' eBall c r = eBall (T c) r
    rw [sweepMotion_apply hO z c]
    exact sweepMotion_image_eBall hO z c r

private theorem sweepMotion_convexCombination (a y : Vec d) (s t : ℝ) (hst : s + t = 1) :
    T (s • a + t • y) = s • T a + t • T y := by
  have he (v w : Vec d) : s • v + t • w = v + t • (w - v) := by
    have hs : s = 1 - t := by linarith only [hst]
    rw [hs, sub_smul, one_smul, smul_sub]
    abel
  rw [he a y, he (T a) (T y)]
  have he₁ : a + t • (y - a) = a + (-t) • (a - y) := by rw [neg_smul, ← smul_neg, neg_sub]
  have he₂ : T a + t • (T y - T a) = T a + (-t) • (T a - T y) := by
    rw [neg_smul, ← smul_neg, neg_sub]
  rw [he₁, he₂, sweepMotion_add_smul_sub hO z]

/-- The segment-test center condition is invariant under the point action. -/
theorem sweepMotion_image_sweepCenters (Ω : Set (Vec d)) :
    T '' sweepCenters Ω = sweepCenters (T '' Ω) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩ y hy s t hs ht hst
    rw [← (T).image_closure] at hy ⊢
    obtain ⟨y, hy, rfl⟩ := hy
    rw [← sweepMotion_convexCombination hO z a y s t hst]
    exact mem_image_of_mem _ (ha hy hs ht hst)
  · intro hx
    refine ⟨(T).symm x, ?_, (T).apply_symm_apply x⟩
    intro y hy s t hs ht hst
    have h : T y ∈ closure (T '' Ω) := by
      rw [← (T).image_closure]
      exact mem_image_of_mem _ hy
    have hh := hx h hs ht hst
    have he := sweepMotion_convexCombination hO z ((T).symm x) y s t hst
    rw [(T).apply_symm_apply] at he
    rw [← he, ← (T).image_closure] at hh
    exact (T).injective.mem_set_image.mp hh

end IsotropicDrift.Foundations.SweepCore
