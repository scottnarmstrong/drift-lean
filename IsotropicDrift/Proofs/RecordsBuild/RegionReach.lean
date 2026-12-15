/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Configurations
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Tactic.Linarith

/-!
# Reach of the regions of a set (Section 13, Section 11)

If the regions of two sets meet, then every point of one set is within a controlled distance of the
other set, for disjoint holes lying in the `1.85`-dilations of their root balls.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Two points of the screen `B_{1.85 r_D}(x_D)` of a hole of root radius at most `ρ` are within
`3.7 ρ`. -/
theorem screen_diam {E : Hole d} {ρ : ℝ} (hrad : E.rootRadius ≤ ρ)
    {u v : PDE.Vec d} (hu : u ∈ eBall E.rootCenter (1.85 * E.rootRadius))
    (hv : v ∈ eBall E.rootCenter (1.85 * E.rootRadius)) :
    PDE.vecEuclideanNorm (u - v) ≤ 3.7 * ρ := by
  have hu' : PDE.vecEuclideanNorm (u - E.rootCenter) < 1.85 * E.rootRadius := hu
  have hv' : PDE.vecEuclideanNorm (v - E.rootCenter) < 1.85 * E.rootRadius := hv
  have h := euclidean_dist_triangle u E.rootCenter v
  rw [PDE.vecEuclideanNorm_sub_comm E.rootCenter v] at h
  linarith only [h, hu', hv', hrad]

/-- A point of the region is in the set, or in a hole incident to it. -/
theorem region_cases {D : Set (Hole d)} {B : Set (PDE.Vec d)} {u : PDE.Vec d}
    (hu : u ∈ region D B) : u ∈ B ∨
      ∃ E ∈ D, (eBall E.rootCenter (1.85 * E.rootRadius) ∩ B).Nonempty ∧ u ∈ E.carrier := by
  rcases hu with hu | hu
  · exact Or.inl hu
  · obtain ⟨E, hE, hu⟩ := mem_iUnion₂.mp hu
    obtain ⟨hne, hu⟩ := mem_iUnion.mp hu
    exact Or.inr ⟨E, hE, hne, hu⟩

/-- If the regions of `B₁` and of the ball `B_s(a)` meet, then every point of the ball is within
`2 s + 3.7 ρ` of `B₁`. -/
theorem region_reach {D : Set (Hole d)} {B₁ : Set (PDE.Vec d)} {a : PDE.Vec d} {s ρ : ℝ}
    (hdisj : ∀ D₁ ∈ D, ∀ D₂ ∈ D, (D₁.carrier ∩ D₂.carrier).Nonempty → D₁ = D₂)
    (hsub : ∀ E ∈ D, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad : ∀ E ∈ D, E.rootRadius ≤ ρ) (hρ : 0 ≤ ρ)
    (hmeet : (region D B₁ ∩ region D (eBall a s)).Nonempty) {x : PDE.Vec d}
    (hx : x ∈ eBall a s) :
    ∃ y ∈ B₁, PDE.vecEuclideanNorm (x - y) ≤ 2 * s + 3.7 * ρ := by
  have hx' : PDE.vecEuclideanNorm (x - a) < s := hx
  have hball : ∀ w ∈ eBall a s, PDE.vecEuclideanNorm (x - w) ≤ 2 * s := fun w hw => by
    have hw' : PDE.vecEuclideanNorm (w - a) < s := hw
    have h := euclidean_dist_triangle x a w
    rw [PDE.vecEuclideanNorm_sub_comm a w] at h
    linarith only [h, hx', hw']
  have h37 : 0 ≤ 3.7 * ρ := by positivity
  obtain ⟨u, hu₁, hu₂⟩ := hmeet
  rcases region_cases hu₁ with h₁ | ⟨E₁, hE₁, ⟨v, hvE, hvB⟩, huE₁⟩ <;>
    rcases region_cases hu₂ with h₂ | ⟨E₂, hE₂, ⟨w, hwE, hwB⟩, huE₂⟩
  · exact ⟨u, h₁, (hball u h₂).trans (by linarith only [h37])⟩
  · refine ⟨u, h₁, ?_⟩
    have h := euclidean_dist_triangle x w u
    linarith only [h, hball w hwB, screen_diam (hrad E₂ hE₂) hwE (hsub E₂ hE₂ huE₂)]
  · refine ⟨v, hvB, ?_⟩
    have h := euclidean_dist_triangle x u v
    linarith only [h, hball u h₂, screen_diam (hrad E₁ hE₁) (hsub E₁ hE₁ huE₁) hvE]
  · obtain rfl := hdisj E₁ hE₁ E₂ hE₂ ⟨u, huE₁, huE₂⟩
    refine ⟨v, hvB, ?_⟩
    have h := euclidean_dist_triangle x w v
    linarith only [h, hball w hwB, screen_diam (hrad E₁ hE₁) hwE hvE]

/-- A point of the region of a ball `B_s(a)` is within `s + 3.7 ρ` of the center. -/
theorem region_ball_reach {D : Set (Hole d)} {a : PDE.Vec d} {s ρ : ℝ}
    (hsub : ∀ E ∈ D, E.carrier ⊆ eBall E.rootCenter (1.85 * E.rootRadius))
    (hrad : ∀ E ∈ D, E.rootRadius ≤ ρ) (hρ : 0 ≤ ρ)
    {x : PDE.Vec d} (hx : x ∈ region D (eBall a s)) :
    PDE.vecEuclideanNorm (x - a) < s + 3.7 * ρ := by
  have h37 : 0 ≤ 3.7 * ρ := by positivity
  rcases region_cases hx with h | ⟨E, hE, ⟨w, hwE, hwB⟩, hxE⟩
  · have h' : PDE.vecEuclideanNorm (x - a) < s := h
    linarith only [h', h37]
  · have h1 := screen_diam (hrad E hE) (hsub E hE hxE) hwE
    have h2 : PDE.vecEuclideanNorm (w - a) < s := hwB
    have h3 := euclidean_dist_triangle x w a
    linarith only [h1, h2, h3]

end IsotropicDrift.Construction

end
