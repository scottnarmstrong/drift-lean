/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.HierarchyCutoff
import PDEFoundation.Geometry.ConvexDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling balls and components for the scalar fills

Same-generation sampling balls are disjoint. A cutoff of a later ball is
constant on an earlier ball in its component, and is zero on earlier
balls outside that component.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem norm_sub_le_via (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact vecEuclideanNorm_add_le _ _

private theorem eBall_mono_radius (z : Vec d) {r R : ℝ} (h : r ≤ R) :
    eBall z r ⊆ eBall z R := fun x hx => by
  change vecEuclideanNorm (x - z) < r at hx
  exact hx.trans_le h

private theorem center_mem_eBall {z : Vec d} {r : ℝ} (h : 0 < r) : z ∈ eBall z r := by
  change vecEuclideanNorm (z - z) < r
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact h

private theorem eBall_isPreconnected (z : Vec d) {r : ℝ} (h : 0 < r) :
    IsPreconnected (eBall z r) := by
  have he : eBall z r = euclideanBall z r := by
    ext x
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt h).symm
  rw [he]
  exact (isOpenBoundedConvexDomain_euclideanBall z h).convex.isPreconnected

/-- The sampling balls of distinct labels of the same generation are
disjoint by admissible separation. -/
theorem fillSamplingBalls_disjoint {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H)
    {p : ℝ} (hsep : p * cRad d ≤ K.rSep)
    {β γ : Label d} (hβ : β ∈ H) (hγ : γ ∈ H) (hne : β ≠ γ)
    (hgen : β.generation = γ.generation) :
    Disjoint (eBall β.center (p * (cRad d * β.radius)))
      (eBall γ.center (p * (cRad d * γ.radius))) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change vecEuclideanNorm (x - β.center) < p * (cRad d * β.radius) at hx
  change vecEuclideanNorm (x - γ.center) < p * (cRad d * γ.radius) at hy
  have h := norm_sub_le_via β.center x γ.center
  rw [vecEuclideanNorm_sub_comm β.center x] at h
  have hdist := hH.2.1 β hβ γ hγ hne hgen
  have hrad := add_nonneg (hH.1.1 _ hβ).1.le (hH.1.1 _ hγ).1.le
  have hs := mul_le_mul_of_nonneg_right hsep hrad
  have he : (p * cRad d) * (β.radius + γ.radius) =
      p * (cRad d * β.radius) + p * (cRad d * γ.radius) := by ring
  linarith only [h, hx, hy, hdist, hs, he]

private theorem fillBall_subset_component
    {I : Set (Label d)} {p : ℝ} {β : Label d} (hβ : β ∈ I)
    (hp : 0 < p * (cRad d * β.radius)) :
    eBall β.center (p * (cRad d * β.radius)) ⊆
      connectedComponentIn (fillBalls I p) β.center := by
  exact (eBall_isPreconnected β.center hp).subset_connectedComponentIn
    (center_mem_eBall hp) (fun _ hx => mem_iUnion₂.mpr ⟨β, hβ, hx⟩)

/-- Quotient cutoff constancy on an earlier ball holds even when the
earlier label is in a different component of the sampling union. -/
theorem fillCutoff_constant_on_earlier
    {I : Set (Label d)} {p₂ p₃ p₄ : ℝ} (hp₂₄ : p₂ ≤ p₄) (hp₃₄ : p₃ ≤ p₄) (hp₄ : 0 < p₄)
    {β γ : Label d} (hβ : β ∈ I) (hγ : γ ∈ I) (hgen : β.generation < γ.generation)
    (haβ : 0 < cRad d * β.radius) (haγ : 0 < cRad d * γ.radius)
    {ξ : Vec d → ℝ} (hzero : ∀ x ∉ eBall γ.center (p₂ * (cRad d * γ.radius)), ξ x = 0)
    (hfree : ∀ b ∈ fillEarlierLabels I p₄ γ,
      ∀ x ∈ closedEBall b.center (p₃ * (cRad d * b.radius)),
        ∀ y ∈ closedEBall b.center (p₃ * (cRad d * b.radius)), ξ x = ξ y) :
    ∃ c : ℝ, ∀ x ∈ eBall β.center (p₃ * (cRad d * β.radius)), ξ x = c := by
  by_cases hhere : β.center ∈ connectedComponentIn (fillBalls I p₄) γ.center
  · by_cases hpos : 0 < p₃ * (cRad d * β.radius)
    · refine ⟨ξ β.center, fun x hx => ?_⟩
      have hcenter : vecEuclideanNorm (β.center - β.center) ≤ p₃ * (cRad d * β.radius) :=
        (show vecEuclideanNorm (β.center - β.center) < p₃ * (cRad d * β.radius) from
          center_mem_eBall hpos).le
      exact hfree β ⟨hβ, hgen, hhere⟩ x
        (show vecEuclideanNorm (x - β.center) < p₃ * (cRad d * β.radius) from hx).le
        β.center hcenter
    · exact ⟨0, fun x hx => False.elim (hpos ((vecEuclideanNorm_nonneg _).trans_lt hx))⟩
  · refine ⟨0, fun x hx => hzero x fun hy => ?_⟩
    have hx₀ := eBall_mono_radius β.center (mul_le_mul_of_nonneg_right hp₃₄ haβ.le) hx
    have hx₁ := eBall_mono_radius γ.center (mul_le_mul_of_nonneg_right hp₂₄ haγ.le) hy
    have hcompβ := fillBall_subset_component hβ (mul_pos hp₄ haβ) hx₀
    have hcompγ := fillBall_subset_component hγ (mul_pos hp₄ haγ) hx₁
    have hcenter : β.center ∈ connectedComponentIn (fillBalls I p₄) β.center :=
      mem_connectedComponentIn (mem_iUnion₂.mpr ⟨β, hβ, center_mem_eBall (mul_pos hp₄ haβ)⟩)
    apply hhere
    rw [connectedComponentIn_eq hcompγ, ← connectedComponentIn_eq hcompβ]
    exact hcenter

end IsotropicDrift.Construction

end
