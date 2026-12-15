/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Foundations.FacesCore.ReflectionData
import IsotropicDrift.Foundations.FacesCore.ReflectedSobolev
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The original and reflected obstacles for the cube estimate

The inclusion in the flattened cores (Section 8) and the
closed-set version of the reflection in the paper.
-/

public section

open Set PDE

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- The centered list with the radii of the admissible pair in p.faces. -/
@[expose] def faceObstacleList (I : Set (Label d)) (ρ : Label d → ℝ) : Set (LBall d) :=
  (fun β => (⟨β, β.center, ρ β⟩ : LBall d)) '' I

theorem isRescaledList_faceObstacleList {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H I : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hI : I ⊆ H) {ρ : Label d → ℝ}
    (hρ : ∀ β ∈ I, β.radius ≤ ρ β ∧ ρ β ≤ 2 * cRad d * β.radius) :
    IsRescaledList I (2 * cRad d) (faceObstacleList I ρ) := by
  constructor
  · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ he
    exact congrArg (fun γ : Label d => (⟨γ, γ.center, ρ γ⟩ : LBall d)) he
  · rintro _ ⟨β, hb, rfl⟩
    refine ⟨hb, (hρ _ hb).1, (hρ _ hb).2, ?_⟩
    change vecEuclideanNorm (β.center - β.center) ≤ _
    rw [sub_self, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]
    exact ((hH.1.1 _ (hI hb)).1.le.trans (hρ _ hb).1).trans (hρ _ hb).2

/-- The core balls are inside the cube by the detector hypothesis. -/
theorem faceCores_subset_cube {K : DimensionalConstants d} {I : Set (Label d)}
    {y : Vec d} {h : ℝ} (hr : ∀ β ∈ I, 0 < β.radius)
    (hdet : ∀ β ∈ I, eBall β.center (K.rSep * β.radius) ⊆ cube y h) :
    (⋃ β : I, eBall β.val.center (6 * (cRad d * β.val.radius))) ⊆ cube y h := by
  apply iUnion_subset
  intro β x hx
  apply hdet _ β.property
  have hc : 0 ≤ cRad d := by unfold cRad; positivity
  have hc' : 6 * cRad d ≤ K.rSep := by linarith only [K.rSep_ge, hc]
  change vecEuclideanNorm (x - β.val.center) < 6 * (cRad d * β.val.radius) at hx
  change vecEuclideanNorm (x - β.val.center) < K.rSep * β.val.radius
  rw [← mul_assoc] at hx
  exact hx.trans_le (mul_le_mul_of_nonneg_right hc' (hr _ β.property).le)

/-- The `p.fixed`(b) upper inclusion and the radius window put the closed
obstacle strictly inside the core balls, as in the paper. -/
theorem faceObstacle_subset_cores {I : Set (Label d)} [Fintype I] (hr : ∀ β ∈ I, 0 < β.radius)
    {ρ : Label d → ℝ} (hρ : ∀ β ∈ I, β.radius ≤ ρ β ∧ ρ β ≤ 2 * cRad d * β.radius)
    {g t : ℝ} (hg : g ≤ 1 / 10000) (ht : 0 ≤ t) (ht' : t ≤ 2.50)
    (hfixed : fixedObstacle t (faceObstacleList I ρ) ⊆
      listUnion ((1 + 10 * Real.sqrt g) * t) (faceObstacleList I ρ)) :
    closure (fixedObstacle t (faceObstacleList I ρ)) ⊆ ⋃ β : I, eBall β.val.center (6 * (cRad d * β.val.radius)) := by
  let R (β : I) := (11 / 2 : ℝ) * (cRad d * β.val.radius)
  let C := ⋃ β : I, closedEBall β.val.center (R β)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun β =>
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hs : Real.sqrt g ≤ 1 / 100 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    norm_num at hg ⊢
    exact hg
  have ht0 : 0 ≤ (1 + 10 * Real.sqrt g) * t := by positivity
  have ht1 : (1 + 10 * Real.sqrt g) * t ≤ (11 / 10 : ℝ) * 2.50 := by
    have hgs : (1 + 10 * Real.sqrt g) ≤ 11 / 10 := by linarith only [hs]
    exact mul_le_mul hgs ht' ht (by norm_num)
  have hc : 0 < cRad d := by unfold cRad; positivity
  have hp (β : I) : 0 < cRad d * β.val.radius := mul_pos hc (hr _ β.property)
  refine (closure_minimal (hfixed.trans ?_) hC).trans ?_
  · intro x hx
    obtain ⟨b, ⟨β, hb, rfl⟩, hxb⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion.mpr ⟨⟨β, hb⟩, ?_⟩
    change vecEuclideanNorm (x - β.center) ≤ R ⟨β, hb⟩
    change vecEuclideanNorm (x - β.center) < ((1 + 10 * Real.sqrt g) * t) * ρ β at hxb
    refine hxb.le.trans ?_
    calc
      _ ≤ ((11 / 10 : ℝ) * 2.50) * (2 * cRad d * β.radius) :=
        mul_le_mul ht1 (hρ _ hb).2 ((hr _ hb).le.trans (hρ _ hb).1) (by norm_num)
      _ = R ⟨β, hb⟩ := by dsimp [R]; ring
  · intro x hx
    obtain ⟨β, hxb⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨β, ?_⟩
    change vecEuclideanNorm (x - β.val.center) ≤ R β at hxb
    change vecEuclideanNorm (x - β.val.center) < 6 * (cRad d * β.val.radius)
    exact hxb.trans_lt (by dsimp only [R]; linarith only [hp β])

/-- Taking closures commutes with the reflection of the obstacle in `l.closure`. -/
theorem closure_faceReflectedSet (y : Vec d) (h : ℝ) (K : Set (Vec d)) :
    closure (faceReflectedSet y h K) = faceReflectedSet y h (closure K) := by
  rw [faceReflectedSet, faceReflectedSet, closure_iUnion_of_finite]
  congr 1
  funext ε
  let e : Vec d ≃ₜ Vec d :=
    { toEquiv := (reflectPoint_involutive y h ε).toPerm _
      continuous_toFun := (reflectPoint_contDiff y h ε).continuous
      continuous_invFun := (reflectPoint_contDiff y h ε).continuous }
  exact e.isClosedMap.closure_image_eq_of_continuous e.continuous _

end IsotropicDrift.Foundations.FacesCore
