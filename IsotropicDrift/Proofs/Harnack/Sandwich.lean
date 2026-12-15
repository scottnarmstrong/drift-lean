/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# A fixed obstacle between the two Harnack exteriors

The nominal list in Section 9 keeps exactly the labels whose
`2.10`-balls meet the equation ball. The obstacle is built in physical coordinates.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The retained labels of the fixed obstacle in Step 1(a). -/
@[expose] def harnackObstacleBalls (H : Set (Label d)) (s : ℝ) : Set (Label d) :=
  retainedLabels 2.05 (nominalList
    {β ∈ H | (eBall β.center (2.10 * β.radius) ∩ eBall 0 (2 * s)).Nonempty})

private theorem obstacleSet_retainedLabels (t : ℝ) (L : Set (LBall d)) :
    obstacleSet (retainedLabels t L) = closure (fixedObstacle t L) := by
  apply congrArg closure
  ext x
  change x ∈ (⋃ β ∈ LBall.toLabel '' obstacleBalls t L, eBall β.center β.radius) ↔
    x ∈ ⋃ B ∈ obstacleBalls t L, B.ball
  constructor
  · rintro hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨B, hB, hx⟩
  · rintro hx
    obtain ⟨B, hB, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨B.toLabel, mem_image_of_mem _ hB, hx⟩

private theorem listUnion_nominal (q : ℝ) (H : Set (Label d)) :
    listUnion q (nominalList H) = ballUnion q H := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨β, hβ, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨β, hβ, hx⟩
  · intro hx
    obtain ⟨β, hβ, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨⟨β, β.center, β.radius⟩, mem_image_of_mem _ hβ, hx⟩

/-- The fixed obstacle of Step 1(a) satisfies the defining obstacle condition
and gives the inclusions at Section 9. -/
theorem harnack_obstacle_sandwich (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (X : ExtraConstants d) (η Λ : ℝ)
      (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ s : ℝ,
      let U := eBall (0 : Vec d) (2 * s)
      let Bs := harnackObstacleBalls H s
      IsFixedObstacleBalls (⟨K, X, α, S, η, Λ⟩ : ConstructionParams d) n Bs ∧
        U ∩ (closure (ballUnion 2.10 H))ᶜ ⊆ U ∩ (obstacleSet Bs)ᶜ ∧
        U ∩ (obstacleSet Bs)ᶜ ⊆ U ∩ (closure (ballUnion 1.60 H))ᶜ := by
  have hγ : ForHierarchyScales d
      (fun _ _ (S : ScaleParameters _ _) => Real.sqrt (gHole S) ≤ 1 / 1000) := by
    apply forHierarchyScales_fixed_geometry
    intro _ _ _ _ _ hg hgs
    apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    rw [Real.sq_sqrt hg.le]
    exact (small_gHole hg hgs).trans (by norm_num)
  apply ((fixed_sandwich hd).and hγ).mono
  intro _ _ S ⟨hsand, hsqrt⟩ X η Λ n H hH s
  let U := eBall (0 : Vec d) (2 * s)
  let J := {β ∈ H | (eBall β.center (2.10 * β.radius) ∩ U).Nonempty}
  let L := nominalList J
  let Bs := harnackObstacleBalls H s
  change IsFixedObstacleBalls _ n Bs ∧ _ ⊆ U ∩ (obstacleSet Bs)ᶜ ∧
    U ∩ (obstacleSet Bs)ᶜ ⊆ _
  have hL : IsRescaledList H 1 L := by
    have hJ : IsHierarchy n J :=
      ⟨fun β hβ => hH.1.1 β hβ.1, fun W hW =>
        (hH.1.2 W hW).subset fun _ hβ => ⟨hβ.1.1, hβ.2⟩⟩
    obtain ⟨hinj, hr⟩ := nominalList_isRescaledList hJ
    refine ⟨hinj, fun c hc => ?_⟩
    obtain ⟨hcJ, hcr⟩ := hr c hc
    exact ⟨hcJ.1, hcr⟩
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  have hBs : Bs = retainedLabels 2.05 L := rfl
  have hOb : obstacleSet Bs = closure (fixedObstacle 2.05 L) := by
    rw [hBs, obstacleSet_retainedLabels]
  obtain ⟨hinner, houter⟩ := hsand n H hH 1 le_rfl hA L hL 2.05 (by norm_num) (by norm_num)
  refine ⟨⟨H, hH, 1, 2.05, L, hA, le_rfl, hL, by norm_num, by norm_num, hBs⟩, ?_, ?_⟩
  · have hθ : (1 + 10 * Real.sqrt (gHole S)) * 2.05 ≤ (2.10 : ℝ) := by
      linarith only [hsqrt]
    have hsub : fixedObstacle 2.05 L ⊆ ballUnion 2.10 H := by
      intro x hx
      have hxb := houter hx
      rw [show L = nominalList J from rfl, listUnion_nominal] at hxb
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxb
      exact mem_iUnion₂.mpr ⟨β, hβ.1, (show vecEuclideanNorm (x - β.center) < _ from hxβ).trans_le
        (mul_le_mul_of_nonneg_right hθ (hH.1.1 β hβ.1).1.le)⟩
    intro x hx
    exact ⟨hx.1, fun hxK => hx.2 (closure_mono hsub (hOb ▸ hxK))⟩
  · have hsub : U ∩ ballUnion 1.60 H ⊆ fixedObstacle 2.05 L := by
      rintro x ⟨hxU, hx⟩
      obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
      have hr := (hH.1.1 β hβ).1.le
      have hmem (t : ℝ) (ht : 1.60 ≤ t) : x ∈ eBall β.center (t * β.radius) :=
        (show vecEuclideanNorm (x - β.center) < _ from hxβ).trans_le (mul_le_mul_of_nonneg_right ht hr)
      apply hinner
      rw [show L = nominalList J from rfl, listUnion_nominal]
      exact mem_iUnion₂.mpr ⟨β, ⟨hβ, x, hmem 2.10 (by norm_num), hxU⟩, hmem 2.05 (by norm_num)⟩
    have ho : IsOpen U := isOpen_lt
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    intro x hx
    refine ⟨hx.1, fun h => hx.2 ?_⟩
    rw [hOb]
    exact closure_mono hsub (ho.inter_closure ⟨hx.1, h⟩)

end IsotropicDrift.Construction

end
