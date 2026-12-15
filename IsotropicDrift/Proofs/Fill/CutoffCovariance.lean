/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillIsometry
public import IsotropicDrift.Proofs.Fill.HierarchyCutoff
import IsotropicDrift.Proofs.Fill.QuotientCovariance
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Covariance of the sampling geometry and cutoffs

Transporting labels moves their centers, preserves all marks, and
transports exactly the earlier balls collapsed by the quotient ramp.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

private theorem fill_image_eq_of_membership (e : Vec d ≃ₜ Vec d)
    {A B : Set (Vec d)} (h : ∀ x, e x ∈ B ↔ x ∈ A) : e '' A = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).mpr hy
  · intro hx
    refine ⟨e.symm x, (h (e.symm x)).mp ?_, e.apply_symm_apply x⟩
    rwa [Homeomorph.apply_symm_apply]

/-- Images of open sampling balls. -/
theorem fillAction_eBall (x : Vec d) (r : ℝ) :
    fillAction hO z '' eBall x r = eBall (fillAction hO z x) r := by
  apply fill_image_eq_of_membership
  intro y
  change vecEuclideanNorm (fillAction hO z y - fillAction hO z x) < r ↔ vecEuclideanNorm (y - x) < r
  rw [fillAction_distance]

/-- Images of the closed balls used in the cut decision. -/
theorem fillAction_closedEBall (x : Vec d) (r : ℝ) :
    fillAction hO z '' closedEBall x r = closedEBall (fillAction hO z x) r := by
  apply fill_image_eq_of_membership
  intro y
  change vecEuclideanNorm (fillAction hO z y - fillAction hO z x) ≤ r ↔ vecEuclideanNorm (y - x) ≤ r
  rw [fillAction_distance]

/-- Images of the sampling annuli. -/
theorem fillAction_eAnnulus (x : Vec d) (a b : ℝ) :
    fillAction hO z '' eAnnulus x a b = eAnnulus (fillAction hO z x) a b := by
  apply fill_image_eq_of_membership
  intro y
  change (a < vecEuclideanNorm (fillAction hO z y - fillAction hO z x) ∧
    vecEuclideanNorm (fillAction hO z y - fillAction hO z x) < b) ↔ _
  rw [fillAction_distance]
  rfl

/-- The union of the moved sampling balls is the image of the union. -/
theorem fillAction_fillBalls (I : Set (Label d)) (r : ℝ) :
    fillAction hO z '' fillBalls I r = fillBalls (Label.act O z '' I) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨β, hβ, hy⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨Label.act O z β, mem_image_of_mem _ hβ, ?_⟩
    have h := mem_image_of_mem (fillAction hO z) hy
    rw [fillAction_eBall] at h
    rwa [fillAction_apply] at h
  · intro hx
    obtain ⟨γ, ⟨β, hβ, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    have hx' : x ∈ eBall (fillAction hO z β.center) (r * (cRad d * β.radius)) := by
      rw [fillAction_apply]
      exact hx
    rw [← fillAction_eBall] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact mem_image_of_mem _ (mem_iUnion₂.mpr ⟨β, hβ, hy⟩)

private theorem fillAction_connectedComponentIn (S : Set (Vec d)) (x : Vec d) :
    fillAction hO z '' connectedComponentIn S x =
      connectedComponentIn (fillAction hO z '' S) (fillAction hO z x) := by
  by_cases hx : x ∈ S
  · exact (fillAction hO z).image_connectedComponentIn hx
  · have hn : fillAction hO z x ∉ fillAction hO z '' S := by
      rintro ⟨u, hu, he⟩
      exact hx ((fillAction hO z).injective he ▸ hu)
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hn, image_empty]

private theorem fillAction_earlier (hO : Homogenization.IsSignedPermutationMatrix O) (I : Set (Label d)) (r : ℝ) (β : Label d) :
    Label.act O z '' fillEarlierLabels I r β =
      fillEarlierLabels (Label.act O z '' I) r (Label.act O z β) := by
  let e := fillAction hO z
  have he (γ : Label d) : (Label.act O z γ).center = e γ.center :=
    (fillAction_apply hO z γ.center).symm
  have hC : e '' connectedComponentIn (fillBalls I r) β.center =
      connectedComponentIn (fillBalls (Label.act O z '' I) r) (Label.act O z β).center := by
    rw [he β, ← fillAction_fillBalls hO z, fillAction_connectedComponentIn]
  ext γ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    change τ ∈ I ∧ τ.generation < β.generation ∧
      τ.center ∈ connectedComponentIn (fillBalls I r) β.center at hτ
    refine ⟨mem_image_of_mem _ hτ.1, hτ.2.1, ?_⟩
    rw [he τ, ← hC]
    exact mem_image_of_mem e hτ.2.2
  · rintro ⟨⟨τ, hτ, rfl⟩, hj, hx⟩
    refine mem_image_of_mem _ ⟨hτ, hj, ?_⟩
    rw [he τ, ← hC] at hx
    obtain ⟨u, hu, hm⟩ := hx
    exact e.injective hm ▸ hu

/-- The cutoff commutes with the spatial action at every point. -/
theorem hierarchyFillCutoff_act (I : Set (Label d)) (p₁ p₂ p₃ p₄ : ℝ)
    (β : Label d) (x : Vec d) :
    hierarchyFillCutoff (Label.act O z '' I) p₁ p₂ p₃ p₄ (Label.act O z β) (fillAction hO z x) =
      hierarchyFillCutoff I p₁ p₂ p₃ p₄ β x := by
  let e := fillAction hO z
  have he : fillFreeBalls (Label.act O z '' I) p₃ p₄ (Label.act O z β) =
      (fun b : Vec d × ℝ => (e b.1, b.2)) '' fillFreeBalls I p₃ p₄ β := by
    unfold fillFreeBalls
    rw [← fillAction_earlier z hO, image_image, image_image]
    congr 1
    funext γ
    exact Prod.ext (fillAction_apply hO z γ.center).symm rfl
  have hc : (Label.act O z β).center = e β.center := (fillAction_apply hO z β.center).symm
  have hr : (Label.act O z β).radius = β.radius := rfl
  simp only [hierarchyFillCutoff, he, hc, hr, fillCutoff]
  exact congrArg (Foundations.HarnackTools.ramp _ _)
    (fill_quotientDistBalls_map e (fillAction_distance hO z) _ _ _)

end IsotropicDrift.Construction

end
