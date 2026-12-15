/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.HierarchyCutoff
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import PDEFoundation.Geometry.EuclideanBall.Basic

/-!
# Restricting fill labels to one component

A sampling component stays entirely inside its larger component.
Removing all labels in the other components leaves its quotient
cutoff and its sampling region unchanged.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem fillBall_center {β : Label d} {c : ℝ} (hc : 0 < c * (cRad d * β.radius)) :
    β.center ∈ eBall β.center (c * (cRad d * β.radius)) := by
  change vecEuclideanNorm (β.center - β.center) < _
  rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  exact hc

private theorem fillBall_preconnected {β : Label d} {c : ℝ}
    (hc : 0 < c * (cRad d * β.radius)) :
    IsPreconnected (eBall β.center (c * (cRad d * β.radius))) := by
  have he : eBall β.center (c * (cRad d * β.radius)) =
      euclideanBall β.center (c * (cRad d * β.radius)) := by
    ext x
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hc).symm
  rw [he]
  exact (convex_euclideanBall _ _).isPreconnected

/-- A ball meeting a component of the union at the same radius factor
is contained in that component. -/
theorem fillBall_subset_component_of_mem {I : Set (Label d)} {c : ℝ}
    {β : Label d} (hβ : β ∈ I) (hc : 0 < c * (cRad d * β.radius))
    {x y : Vec d} (hy : y ∈ connectedComponentIn (fillBalls I c) x)
    (hyβ : y ∈ eBall β.center (c * (cRad d * β.radius))) :
    eBall β.center (c * (cRad d * β.radius)) ⊆ connectedComponentIn (fillBalls I c) x := by
  rw [connectedComponentIn_eq hy]
  exact (fillBall_preconnected hc).subset_connectedComponentIn hyβ
    (fun z hz => mem_iUnion₂.mpr ⟨β, hβ, hz⟩)

/-- Inside one component of the outer union, the smaller sampling
component at a retained label is unchanged by discarding other labels. -/
theorem fillSamplingComponent_restrict
    {I : Set (Label d)} {p c : ℝ} (hp : 0 < p) (hpc : p ≤ c)
    (hr : ∀ γ ∈ I, 0 < cRad d * γ.radius)
    {x : Vec d} {β : Label d}
    (hβ : β ∈ labelsInside I c (connectedComponentIn (fillBalls I c) x)) :
    let C := connectedComponentIn (fillBalls I c) x
    let J := labelsInside I c C
    connectedComponentIn (fillBalls J p) β.center =
      connectedComponentIn (fillBalls I p) β.center := by
  intro C J
  have hJI : J ⊆ I := fun _ h => h.1
  have hβc : β.center ∈ C := hβ.2 (fillBall_center (mul_pos (hp.trans_le hpc) (hr β hβ.1)))
  have hmono (γ : Label d) (hγ : γ ∈ I) : eBall γ.center (p * (cRad d * γ.radius)) ⊆
      eBall γ.center (c * (cRad d * γ.radius)) := by
    intro y hy
    exact (show vecEuclideanNorm (y - γ.center) < p * (cRad d * γ.radius) from hy).trans_le
      (mul_le_mul_of_nonneg_right hpc (hr γ hγ).le)
  have hIpIc : fillBalls I p ⊆ fillBalls I c := by
    intro y hy
    obtain ⟨γ, hγ, hyγ⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨γ, hγ, hmono γ hγ hyγ⟩
  apply Subset.antisymm
  · apply connectedComponentIn_mono
    exact fun y hy => by
      obtain ⟨γ, hγ, hxy⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨γ, hJI hγ, hxy⟩
  · have hComp : connectedComponentIn (fillBalls I p) β.center ⊆ C := by
      change _ ⊆ connectedComponentIn (fillBalls I c) x
      rw [connectedComponentIn_eq hβc]
      exact connectedComponentIn_mono β.center hIpIc
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
    · exact mem_connectedComponentIn (mem_iUnion₂.mpr ⟨β, hβ.1, fillBall_center (mul_pos hp (hr β hβ.1))⟩)
    · intro y hy
      obtain ⟨γ, hγ, hyγ⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
      have hkeep : γ ∈ J := ⟨hγ, fillBall_subset_component_of_mem hγ
        (mul_pos (hp.trans_le hpc) (hr γ hγ)) (hComp hy) (hmono γ hγ hyγ)⟩
      exact mem_iUnion₂.mpr ⟨γ, hkeep, hyγ⟩

/-- Quotient cutoffs at retained labels are unchanged by restricting the
list to one larger component. -/
theorem hierarchyFillCutoff_restrict_component
    {I : Set (Label d)} {p₁ p₂ p₃ p₄ c : ℝ} (hp : 0 < p₄) (hpc : p₄ ≤ c)
    (hr : ∀ γ ∈ I, 0 < cRad d * γ.radius)
    {x : Vec d} {β : Label d}
    (hβ : β ∈ labelsInside I c (connectedComponentIn (fillBalls I c) x)) :
    let C := connectedComponentIn (fillBalls I c) x
    let J := labelsInside I c C
    hierarchyFillCutoff J p₁ p₂ p₃ p₄ β = hierarchyFillCutoff I p₁ p₂ p₃ p₄ β := by
  intro C J
  have hc := fillSamplingComponent_restrict hp hpc hr hβ
  have hKeep : connectedComponentIn (fillBalls I p₄) β.center ⊆ C := by
    rw [← hc]
    intro y hy
    obtain ⟨γ, hγ, hyγ⟩ := mem_iUnion₂.mp (connectedComponentIn_subset _ _ hy)
    exact hγ.2 ((show vecEuclideanNorm (y - γ.center) < p₄ * (cRad d * γ.radius) from hyγ).trans_le
      (mul_le_mul_of_nonneg_right hpc (hr γ hγ.1).le))
  have hLabels : fillEarlierLabels J p₄ β = fillEarlierLabels I p₄ β := by
    ext γ
    change (γ ∈ J ∧ γ.generation < β.generation ∧
      γ.center ∈ connectedComponentIn (fillBalls J p₄) β.center) ↔ _
    rw [hc]
    constructor
    · exact fun ⟨hγ, hj, hz⟩ => ⟨hγ.1, hj, hz⟩
    · rintro ⟨hγ, hj, hz⟩
      have hCenter := fillBall_center (β := γ) (mul_pos (hp.trans_le hpc) (hr γ hγ))
      exact ⟨⟨hγ, fillBall_subset_component_of_mem hγ
        (mul_pos (hp.trans_le hpc) (hr γ hγ)) (hKeep hz) hCenter⟩, hj, hz⟩
  unfold hierarchyFillCutoff fillFreeBalls
  rw [hLabels]

end IsotropicDrift.Construction

end
