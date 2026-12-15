/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.ComponentGeometry
import IsotropicDrift.Foundations.SweepCore.DisjointLp

/-!
# The swept norm on the observation ball

The component estimates and the vanishing of the original current
in inactive removed balls yield the bound on (widetilde J) at
Section 8. The input norm is taken on the entire larger domain
with its removed set deleted.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ}

private theorem vecLpNorm_off_removed {p : ℝ≥0∞} {A S : Set (Vec d)}
    (hS : MeasurableSet S) {F G : Vec d → Vec d}
    (hae : F =ᵐ[volume.restrict A] Sᶜ.indicator G) :
    vecLpNorm p A F = vecLpNorm p (A \ S) G := by
  unfold vecLpNorm
  rw [eLpNorm_congr_ae (hae.mono (fun _ h => congrArg vecEuclideanNorm h))]
  have h : (fun x => vecEuclideanNorm (Sᶜ.indicator G x)) =
      Sᶜ.indicator (fun x => vecEuclideanNorm (G x)) := by
    funext x
    by_cases hx : x ∈ Sᶜ
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  rw [h, eLpNorm_indicator_eq_eLpNorm_restrict hS.compl, Measure.restrict_restrict hS.compl,
    inter_comm, ← Set.sdiff_eq]

/-- Adding the component bounds and the unchanged exterior piece
gives the raw norm estimate in Section 8. -/
theorem swept_norm_on_observation {p K : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ∞) (hK : 1 ≤ K)
    {B V W S : Set (Vec d)} (hB : MeasurableSet B) (hS : MeasurableSet S)
    (hW : IsOpen W) (hBV : B ⊆ V) (hWV : W ⊆ V)
    {J F : Vec d → Vec d} (hJ : AEMeasurable J (volume.restrict V))
    (hF : AEMeasurable F (volume.restrict V))
    (hOff : ∀ᵐ y ∂volume, y ∉ W → F y = J y)
    (hZero : ∀ᵐ y ∂volume, y ∈ B → y ∈ S → y ∉ W → J y = 0)
    (hComp : ∀ x ∈ W, vecLpNorm p (connectedComponentIn W x) F ≤
      K * vecLpNorm p (connectedComponentIn W x \ S) J) :
    vecLpNorm p B F ≤ K * vecLpNorm p (V \ S) J := by
  let I := ↥(components W)
  obtain ⟨hI, hOpen, hDis, hUnion⟩ := sweep_components_cover hW
  let : Countable I := hI
  let D : Option I → Set (Vec d) := fun i => i.elim (B \ W) Subtype.val
  have hDm (i : Option I) : MeasurableSet (D i) := by
    cases i with
    | none => exact hB.diff hW.measurableSet
    | some i => exact (hOpen i).measurableSet
  have hDi (i : I) : (i : Set (Vec d)) ⊆ W := fun y hy =>
    hUnion ▸ (mem_iUnion.mpr ⟨i, hy⟩)
  have hDdis : Pairwise (Disjoint on D) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        exact Set.disjoint_left.mpr fun x h₁ h₂ => h₁.2 (hDi j h₂)
    | some i =>
      cases j with
      | none =>
        exact Set.disjoint_left.mpr fun x h₁ h₂ => h₂.2 (hDi i h₁)
      | some j => exact hDis (fun h => hij (congrArg Option.some h))
  have hCover : B ⊆ ⋃ i, D i := by
    intro y hy
    by_cases h : y ∈ W
    · rw [← hUnion] at h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some i, hi⟩
    · exact mem_iUnion.mpr ⟨none, hy, h⟩
  have hDom : (⋃ i, D i) ⊆ V := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    cases i with
    | none => exact hBV hi.1
    | some i => exact hWV (hDi i hi)
  have hDom' : (⋃ i, D i \ S) ⊆ V \ S := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact ⟨hDom (mem_iUnion.mpr ⟨i, hi.1⟩), hi.2⟩
  have hLoc (i : Option I) : vecLpNorm p (D i) F ≤ K * vecLpNorm p (D i \ S) J := by
    cases i with
    | none =>
      have hEq : F =ᵐ[volume.restrict (B \ W)] Sᶜ.indicator J := by
        filter_upwards [ae_restrict_of_ae hOff, ae_restrict_of_ae hZero,
          ae_restrict_mem (hB.diff hW.measurableSet)] with y h₁ h₂ hy
        by_cases hs : y ∈ S
        · rw [indicator_of_notMem (show y ∉ Sᶜ from not_not_intro hs), h₁ hy.2, h₂ hy.1 hs hy.2]
        · rw [indicator_of_mem (show y ∈ Sᶜ from hs), h₁ hy.2]
      change vecLpNorm p (B \ W) F ≤ K * vecLpNorm p ((B \ W) \ S) J
      rw [vecLpNorm_off_removed hS hEq]
      exact le_mul_of_one_le_left' hK
    | some i =>
      obtain ⟨x, hx, he⟩ := i.property
      change vecLpNorm p (i : Set (Vec d)) F ≤ K * vecLpNorm p ((i : Set (Vec d)) \ S) J
      rw [← he]
      exact hComp x hx
  refine (vecLpNorm_mono_domain hCover F).trans
    ((vecLpNorm_iUnion_le hp hpt hDm (fun i => (hDm i).diff hS) hDdis
      (fun i j hij => (hDdis hij).mono sdiff_subset sdiff_subset)
      (hJ.mono_measure (Measure.restrict_mono_set _ (hDom'.trans sdiff_subset)))
      (hF.mono_measure (Measure.restrict_mono_set _ hDom)) hLoc).trans
        (mul_le_mul_right (vecLpNorm_mono_domain hDom' J) _))

end IsotropicDrift.Foundations.SweepCore
