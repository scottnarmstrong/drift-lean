/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPrimitiveUnion
import IsotropicDrift.Foundations.Bogovskii.AnnularL2Inverse
import IsotropicDrift.Foundations.Bogovskii.ConnectedCover

/-!
# A scalar segment primitive on a complete round annulus

Section 7 of an earlier version.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Sector primitives glue on any nondegenerate round annulus. -/
theorem nonempty_localSegmentPrimitive_roundAnnulus {d : ℕ} (hd : 1 < d) (c : Vec d)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    Nonempty (LocalSegmentPrimitive (roundAnnulus c r R) (roundAnnulus c r R)) := by
  let Ω := roundAnnulus c r R
  let V := euclideanBall c R
  have hd₀ : 0 < d := by omega
  have hR := hr.trans_lt hrR
  have hV := isOpenBoundedConvexDomain_euclideanBall c hR
  have hΩ := (isOpen_roundAnnulus c r R).measurableSet
  have hΩV : Ω ⊆ V := fun _ hx => (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr hx.2
  have hD : 0 < 2 * R := by positivity
  have hVD := hasEuclideanDiameterLE_euclideanBall c hR
  obtain ⟨m, δ, α, s, hδ, hcover, hpatch⟩ := exists_starShaped_annularSector_cover c hr hrR
  let cap (n : {n : Vec d // vecEuclideanNorm n = 1}) := annularSector c r R n.1 α
  have hδ' : 0 < δ / 2 := by positivity
  have hhalf (a : Vec d) : euclideanClosedBall a (δ / 2) ⊆ euclideanBall a δ := by
    intro x hx
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hδ).mpr
      (((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hδ'.le).mp hx).trans_lt (by linarith))
  have hcov : Ω = ⋃ n ∈ s, cap n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn, hxn⟩ := hcover x hx
      exact mem_iUnion₂.mpr ⟨n, hn, hxn⟩
    · intro hx
      obtain ⟨n, _, hxn⟩ := mem_iUnion₂.mp hx
      exact hxn.1
  have h :=
    of_finset_openCover_of_isConnected (isPathConnected_roundAnnulus hd c hr hrR).isConnected
      s cap (fun n _ => isOpen_annularSector c r R n.1 α)
      (fun n hn => (euclideanBall_nonempty (c + m • n.1) hδ).mono (hpatch n hn).1)
      hcov (fun U => U ⊆ Ω ∧ Nonempty (LocalSegmentPrimitive Ω U)) ?_ ?_
  exact h.2
  · intro n hn
    let a := c + m • n.1
    let A := euclideanBall a (δ / 2)
    let B := euclideanClosedBall a (δ / 2)
    have hBcap : B ⊆ cap n := (hhalf a).trans (hpatch n hn).1
    refine ⟨fun _ hx => hx.1, ⟨localSegmentPrimitive_starShaped hd₀
      (isOpen_annularSector c r R n.1 α) (fun _ hx => hx.1) hΩV
      (isOpen_euclideanBall a (δ / 2)).measurableSet (isCompact_euclideanClosedBall a hδ'.le)
      (euclideanBall_subset_euclideanClosedBall a (δ / 2)) hBcap
      (volume_euclideanBall_pos a hδ').ne' hV hVD hD ?_⟩⟩
    intro x hx y hy
    rw [segment_symm]
    exact (hpatch n hn).2 x hx y (hhalf a hy)
  · intro A B hA hB hAB h₁ h₂
    have hEt : volume (A ∩ B) ≠ ⊤ := ne_top_of_le_ne_top (volume_euclideanBall_ne_top c hR.le)
      (measure_mono (inter_subset_left.trans (h₁.1.trans hΩV)))
    exact ⟨union_subset h₁.1 h₂.1, ⟨h₁.2.some.union hd₀ hΩ hA.measurableSet hB.measurableSet
      h₁.1 h₂.1 hΩV hV hD hVD ((hA.inter hB).measure_pos volume hAB).ne' hEt h₂.2.some⟩⟩

end IsotropicDrift.Foundations.Bogovskii
