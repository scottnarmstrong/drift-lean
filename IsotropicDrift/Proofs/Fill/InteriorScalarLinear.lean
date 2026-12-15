/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ScalarFill
import IsotropicDrift.Proofs.Fill.ScalarLinearity
import IsotropicDrift.Proofs.Fill.HierarchyCutoff
import IsotropicDrift.Proofs.Fill.HierarchySupport
import IsotropicDrift.Proofs.Fill.ComponentGeometry

/-!
# Linearity of the interior scalar fill

On square-integrable data in a finite-volume domain containing the sampling balls, the
interior scalar fill is linear.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The interior scalar fill is linear on square-integrable data. -/
theorem hierarchyScalarFill_linear (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (Ω : Set (Vec d)), volume Ω ≠ ⊤ → fillBalls (↑I) 9 ⊆ Ω →
      ∀ (w v : Vec d → ℝ) (c : ℝ), MemLp w 2 (volumeOn Ω) → MemLp v 2 (volumeOn Ω) →
        hierarchyScalarFill I 7 7.8 8 9 n (w + c • v) =ᵐ[volumeOn Ω]
          hierarchyScalarFill I 7 7.8 8 9 n w + c • hierarchyScalarFill I 7 7.8 8 9 n v := by
  classical
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro _ _ _ _ hc n H I hH hI Ω hfin hballs w v c hw hv
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) 7 7.8 8 9
  let r := fun β : Label d => cRad d * β.radius
  let A := fun β : Label d => eAnnulus β.center (7 * r β) (9 * r β)
  have hr (β : Label d) (hβ : β ∈ I) : 0 < r β :=
    mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
  have hcut (β : Label d) (hβ : β ∈ I) := hc n H (↑I) hH hI I.finite_toSet
    7 7.8 8 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
  have hA (β : Label d) (hβ : β ∈ I) : A β ⊆ Ω := fun x hx =>
    hballs (mem_iUnion₂.mpr ⟨β, hβ, hx.2⟩)
  have hM (β : Label d) (hβ : β ∈ I) : AEStronglyMeasurable (ξ β) (volumeOn Ω) := by
    have hL : 0 ≤ (0.99 * 7.8 * r β - 7 * r β)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le))
    exact ((hcut β hβ).1.continuous hL).aestronglyMeasurable
  obtain ⟨_, _, hlin⟩ := fillScalarThrough_l2 I ξ A (fun _ => True) hfin hA hM
    (fun β hβ => (hcut β hβ).2.1)
  have h := hlin (n + 1) w v c hw hv
  simpa only [ite_true, hierarchyScalarFill] using h

end IsotropicDrift.Construction

end
