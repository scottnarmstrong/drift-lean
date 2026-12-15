/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ScalarFill
import IsotropicDrift.Proofs.Fill.ScalarLinearity
import IsotropicDrift.Proofs.Fill.ScalarSupport
import IsotropicDrift.Proofs.Fill.HierarchySupport
import IsotropicDrift.Proofs.Fill.ComponentGeometry

/-!
# Component fills depend only on data off the holes

The zero extension and the annular interpolations are linear on raw
square-integrable data. Annihilation of the difference gives the
off-hole dependence even when only one input has a Sobolev extension.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Scalar linearity and dependence off the small holes for both component modes. -/
theorem hierarchyComponentFill_dependence (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (D : Set (Vec d)), MeasurableSet D → D ⊆ fillBalls (↑I) 3.6 →
      let Φ := hierarchyComponentFill I n D
      (∀ w v (c : ℝ), MemLp w 2 (volumeOn D) → MemLp v 2 (volumeOn D) →
        Φ (w + c • v) =ᵐ[volumeOn (fillBalls (↑I) 3.6)] Φ w + c • Φ v) ∧
      (∀ w v, MemLp w 2 (volumeOn D) → MemLp v 2 (volumeOn D) →
        w =ᵐ[volumeOn (D \ fillBalls (↑I) 3.20)] v →
          Φ w =ᵐ[volumeOn (fillBalls (↑I) 3.6)] Φ v) := by
  classical
  apply forFillScales_fillSeparation
    (forFillScales_and (hierarchyFillCutoff_bounds hd) (hierarchyComponentFill_kill hd))
  intro _ _ _ _ ⟨hc, hk⟩ n H I hH hI D hD hDU
  dsimp only
  let U := fillBalls (↑I : Set (Label d)) 3.6
  let E := fillBalls (↑I : Set (Label d)) 3.20
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) 3.30 3.46 3.50 3.58
  let r := fun β : Label d => cRad d * β.radius
  let A := fun β => eAnnulus β.center (3.30 * r β) (3.58 * r β)
  let keep := fun β => closedEBall β.center (3.50 * r β) ⊆ D
  let Φ := hierarchyComponentFill I n D
  have hr (β : Label d) (hβ : β ∈ I) : 0 < r β :=
    mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
  have hcut (β : Label d) (hβ : β ∈ I) := hc n H (↑I) hH hI I.finite_toSet
    3.30 3.46 3.50 3.58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
  have hA (β : Label d) (hβ : β ∈ I) : A β ⊆ U := fun x hx =>
    mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (x - β.center) < 3.58 * r β from hx.2).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le)⟩
  have hM (β : Label d) (hβ : β ∈ I) : AEStronglyMeasurable (ξ β) (volumeOn U) := by
    have hL : 0 ≤ (0.99 * 3.46 * r β - 3.30 * r β)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le))
    exact ((hcut β hβ).1.continuous hL).aestronglyMeasurable
  obtain ⟨_, _, hlin⟩ := fillScalarThrough_l2 I ξ A keep (volume_fillBalls_ne_top I.finite_toSet _)
    hA hM (fun β hβ => (hcut β hβ).2.1)
  have hExt {w : Vec d → ℝ} (hw : MemLp w 2 (volumeOn D)) :
      MemLp (D.indicator w) 2 (volumeOn U) := by
    apply (memLp_indicator_iff_restrict hD).mpr
    rwa [Measure.restrict_restrict_of_subset hDU]
  have hLinear (w v : Vec d → ℝ) (c : ℝ) (hw : MemLp w 2 (volumeOn D))
      (hv : MemLp v 2 (volumeOn D)) :
      Φ (w + c • v) =ᵐ[volumeOn U] Φ w + c • Φ v := by
    have he : D.indicator (w + c • v) = D.indicator w + c • D.indicator v := by
      funext x
      by_cases hx : x ∈ D <;> simp [hx]
    change fillScalarThrough I ξ (componentFillMean D) (n + 1) (D.indicator (w + c • v)) =ᵐ[volumeOn U] _
    rw [he]
    exact hlin (n + 1) _ _ c (hExt hw) (hExt hv)
  refine ⟨hLinear, ?_⟩
  intro w v hw hv he
  have hZero : ∀ᵐ x ∂volumeOn D, x ∉ E → (w + (-1 : ℝ) • v) x = 0 := by
    apply (ae_restrict_iff' (isOpen_fillBalls _ _).measurableSet.compl).mp
    rw [Measure.restrict_restrict (isOpen_fillBalls _ _).measurableSet.compl, inter_comm]
    filter_upwards [he] with x hx
    change w x + (-1 : ℝ) • v x = 0
    rw [hx, neg_one_smul, add_neg_cancel]
  filter_upwards [hLinear w v (-1) hw hv, hk n H I hH hI D hD hDU _ hZero] with x hx hz
  change Φ (w + (-1 : ℝ) • v) x = Φ w x + (-1 : ℝ) • Φ v x at hx
  change Φ (w + (-1 : ℝ) • v) x = 0 at hz
  rw [hz, neg_one_smul, ← sub_eq_add_neg] at hx
  exact sub_eq_zero.mp hx.symm

end IsotropicDrift.Construction

end
