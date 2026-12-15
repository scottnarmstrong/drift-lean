/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ComponentDependence
import IsotropicDrift.Proofs.Fill.ComponentSup
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# Closed interval bounds on whole components

Clipping the input to a closed interval leaves its off-hole data
unchanged. The fill is insensitive to the clipping on the holes
and preserves the interval through all its annular averages.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The whole-component output lies in every closed interval that contains
the off-hole input almost everywhere, provided the exterior has positive volume. -/
theorem hierarchyComponentFill_range (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      let D := fillBalls (↑I) 3.6
      let W := D \ fillBalls (↑I) 3.20
      0 < volume W → ∀ (w : Vec d → ℝ), MemLp w 2 (volumeOn D) →
      ∀ m M : ℝ, (∀ᵐ x ∂volumeOn W, w x ∈ Icc m M) →
      ∀ᵐ x ∂volumeOn D, hierarchyComponentFill I n D w x ∈ Icc m M := by
  apply forFillScales_fillSeparation
    (forFillScales_and (hierarchyComponentFill_dependence hd) (hierarchyComponentFill_interval hd))
  intro _ _ _ _ ⟨hdep, hinterval⟩ n H I hH hI D W hW w hw m M hInt
  have hD : MeasurableSet D := (isOpen_fillBalls _ _).measurableSet
  have hmM : m ≤ M := by
    have hne : NeBot (ae (volumeOn W)) :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hW.ne')
    obtain ⟨x, hx⟩ := hInt.exists
    exact hx.1.trans hx.2
  let v := fun x => min (max (w x) m) M
  have hvRange (x : Vec d) : v x ∈ Icc m M :=
    ⟨le_min (le_max_right _ _) hmM, min_le_right _ _⟩
  have hvW : w =ᵐ[volumeOn W] v := by
    filter_upwards [hInt] with x hx
    change w x = min (max (w x) m) M
    rw [max_eq_left hx.1, min_eq_left hx.2]
  have hvM : AEMeasurable v (volumeOn D) := (hw.aemeasurable.max aemeasurable_const).min aemeasurable_const
  let : IsFiniteMeasure (volumeOn D) := isFiniteMeasure_restrict.mpr
    (volume_fillBalls_ne_top I.finite_toSet _)
  have hv : MemLp v 2 (volumeOn D) := by
    apply (memLp_top_of_bound hvM.aestronglyMeasurable (max |m| |M|) ?_).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      have h₁ : -m ≤ max |m| |M| := (neg_le_abs _).trans (le_max_left _ _)
      have h₂ : -(max |m| |M|) ≤ m := by simpa only [neg_neg] using neg_le_neg h₁
      exact ⟨h₂.trans (hvRange x).1,
        (hvRange x).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hext : D.indicator v =ᵐ[volumeOn D] v := by
    apply ae_restrict_of_forall_mem hD
    exact fun _ h => indicator_of_mem h v
  have hClosed (β : Label d) (hβ : β ∈ I) :
      closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ D := by
    have ha : 0 < cRad d * β.radius :=
      mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
    intro x hx
    exact mem_iUnion₂.mpr ⟨β, hβ,
      (show vecEuclideanNorm (x - β.center) ≤ 3.50 * (cRad d * β.radius) from hx).trans_lt
        (mul_lt_mul_of_pos_right (by norm_num) ha)⟩
  have hV := (hinterval n H I hH hI D v m M (fun β hβ hk => (hk (hClosed β hβ)).elim)
    (hv.aemeasurable.congr hext.symm) (hext.mono fun x hx => hx ▸ hvRange x)).2
  have hEq := (hdep n H I hH hI D hD subset_rfl).2 w v hw hv hvW
  filter_upwards [hEq, hV] with x hx hr
  exact hx ▸ hr

end IsotropicDrift.Construction

end
