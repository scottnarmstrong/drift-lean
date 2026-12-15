/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ScalarFill
import IsotropicDrift.Proofs.Fill.HierarchySupport
import IsotropicDrift.Proofs.Fill.SupportPropagation

/-!
# Annihilation of scalar input supported on the small holes

Annular means and zero replacements both vanish if the previous iterate
is zero off the plateau in a sampling ball. The radius budget propagates
this property across generations.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The raw component fill annihilates data supported on the small holes. -/
theorem hierarchyComponentFill_kill (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (D : Set (Vec d)), MeasurableSet D → D ⊆ fillBalls (↑I) 3.6 →
      ∀ w : Vec d → ℝ,
        (∀ᵐ x ∂volumeOn D, x ∉ fillBalls (↑I) 3.20 → w x = 0) →
        ∀ᵐ x ∂volumeOn (fillBalls (↑I) 3.6), hierarchyComponentFill I n D w x = 0 := by
  classical
  apply forFillScales_fillSeparation
    (forFillScales_and (hierarchyFillCutoff_bounds hd) (hierarchyFill_radius_gap hd))
  intro _ _ S hs ⟨hc, hg⟩ n H I hH hI D hD hDU w hw
  let U := fillBalls (↑I : Set (Label d)) 3.6
  let r := fun β : Label d => cRad d * β.radius
  let a := fun β => (r β).toNNReal
  let B := fun β : Label d => eBall β.center (3.58 * r β)
  let P := fun β : Label d => eBall β.center (3.30 * r β)
  let ξ := hierarchyFillCutoff (↑I : Set (Label d)) 3.30 3.46 3.50 3.58
  let step := fun β u => fillScalarStep (ξ β) (componentFillMean D β u) u
  have hd₀ : 0 < cRad d := by unfold cRad; positivity
  have hr (β : Label d) (hβ : β ∈ I) : 0 < r β := mul_pos hd₀ (hH.1.1 _ (hI hβ)).1
  have ha (β : Label d) (hβ : β ∈ I) : (a β : ℝ) = r β := Real.coe_toNNReal _ (hr β hβ).le
  have hcut (β : Label d) (hβ : β ∈ I) := hc n H (↑I) hH hI I.finite_toSet
    3.30 3.46 3.50 3.58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
  have hBU (β : Label d) (hβ : β ∈ I) : B β ⊆ U := fun x hx =>
    mem_iUnion₂.mpr ⟨β, hβ, (show vecEuclideanNorm (x - β.center) < 3.58 * r β from hx).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le)⟩
  have he : ∀ᵐ x ∂volumeOn U, x ∈ D → x ∉ fillBalls (↑I) 3.20 → w x = 0 := by
    apply (ae_restrict_iff' hD).mp
    rw [Measure.restrict_restrict_of_subset hDU]
    exact hw
  change ∀ᵐ x ∂volumeOn U, fillThrough I step (n + 1) (D.indicator w) x = 0
  apply fillThrough_ae_zero_of_supported I a step (volumeOn U) 3.20 3.30 3.58
    (by norm_num) (by norm_num) (by norm_num : 0 ≤ (1 / 10000 : ℝ)) (by norm_num) (by norm_num)
  · intro β hβ γ hγ hgen
    simpa only [ha β hβ, ha γ hγ] using hg n H hH β (hI hβ) γ (hI hγ) hgen
  · intro β hβ γ hγ hne hgen
    rw [ha β hβ, ha γ hγ]
    exact fillSamplingBalls_disjoint hH
      ((mul_le_mul_of_nonneg_right (by norm_num : (3.58 : ℝ) ≤ 9) hd₀.le).trans hs)
      (hI hβ) (hI hγ) hne hgen
  · intro β hβ u x hx
    rw [ha β hβ] at hx
    apply fillScalarStep_eq_of_cutoff_eq_zero
    exact (hcut β hβ).2.2.2.2.1 x fun hx' =>
      hx ((show vecEuclideanNorm (x - β.center) < 3.46 * r β from hx').trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le))
  · intro β hβ u hu
    rw [ha β hβ, Measure.restrict_restrict_of_subset (sdiff_subset.trans (hBU β hβ))] at hu
    rw [ha β hβ, Measure.restrict_restrict_of_subset (hBU β hβ)]
    change (∀ᵐ x ∂volumeOn (B β \ P β), u x = 0) at hu
    change ∀ᵐ x ∂volumeOn (B β), step β u x = 0
    have hMean : componentFillMean D β u = 0 := by
      simp only [componentFillMean]
      split
      · have hA : eAnnulus β.center (3.30 * r β) (3.58 * r β) ⊆ B β \ P β :=
          fun x hx => ⟨hx.2, fun hP => (not_lt_of_ge hx.1.le) hP⟩
        rw [integralAverage, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hA hu),
          integral_zero, mul_zero]
      · rfl
    have hP : IsOpen (P β) :=
      isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
    have hN : ∀ᵐ x ∂volumeOn (B β), x ∉ P β → u x = 0 := by
      apply (ae_restrict_iff' hP.measurableSet.compl).mp
      rw [volumeOn, Measure.restrict_restrict hP.measurableSet.compl, inter_comm]
      exact hu
    filter_upwards [hN] with x hx
    change fillScalarStep (ξ β) (componentFillMean D β u) u x = 0
    rw [hMean]
    by_cases hxP : x ∈ P β
    · exact fillScalarStep_eq_of_cutoff_eq_one ((hcut β hβ).2.2.1 x (show vecEuclideanNorm (x - β.center) ≤ 3.30 * r β from (show vecEuclideanNorm (x - β.center) < 3.30 * r β from hxP).le))
    · simp only [fillScalarStep, hx hxP, mul_zero, add_zero]
  · exact fun β hβ => (hH.1.1 _ (hI hβ)).2.2
  · filter_upwards [he] with x hx hnot
    by_cases hmem : x ∈ D
    · rw [indicator_of_mem hmem]
      exact hx hmem fun he' => by
        obtain ⟨β, hβ, hβx⟩ := mem_iUnion₂.mp he'
        exact hnot β hβ (by simpa only [ha β hβ] using hβx)
    · exact indicator_of_notMem hmem w

end IsotropicDrift.Construction

end
