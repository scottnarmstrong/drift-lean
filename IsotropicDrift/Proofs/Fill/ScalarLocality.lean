/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.ScalarFill
import IsotropicDrift.Proofs.Fill.ComponentLocalGeometry
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.Fill.GenerationLocality
import IsotropicDrift.Foundations.Neumann.AnnulusGeometry

/-!
# Componentwise action of the scalar fills

The annular averages use data in one component. The earlier label
family and the cut decision for each retained label are unchanged
when the other components are discarded.
-/

public section

open Set Filter MeasureTheory PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Scalar annular interpolation through any number of generations
restricts to an outer component, allowing cut flags that agree on
the retained labels. -/
theorem hierarchyScalarFill_ae_component (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (p₁ p₂ p₃ p₄ c : ℝ), p₁ < 0.99 * p₂ → 1 ≤ p₂ → p₂ ≤ p₃ → p₃ ≤ p₄ →
        p₄ ≤ 9 → p₄ ≤ c → ∀ (x : Vec d),
        let C := connectedComponentIn (fillBalls (↑I) c) x
        ∀ (J : Finset (Label d)), (↑J : Set (Label d)) = labelsInside (↑I) c C →
        ∀ (keep keep' : Label d → Prop) [DecidablePred keep] [DecidablePred keep'],
          (∀ β ∈ J, keep β ↔ keep' β) →
          let ξ := hierarchyFillCutoff (↑I) p₁ p₂ p₃ p₄
          let ξ' := hierarchyFillCutoff (↑J) p₁ p₂ p₃ p₄
          let A := fun β : Label d => eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
          let M := fun β u => if keep β then integralAverage (A β) u else 0
          let M' := fun β u => if keep' β then integralAverage (A β) u else 0
          ∀ j (u v : Vec d → ℝ), u =ᵐ[volumeOn C] v →
            fillScalarThrough I ξ M j u =ᵐ[volumeOn C] fillScalarThrough J ξ' M' j v := by
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro _ _ _ _ hcut n H I hH hI p₁ p₂ p₃ p₄ c h₁₂ h₂ h₂₃ h₃₄ h₄ hc x C J hJ keep keep' _ _ hFlags ξ ξ' A M M' j
    u v huv
  let F := fun β z => fillScalarStep (ξ β) (M β z) z
  let G := fun β z => fillScalarStep (ξ' β) (M' β z) z
  have hp₄ : 0 < p₄ := zero_lt_one.trans_le (h₂.trans (h₂₃.trans h₃₄))
  have hr (β : Label d) (hβ : β ∈ I) : 0 < cRad d * β.radius :=
    mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
  have hKeep {β : Label d} (hβ : β ∈ J) : β ∈ labelsInside (↑I) c C := hJ ▸ hβ
  have hSub : J ⊆ I := fun β hβ => (hKeep hβ).1
  have hOpen : IsOpen C := (isOpen_fillBalls _ _).connectedComponentIn
  have hB (β : Label d) (hβ : β ∈ I) {r : ℝ} (hrc : r ≤ c) :
      eBall β.center (r * (cRad d * β.radius)) ⊆ eBall β.center (c * (cRad d * β.radius)) :=
    fun y hy => (show vecEuclideanNorm (y - β.center) < r * (cRad d * β.radius) from hy).trans_le
      (mul_le_mul_of_nonneg_right hrc (hr β hβ).le)
  apply fillThrough_ae_restrict I J hSub F G ?_ ?_ huv j
  · intro β hβ hβ' z
    apply ae_restrict_of_forall_mem hOpen.measurableSet
    intro y hy
    have hNo : y ∉ eBall β.center (p₂ * (cRad d * β.radius)) := by
      intro hmem
      apply hβ'
      rw [← Finset.mem_coe, hJ]
      exact ⟨hβ, fillBall_subset_component_of_mem hβ (mul_pos (hp₄.trans_le hc) (hr β hβ))
        hy (hB β hβ (h₂₃.trans (h₃₄.trans hc)) hmem)⟩
    have hz := (hcut n H (↑I) hH hI I.finite_toSet p₁ p₂ p₃ p₄
      h₁₂ h₂ h₂₃ (h₃₄.trans h₄) β hβ).2.2.2.2.1 y hNo
    exact fillScalarStep_eq_of_cutoff_eq_zero hz
  · intro β hβ u v huv
    have hξ : ξ' β = ξ β := by
      change hierarchyFillCutoff (↑J) p₁ p₂ p₃ p₄ β = _
      rw [hJ]
      exact hierarchyFillCutoff_restrict_component hp₄ hc hr (hKeep hβ)
    have hAC : A β ⊆ C := fun y hy => (hKeep hβ).2 (hB β (hSub hβ) hc hy.2)
    have hM : M β u = M' β v := by
      by_cases hk : keep β
      · have hk' : keep' β := (hFlags β hβ).mp hk
        simp only [M, M', hk, hk', ite_true]
        exact integralAverage_congr_ae (ae_restrict_of_ae_restrict_of_subset hAC huv)
      · have hk' : ¬ keep' β := fun h => hk ((hFlags β hβ).mpr h)
        simp only [M, M', hk, hk', ite_false]
    filter_upwards [huv] with y hy
    have he := congrFun hξ y
    simp only [F, G, fillScalarStep, hM, he, hy]

/-- The interior scalar composition acts componentwise in the sampling union. -/
theorem hierarchyScalarFill_componentwise (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ x : Vec d, let C := connectedComponentIn (fillBalls (↑I) 9) x
        ∀ (J : Finset (Label d)), (↑J : Set (Label d)) = labelsInside (↑I) 9 C →
          ∀ u v : Vec d → ℝ, u =ᵐ[volumeOn C] v →
            hierarchyScalarFill I 7 7.8 8 9 n u =ᵐ[volumeOn C] hierarchyScalarFill J 7 7.8 8 9 n v := by
  apply forFillScales_fillSeparation (hierarchyScalarFill_ae_component hd)
  intro _ _ _ _ h n H I hH hI x C J hJ u v huv
  have h' := h n H I hH hI 7 7.8 8 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl x J hJ (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl) (n + 1) u v huv
  simpa only [ite_true, hierarchyScalarFill] using h'

/-- The cut scalar fill acts componentwise on the larger component
union, even with arbitrary square-integrable representative values. -/
theorem hierarchyComponentFill_componentwise (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ x : Vec d, let C := connectedComponentIn (fillBalls (↑I) 3.6) x
        ∀ (J : Finset (Label d)), (↑J : Set (Label d)) = labelsInside (↑I) 3.6 C →
          ∀ (D : Set (Vec d)), MeasurableSet D →
            ∀ u v : Vec d → ℝ, u =ᵐ[volumeOn (C ∩ D)] v →
              hierarchyComponentFill I n D u =ᵐ[volumeOn (C ∩ D)] hierarchyComponentFill J n (C ∩ D) v := by
  classical
  apply forFillScales_fillSeparation (hierarchyScalarFill_ae_component hd)
  intro _ _ _ _ h n H I hH hI x C J hJ D hD u v huv
  let keep := fun β : Label d => closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ D
  let keep' := fun β : Label d => closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ C ∩ D
  have hFlags (β : Label d) (hβ : β ∈ J) : keep β ↔ keep' β := by
    have hB : β ∈ labelsInside (↑I) 3.6 C := hJ ▸ hβ
    have hr : 0 < cRad d * β.radius := mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hB.1)).1
    refine ⟨?_, fun he => he.trans inter_subset_right⟩
    intro hD' y hy
    exact ⟨hB.2 ((show vecEuclideanNorm (y - β.center) ≤ 3.50 * (cRad d * β.radius) from hy).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) hr)), hD' hy⟩
  have hExt : D.indicator u =ᵐ[volumeOn C] (C ∩ D).indicator v := by
    have hCond : ∀ᵐ y ∂volumeOn C, y ∈ D → u y = v y := by
      apply (ae_restrict_iff' hD).mp
      rw [Measure.restrict_restrict hD, inter_comm]
      exact huv
    have hOpen : IsOpen C := (isOpen_fillBalls _ _).connectedComponentIn
    filter_upwards [hCond, ae_restrict_mem hOpen.measurableSet] with y hy hyC
    by_cases hyD : y ∈ D
    · rw [indicator_of_mem hyD, indicator_of_mem (show y ∈ C ∩ D from ⟨hyC, hyD⟩), hy hyD]
    · rw [indicator_of_notMem hyD, indicator_of_notMem (show y ∉ C ∩ D from fun hh => hyD hh.2)]
  have he := h n H I hH hI 3.30 3.46 3.50 3.58 3.6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x J hJ keep keep' hFlags (n + 1)
    (D.indicator u) ((C ∩ D).indicator v) hExt
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left he

end IsotropicDrift.Construction

end
