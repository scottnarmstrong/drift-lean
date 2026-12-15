/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.HierarchyAdjointLp
import IsotropicDrift.Proofs.Fill.AnnularLocality
import IsotropicDrift.Proofs.Fill.ComponentGeometry
import IsotropicDrift.Proofs.Fill.ComponentLocalGeometry
import IsotropicDrift.Proofs.Fill.GenerationLocality
import IsotropicDrift.Proofs.Fill.HierarchySupport

/-!
# Componentwise action of the two raw field formulas

On an interior component, the update and sampling sets of all
discarded labels are disjoint from the component. Each kept label
has exactly the same annular step in both lists.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ}

/-- The square-integrable forward and reverse representative formulas
act componentwise on the sampling union. -/
theorem hierarchyFillField_componentwise (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ x : Vec d, let C := connectedComponentIn (fillBalls (↑I) 9) x
      ∀ (J : Finset (Label d)), (↑J : Set (Label d)) = labelsInside (↑I) 9 C →
        let L := fun K : Finset (Label d) => hierarchyFillL2 (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) K
          (by norm_num) (by norm_num) 7.8 8 n (fun _ => none)
        let R := fun K : Finset (Label d) => fillAdjointThrough K (hierarchyFillAdjointStep K 7 7.8 8 9) (n + 1)
        ∀ Y Z : Vec d → Vec d, Y =ᵐ[volumeOn C] Z →
          L I Y =ᵐ[volumeOn C] L J Z ∧ R I Y =ᵐ[volumeOn C] R J Z := by
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro _ _ _ _ hcut n H I hH hI x C J hJ L R Y Z he
  let F := fun K : Finset (Label d) => hierarchyFillL2Step (by omega : 2 ≤ d) (p₁ := 7) (p₄ := 9) K
    (by norm_num) (by norm_num) 7.8 8 (fun _ => none)
  let A := fun K : Finset (Label d) => hierarchyFillAdjointStep K 7 7.8 8 9
  let ξ := fun K : Finset (Label d) => hierarchyFillCutoff (↑K : Set (Label d)) 7 7.8 8 9
  let r := fun β : Label d => cRad d * β.radius
  let B := fun β : Label d => eBall β.center (9 * r β)
  let P := fun β : Label d => roundAnnulus β.center (r β * 7) (r β * 9)
  have hC : IsOpen C := (isOpen_fillBalls _ _).connectedComponentIn
  have hr (β : Label d) (hβ : β ∈ I) : 0 < r β :=
    mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
  have hKeep {β : Label d} (hβ : β ∈ J) : β ∈ labelsInside (↑I) 9 C := hJ ▸ hβ
  have hSub : J ⊆ I := fun β hβ => (hKeep hβ).1
  have hPB (β : Label d) : P β ⊆ B β := by
    intro y hy
    change vecEuclideanNorm (y - β.center) < 9 * r β
    rw [mul_comm]
    exact hy.2
  have hCut (β : Label d) (hβ : β ∈ I) := hcut n H (↑I) hH hI I.finite_toSet
    7 7.8 8 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) β hβ
  have hOff (β : Label d) (hβ : β ∈ I) (hn : β ∉ J) (y : Vec d) (hy : y ∈ C) :
      y ∉ B β ∧ ξ I β y = 0 := by
    have hh : y ∉ B β := by
      intro hy'
      apply hn
      rw [← Finset.mem_coe, hJ]
      exact ⟨hβ, fillBall_subset_component_of_mem hβ (mul_pos (by norm_num) (hr β hβ)) hy hy'⟩
    refine ⟨hh, (hCut β hβ).2.2.2.2.1 y ?_⟩
    exact fun h => hh ((show vecEuclideanNorm (y - β.center) < 7.8 * r β from h).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (hr β hβ).le))
  have hRet (β : Label d) (hβ : β ∈ J) : ξ J β = ξ I β := by
    change hierarchyFillCutoff (↑J) 7 7.8 8 9 β = _
    rw [hJ]
    exact hierarchyFillCutoff_restrict_component (by norm_num) le_rfl hr (hKeep hβ)
  have hF (K : Finset (Label d)) (β : Label d) (hβ : β ∈ I) :
      F K β = annularFillL2Step (by omega : 2 ≤ d) β.center (mul_pos (hr β hβ) (by norm_num : (0 : ℝ) < 7))
        (mul_lt_mul_of_pos_left (by norm_num : (7 : ℝ) < 9) (hr β hβ)) (ξ K β) none := by
    funext w
    change hierarchyFillL2Step _ K (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 9)
      7.8 8 (fun _ => none) β w = _
    rw [hierarchyFillL2Step, dite_eq_left (hr β hβ)]
  have hPA (β : Label d) :
      P β = eAnnulus β.center (7 * r β) (9 * r β) := by
    change roundAnnulus β.center (r β * 7) (r β * 9) = _
    rw [mul_comm (r β) 7, mul_comm (r β) 9]
    rfl
  constructor
  · apply fillThrough_ae_restrict I J hSub (F I) (F J) ?_ ?_ he (n + 1)
    · intro β hβ hn u
      rw [hF I β hβ]
      apply ae_restrict_of_forall_mem hC.measurableSet
      intro y hy
      exact fillFieldStep_eq_of_cutoff_eq_zero (fun t => ((hCut β hβ).2.1 t).1)
        (hOff β hβ hn y hy).2
    · intro β hβ u v huv
      have hb := hSub hβ
      rw [hF I β hb, hF J β hb, hRet β hβ]
      have hPC : P β ⊆ C := (hPB β).trans (hKeep hβ).2
      have hz : ∀ y ∉ P β, classicalGradient (ξ I β) y = 0 := by
        rw [hPA]
        exact fillCutoff_gradient_eq_zero_off_annulus (hr β hb).le (by norm_num)
          (hCut β hb).2.1 (hCut β hb).2.2.1 (hCut β hb).2.2.2.2.1
      exact annularFillL2Step_ae_local (by omega) _ _ _ hPC hz huv
  · apply fillAdjointThrough_ae_restrict I J hSub (A I) (A J) ?_ ?_ he (n + 1)
    · intro β hβ hn u
      apply ae_restrict_of_forall_mem hC.measurableSet
      intro y hy
      exact fillAnnularAdjointStep_eq_self (fun hm => (hOff β hβ hn y hy).1 ((hPB β) hm))
        (hOff β hβ hn y hy).2
    · intro β hβ u v huv
      have hb := hSub hβ
      change fillAnnularAdjointStep (P β) (ξ I β) u =ᵐ[volumeOn C] fillAnnularAdjointStep (P β) (ξ J β) v
      rw [hRet β hβ]
      exact fillAnnularAdjointStep_ae_local (by omega) β.center
        (mul_pos (hr β hb) (by norm_num : (0 : ℝ) < 7))
        (mul_lt_mul_of_pos_left (by norm_num : (7 : ℝ) < 9) (hr β hb))
        ((hPB β).trans (hKeep hβ).2) (ξ I β) huv

end IsotropicDrift.Construction

end
