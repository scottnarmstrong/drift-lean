/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FillScales
public import IsotropicDrift.Proofs.Fill.CutoffSupported
public import IsotropicDrift.Proofs.Fill.HierarchySupport
import IsotropicDrift.Proofs.Fill.AnnularStepLinearity
import IsotropicDrift.Proofs.Fill.GenerationLinearity
import Mathlib.Tactic.Positivity

/-!
# Linearity of the (L²) hierarchy field fill

The local Neumann solves and exterior recenterings respect
almost-everywhere data. Their composition therefore gives a linear
map on the square-integrable classes.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Linearity for every family of labels with supported cutoffs, at every scale. -/
theorem hierarchyFillL2_linearity_core (hd : 3 ≤ d)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ∀ {dim : DimensionalConstants d} {α : ℝ} (S : ScaleParameters dim α)
      (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      FillCutoffSupported (↑I : Set (Label d)) p₁ p₂ p₃ p₄ →
      ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U →
      ∀ (anchor : Label d → Option (Set (Vec d))),
        (∀ β ∈ I, ∀ Z, anchor β = some Z →
          let A := eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
          Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z) →
        let L := hierarchyFillL2 (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ n anchor
        (∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z → Y =ᵐ[volumeOn U] Z →
          L Y =ᵐ[volumeOn U] L Z) ∧
        (∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
          ∀ c : ℝ, L (Y + c • Z) =ᵐ[volumeOn U] L Y + c • L Z) := by
  obtain ⟨_, _, hMem⟩ := hierarchyFillL2_through_norm_core hd hp₁ hp₁₄ h₁₂ h₂₃ h₃₄ h₄ hQ
  intro _ _ S n H I hH hI hsupp U hU anchor hanchor
  dsimp only
  let step := hierarchyFillL2Step (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ anchor
  have h₂₄ := h₂₃.le.trans h₃₄
  have hloc (β : Label d) (hβ : β ∈ I) :
      (∀ {Y Z}, VecMemLp 2 U Y → VecMemLp 2 U Z → Y =ᵐ[volumeOn U] Z →
        step β Y =ᵐ[volumeOn U] step β Z) ∧
      (∀ {Y Z}, VecMemLp 2 U Y → VecMemLp 2 U Z → ∀ c : ℝ,
        step β (Y + c • Z) =ᵐ[volumeOn U] step β Y + c • step β Z) := by
    let r := cRad d * β.radius
    let ξ := hierarchyFillCutoff (↑I : Set (Label d)) p₁ p₂ p₃ p₄ β
    let A := roundAnnulus β.center (r * p₁) (r * p₄)
    have hr : 0 < r := mul_pos (by unfold cRad; positivity) (hH.1.1 _ (hI hβ)).1
    have hA : A = eAnnulus β.center (p₁ * r) (p₄ * r) := by
      change roundAnnulus β.center (r * p₁) (r * p₄) = _
      rw [mul_comm r p₁, mul_comm r p₄]
      rfl
    have hAU : A ⊆ U := fun _ hx => hU (mem_iUnion₂.mpr ⟨β, hβ, (hA ▸ hx).2⟩)
    obtain ⟨_, hRange, hOne, hZero, _⟩ :=
      hierarchyFillCutoff_local hsupp h₁₂ (Finset.mem_coe.mpr hβ) hr
    have hOffA : ∀ x ∉ A, classicalGradient ξ x = 0 := by
      rw [hA]
      exact fillCutoff_gradient_eq_zero_off_annulus hr.le h₂₄ hRange hOne hZero
    have hZ (E : Set (Vec d)) (hE : anchor β = some E) : E ⊆ A := by
      rw [hA]
      exact (hanchor β hβ E hE).1
    have he : step β = annularFillL2Step (by omega : 2 ≤ d) β.center (mul_pos hr hp₁)
        (mul_lt_mul_of_pos_left hp₁₄ hr) ξ (anchor β) := by
      funext w
      change hierarchyFillL2Step _ I hp₁ hp₁₄ p₂ p₃ anchor β w = _
      rw [hierarchyFillL2Step, dite_eq_left hr]
    rw [he]
    exact ⟨fun hY hZ' h => annularFillL2Step_congr _ _ _ _ hAU hOffA _ hZ hY hZ' h,
      fun hY hZ' c => annularFillL2Step_linear _ _ _ _ hAU hOffA _ hZ hY hZ' c⟩
  have hGood (j : ℕ) (w : Vec d → Vec d) (hw : VecMemLp 2 U w) :
      VecMemLp 2 U (fillThrough I step j w) := (hMem S n H I hH hI hsupp U hU anchor hanchor j w hw).1
  have hAdd (Y Z : Vec d → Vec d) (c : ℝ) (hY : VecMemLp 2 U Y) (hZ : VecMemLp 2 U Z) :
      VecMemLp 2 U (Y + c • Z) := fun i => (hY i).add ((hZ i).const_mul c)
  refine ⟨fun Y Z hY hZ he => ?_, fun Y Z hY hZ c => ?_⟩
  · exact fillThrough_ae_congr I step (VecMemLp 2 U) hGood (fun β hβ => (hloc β hβ).1)
      hY hZ he (n + 1)
  · exact fillThrough_ae_linear I step (VecMemLp 2 U) hGood hAdd
      (fun β hβ => (hloc β hβ).1) (fun β hβ => (hloc β hβ).2) hY hZ c (n + 1)

/-- The hierarchy field fill is linear on the indicated (L²) input
domain, with or without exterior anchors. -/
theorem hierarchyFillL2_linearity (hd : 3 ≤ d)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₁₄ : p₁ < p₄)
    (h₁₂ : p₁ < 0.99 * p₂) (h₂ : 1 ≤ p₂) (h₂₃ : p₂ < p₃) (h₃₄ : p₃ ≤ p₄) (h₄ : p₄ ≤ 9)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)) (I : Finset (Label d)),
      IsAdmissibleHierarchy S n H → (↑I : Set (Label d)) ⊆ H →
      ∀ (U : Set (Vec d)), fillBalls (↑I) p₄ ⊆ U →
      ∀ (anchor : Label d → Option (Set (Vec d))),
        (∀ β ∈ I, ∀ Z, anchor β = some Z →
          let A := eAnnulus β.center (p₁ * (cRad d * β.radius)) (p₄ * (cRad d * β.radius))
          Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧ volume A ≤ ENNReal.ofReal Q * volume Z) →
        let L := hierarchyFillL2 (by omega : 2 ≤ d) I hp₁ hp₁₄ p₂ p₃ n anchor
        (∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z → Y =ᵐ[volumeOn U] Z →
          L Y =ᵐ[volumeOn U] L Z) ∧
        (∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
          ∀ c : ℝ, L (Y + c • Z) =ᵐ[volumeOn U] L Y + c • L Z) := by
  apply forFillScales_fillSeparation (fillCutoffSupported_of_scales hd)
  intro _ _ S _ hs n H I hH hI
  exact hierarchyFillL2_linearity_core hd hp₁ hp₁₄ h₁₂ h₂₃ h₃₄ h₄ hQ S n H I hH hI
    (hs n H (↑I) hH hI I.finite_toSet p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃.le (h₃₄.trans h₄))

end IsotropicDrift.Construction

end
