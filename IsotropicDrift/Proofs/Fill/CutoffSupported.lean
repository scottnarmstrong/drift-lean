/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.HierarchyCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Supported fill cutoffs

The estimates for the field steps use only one property of the cutoffs which depends on the
scales: each `ξ_β` vanishes outside its ball `B_β(p₂)` (Section 8). All other properties of the
ramp hold for every family of labels. The property holds beyond the threshold scales, and it is a
property of the labels alone.
-/

public section

open Set PDE PDE.Ch4Infra

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The cutoffs of the labels of `I` vanish outside their balls of radius `p₂ r̂_β`. -/
@[expose] def FillCutoffSupported (I : Set (Label d)) (p₁ p₂ p₃ p₄ : ℝ) : Prop :=
  ∀ β ∈ I, ∀ x ∉ eBall β.center (p₂ * (cRad d * β.radius)),
    hierarchyFillCutoff I p₁ p₂ p₃ p₄ β x = 0

/-- The local properties of a supported fill cutoff: the Lipschitz bound, the range, the plateau,
the support and the gradient bound. -/
theorem hierarchyFillCutoff_local {I : Set (Label d)} {p₁ p₂ p₃ p₄ : ℝ}
    (hs : FillCutoffSupported I p₁ p₂ p₃ p₄) (h₁₂ : p₁ < 0.99 * p₂)
    {β : Label d} (hβ : β ∈ I) (ha : 0 < cRad d * β.radius) :
    let a := cRad d * β.radius
    let ξ := hierarchyFillCutoff I p₁ p₂ p₃ p₄ β
    let L := (0.99 * p₂ * a - p₁ * a)⁻¹
    EucLip L ξ ∧
      (∀ x, ξ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closedEBall β.center (p₁ * a), ξ x = 1) ∧
      (∀ x ∉ eBall β.center (p₂ * a), ξ x = 0) ∧
      ∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ L := by
  dsimp only
  obtain ⟨hLip, hVal, hOne, _, hGrad⟩ := fillCutoff_ramp_bounds
    (fillFreeBalls I p₃ p₄ β) β.center (mul_lt_mul_of_pos_right h₁₂ ha)
  exact ⟨hLip, hVal, hOne, hs β hβ, hGrad⟩

/-- Beyond the threshold scales the cutoffs of every finite family of labels of an admissible
hierarchy are supported. -/
theorem fillCutoffSupported_of_scales (hd : 3 ≤ d) :
    ForFillScales d fun _ _ S => ∀ (n : ℕ) (H I : Set (Label d)),
      IsAdmissibleHierarchy S n H → I ⊆ H → I.Finite →
      ∀ (p₁ p₂ p₃ p₄ : ℝ), p₁ < 0.99 * p₂ → 1 ≤ p₂ → p₂ ≤ p₃ → p₃ ≤ 9 →
        FillCutoffSupported I p₁ p₂ p₃ p₄ := by
  apply forFillScales_fillSeparation (hierarchyFillCutoff_bounds hd)
  intro _ _ _ _ h n H I hH hI hfin p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃ h₃ β hβ x hx
  exact (h n H I hH hI hfin p₁ p₂ p₃ p₄ h₁₂ h₂ h₂₃ h₃ β hβ).2.2.2.2.1 x hx

/-- The sampling balls of the fills are disjoint within a generation at every scale. -/
theorem fill_nine_cRad_le_rSep (K : DimensionalConstants d) : 9 * cRad d ≤ K.rSep := by
  have hc : 0 ≤ cRad d := by unfold cRad; positivity
  exact (mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) ≤ 24) hc).trans K.rSep_ge

end IsotropicDrift.Construction

end
