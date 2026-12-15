/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.ConstitutiveCore.RadiusGap
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingCutoff
import IsotropicDrift.Foundations.Params.RemainingRows
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance

/-!
# Scale thresholds for the constitutive proof

The generation gap, the support of the sampling cutoff and the Section 8
volume bounds all hold for a sufficiently large base exponent
(Section 7, Section 8 and Section 11).
-/

public section

open Filter Set
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem shifted_eq_exponent (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

private theorem summable_generation_volume (hd : 3 ≤ d) (hα : 1 < α) (S : ScaleParameters K α) :
    Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * K.tau α / 8))) := by
  have ht := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he (j : ℕ) : S.r j = Scales.radius (K.tau α) S.mBase (j + 2) := by
    simp only [ScaleParameters.r, ScaleParameters.m, shifted_eq_exponent, Scales.radius]
  simp only [he]
  exact ((Scales.summable_radius_rpow_neg ht (by have := S.one_le_mBase; omega)
    (show 0 < (d : ℝ) * K.tau α / 8 by positivity)).1).comp_injective
      (fun a b h => Nat.add_right_cancel h)

/-- The base exponent is chosen after all listed dimensional constants. It
forces the volume and gap conditions and the cutoff support on every stage
(Section 8, Section 11). -/
theorem exists_constitutive_scale_threshold (hd : 3 ≤ d) (hα : 1 < α) (κ : KitConstants d)
    (hsep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      0 ≤ gHole S ∧ gHole S ≤ 1 / 100 ∧ gHole S ≤ κ.gStar ∧
      Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * K.tau α / 8))) ∧
      (∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8))) ≤ κ.vStar ∧
      ∀ (N : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S N H →
        (∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
          cRad d * β.radius ≤ gHole S * (cRad d * γ.radius)) ∧
        ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
          closedEBall β.center (0.51 * (cRad d * β.radius)) := by
  obtain ⟨M₁, h₁⟩ := eventually_atTop.mp (eventually_expanded_radius_gap K α hα)
  obtain ⟨M₂, h₂⟩ := ScaleParameters.eventually_generation_thresholds K hd hα
    (lt_min κ.gStar_pos (by norm_num : 0 < (1 : ℝ) / 4000)) κ.vStar_pos
  obtain ⟨M₃, h₃⟩ := sampCutoff_support_threshold hd hα hsep
  refine ⟨max (max M₁ M₂) M₃, ?_⟩
  intro S hS
  have hSm₁ := (le_max_left M₁ M₂).trans ((le_max_left _ _).trans hS)
  have hSm₂ := (le_max_right M₁ M₂).trans ((le_max_left _ _).trans hS)
  have hSm₃ := (le_max_right (max M₁ M₂) M₃).trans hS
  obtain ⟨h0, h100, hgap⟩ := h₁ S.mBase hSm₁ S rfl
  obtain ⟨_, hg, _, hv⟩ := h₂ S hSm₂ 0
  have hg' : gHole S ≤ min κ.gStar (1 / 4000) := by
    simpa only [gHole, gammaStar, neg_div] using hg
  refine ⟨h0, h100, hg'.trans (min_le_left _ _), summable_generation_volume hd hα S, hv, ?_⟩
  intro N H hH
  refine ⟨hgap N H hH, fun β hβ => h₃ S hSm₃ N H hH β hβ ?_⟩
  intro γ hγ hγβ
  have hp : 0 < cRad d * β.radius :=
    mul_pos (by unfold cRad; positivity) (hH.1.1 β hβ).1
  have hsmall := hg'.trans (min_le_right _ _)
  have hle := (hgap N H hH γ hγ β hβ hγβ).trans
    (mul_le_mul_of_nonneg_right hsmall hp.le)
  linarith only [hle, hp]

end IsotropicDrift.Foundations.ConstitutiveCore
