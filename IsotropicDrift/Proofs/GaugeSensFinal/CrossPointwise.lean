/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FluxPairing

/-!
# The pointwise bound of the cross integrand over the exterior

The paper, Section 12: on the exterior the fluxes satisfy
`|𝐀_± Z^±| ≤ 3(|∇u_±| + |∇v_±|)`, so the integrand of `e.S.diff` is at most
`3 Σ · B`, where `Σ` is the sum of the four gradient magnitudes and `B` the sum of the four
magnitudes of the test fields.
-/

public section

open PDE Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The integrand of the cross identity `e.S.diff` at a point. -/
@[expose] noncomputable def crossValue (c c' : Mat d) (u v u' v' z₁ z₂ z₁' z₂' : Vec d) : ℝ :=
  (cgBlock c *ᵥ vec2 (u + v) (c *ᵥ u - cᵀ *ᵥ v)) ⬝ᵥ vec2 z₁ z₂ -
    (cgBlock c' *ᵥ vec2 (u' + v') (c' *ᵥ u' - c'ᵀ *ᵥ v')) ⬝ᵥ vec2 z₁' z₂'

theorem abs_crossValue_le (c c' : Mat d) (hc : IsUnit (symmPart c).det)
    (hc' : IsUnit (symmPart c').det) (hc₂ : matOpNorm c ≤ 2) (hc₂' : matOpNorm c' ≤ 2)
    (u v u' v' z₁ z₂ z₁' z₂' : Vec d) :
    |crossValue c c' u v u' v' z₁ z₂ z₁' z₂'| ≤
      3 * (vecEuclideanNorm u + vecEuclideanNorm v + vecEuclideanNorm u' + vecEuclideanNorm v') *
        (vecEuclideanNorm z₁ + vecEuclideanNorm z₂ + vecEuclideanNorm z₁' +
          vecEuclideanNorm z₂') := by
  have h₁ := abs_flux_pairing_le c hc hc₂ u v z₁ z₂
  have h₂ := abs_flux_pairing_le c' hc' hc₂' u' v' z₁' z₂'
  have a₁ := vecEuclideanNorm_nonneg u
  have a₂ := vecEuclideanNorm_nonneg v
  have a₃ := vecEuclideanNorm_nonneg u'
  have a₄ := vecEuclideanNorm_nonneg v'
  have b₁ := vecEuclideanNorm_nonneg z₁
  have b₂ := vecEuclideanNorm_nonneg z₂
  have b₃ := vecEuclideanNorm_nonneg z₁'
  have b₄ := vecEuclideanNorm_nonneg z₂'
  unfold crossValue
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith only [mul_nonneg (add_nonneg a₁ a₂) (add_nonneg b₃ b₄),
    mul_nonneg (add_nonneg a₃ a₄) (add_nonneg b₁ b₂)]

end IsotropicDrift.Construction

end
