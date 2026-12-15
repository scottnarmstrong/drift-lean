/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Foundations.LABlocks.OpNorm
import IsotropicDrift.Proofs.ContrPremises.HarmonicConvert
import IsotropicDrift.Foundations.Deficit.FieldResponse

/-!
# Near-identity coefficients under restriction and transposition (Section 10)

The harmonic comparison is applied to the coefficient `(c^ι)ᵗ` on the ball `B_{4s}` inside the
parent cube. A coefficient that is near the identity off `K` on a set stays so on a subset, and on
the transposed field.
-/

public section

open MeasureTheory Set Matrix PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Restriction of the near-identity property to a subset. -/
theorem IsNearIdentityOff.mono {cEff : ℝ} {U V K : Set (Vec d)} {a : Vec d → Mat d}
    (h : IsNearIdentityOff cEff U K a) (hVU : V ⊆ U) : IsNearIdentityOff cEff V K a := by
  have hμ := Measure.restrict_mono hVU (le_refl (volume : Measure (Vec d)))
  obtain ⟨hm, ⟨M, hM⟩, ⟨c, hc, hco⟩, hn⟩ := h
  refine ⟨hm.mono_measure hμ, ⟨M, hM.filter_mono (ae_mono hμ)⟩,
    ⟨c, hc, hco.filter_mono (ae_mono hμ)⟩, ?_⟩
  exact hn.filter_mono (ae_mono (Measure.restrict_mono (sdiff_subset_sdiff_left hVU) le_rfl))

/-- The transposed field of a near-identity field is near the identity. -/
theorem IsNearIdentityOff.transpose {cEff : ℝ} (hc : 0 ≤ cEff) {U K : Set (Vec d)}
    {a : Vec d → Mat d} (h : IsNearIdentityOff cEff U K a) :
    IsNearIdentityOff cEff U K (fun x => (a x)ᵀ) := by
  obtain ⟨hm, ⟨M, hM⟩, ⟨c, hc', hco⟩, hn⟩ := h
  refine ⟨?_, ⟨max M 0, ?_⟩, ⟨c, hc', ?_⟩, ?_⟩
  · exact continuous_id.matrix_transpose.comp_aestronglyMeasurable hm
  · filter_upwards [hM] with x hx
    exact opNormLe_transpose (le_max_right _ _) fun ξ =>
      (hx ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _))
  · filter_upwards [hco] with x hx ξ
    show c * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)ᵀ) ξ)
    rw [Foundations.symmPart_transpose_eq]
    exact hx ξ
  · filter_upwards [hn] with x hx
    refine fun ξ => ?_
    have h := opNormLe_transpose (by positivity) (A := a x - 1) hx ξ
    simpa only [transpose_sub, transpose_one] using h

end IsotropicDrift.Construction

end
