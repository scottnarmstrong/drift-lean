/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Volume control for local changes of coordinates

The radial reflection and crescent charts in the annular Poincaré estimates use the product carrier. Control
of the inverse in the product norm bounds the pushforward of restricted volume.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {A B : Set (Vec d)} {f g : Vec d → Vec d}

/-- The inverse Lipschitz constant controls the volume distortion of a restricted map. -/
theorem map_volume_restrict_le_of_inverse {L : ℝ≥0}
    (hf : Measurable f) (hAB : MapsTo f A B)
    (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B) :
    Measure.map f (volumeOn A) ≤ (L : ℝ≥0∞) ^ d • volumeOn B := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.smul_apply,
    Measure.restrict_apply hs]
  have hsub : f ⁻¹' s ∩ A ⊆ Set.image g (s ∩ B) := by
    intro x hx
    exact ⟨f x, ⟨hx.1, hAB hx.2⟩, hgf hx.2⟩
  have hH := (hg.mono (inter_subset_right : s ∩ B ⊆ B)).hausdorffMeasure_image_le
    (d := (d : ℝ)) (Nat.cast_nonneg d)
  have hv : (μH[(d : ℝ)] : Measure (Vec d)) = volume := by
    simpa only [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin d))
  rw [hv, ENNReal.rpow_natCast] at hH
  exact (measure_mono hsub).trans hH

/-- Integrating a nonnegative scalar through the coordinate map costs at most
the dimension-th power of the inverse Lipschitz constant. -/
theorem setIntegral_comp_le_of_inverse {L : ℝ≥0}
    (hf : Measurable f) (hAB : MapsTo f A B)
    (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {v : Vec d → ℝ} (hv : IntegrableOn v B) (hv0 : ∀ x, 0 ≤ v x) :
    (∫ x in A, v (f x)) ≤ (L : ℝ) ^ d * ∫ x in B, v x := by
  have hmap := map_volume_restrict_le_of_inverse hf hAB hgf hg
  have hfin : (L : ℝ≥0∞) ^ d ≠ ∞ := by finiteness
  rw [← integral_map hf.aemeasurable
    (hv.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap))]
  have h := integral_mono_measure hmap (Filter.Eventually.of_forall hv0) (hv.smul_measure hfin)
  rwa [integral_smul_measure, ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul] at h

/-- An inverse Lipschitz bound gives an upper estimate for every finite-exponent norm. -/
theorem eLpNorm_comp_le_of_inverse {L : ℝ≥0} {p : ℝ≥0∞}
    (hf : Measurable f) (hAB : MapsTo f A B)
    (hgf : LeftInvOn g f A) (hg : LipschitzOnWith L g B)
    {v : Vec d → ℝ} (hv : AEStronglyMeasurable v (volumeOn B)) :
    eLpNorm (v ∘ f) p (volumeOn A) ≤
      ((L : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * eLpNorm v p (volumeOn B) := by
  have hmap := map_volume_restrict_le_of_inverse hf hAB hgf hg
  have hm : AEStronglyMeasurable v (Measure.map f (volumeOn A)) :=
    hv.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap)
  rw [← eLpNorm_map_measure hm hf.aemeasurable]
  exact (eLpNorm_mono_measure v hmap).trans (by
    simpa only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one] using
      eLpNorm_smul_measure_le ((L : ℝ≥0∞) ^ d) v p (volumeOn B))

end IsotropicDrift.Foundations.Poincare
