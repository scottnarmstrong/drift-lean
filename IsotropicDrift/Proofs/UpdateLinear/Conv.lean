/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.CurrentConvolution
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import Mathlib.Analysis.Convolution

/-!
# The convolution terms of `𝐠_ν` are measurable and uniformly bounded on bounded sets
(Section 11)
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

theorem aestronglyMeasurable_conv_mul {k f : Vec d → ℝ} (hk : AEStronglyMeasurable k volume)
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x => ∫ y, k (x - y) * f y) volume := by
  have h := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk
  have h2 := h.integral_prod_right'
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.mul_apply', mul_comm]

/-- Uniform bounds of the two convolutions of Section 11 over a set whose `S`-balls lie in a
compact set on which the datum is in `L^{2d}`. -/
theorem conv_bounds_on_set (hd : 3 ≤ d) (kit : Kit d) (hΦ : MollifierSpec kit.mollifier)
    {S : ℝ} (hS : 0 < S) {f : Vec d → ℝ} {K' Dset : Set (Vec d)}
    (hf : MemLp f (2 * d : ℕ) (volume.restrict K')) (hDK : ∀ x ∈ Dset, eBall x S ⊆ K') :
    ∃ C0 : ℝ, ∀ x ∈ Dset, (∀ i : Fin d, |∫ y, dGammaS kit S (x - y) i * f y| ≤ C0) ∧
      |∫ y, mollifierScaled kit.mollifier S (x - y) * f y| ≤ C0 := by
  obtain ⟨C, hC0, hCb⟩ := exists_update_convolution_bounds hd kit hΦ
  let V0 := volume (eBall (0 : Vec d) S)
  have hV0 : V0 ≠ 0 := volume_eBall_pos _ hS
  have hV0t : V0 ≠ ⊤ := volume_eBall_ne_top _ _
  let Bn : ℝ≥0∞ := V0⁻¹ ^ (1 / ((2 * d : ℕ) : ℝ≥0∞)).toReal *
    eLpNorm f ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict K')
  have hBn : Bn ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.mpr hV0)) hf.eLpNorm_lt_top.ne
  let B0 := Bn.toReal
  have hB0 : 0 ≤ B0 := ENNReal.toReal_nonneg
  refine ⟨max (C * S * B0) (C * B0), fun x hx => ?_⟩
  have hmem : MemLp f (2 * d : ℕ) (volume.restrict (eBall x S)) :=
    hf.mono_measure (Measure.restrict_mono (hDK x hx) le_rfl)
  obtain ⟨h1, h2⟩ := hCb hS x f hmem
  have hvol : volume (eBall x S) = V0 := by
    have := volume_eBall_scale (0 : Vec d) x hS hS
    rwa [div_self hS.ne', one_pow, ENNReal.ofReal_one, one_mul] at this
  have havg : (avgLpNorm (2 * d : ℕ) (eBall x S) f).toReal ≤ B0 := by
    rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ (hvol ▸ hV0t), hvol]
    refine ENNReal.toReal_mono hBn (mul_le_mul' le_rfl ?_)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (hDK x hx) le_rfl)
  refine ⟨fun i => (h1 i).trans (le_max_of_le_left ?_), h2.trans (le_max_of_le_right ?_)⟩
  · exact mul_le_mul_of_nonneg_left havg (mul_nonneg hC0 hS.le)
  · exact mul_le_mul_of_nonneg_left havg hC0

end IsotropicDrift.Construction

end
