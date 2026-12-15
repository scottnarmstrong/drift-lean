/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation

/-!
# Elementary facts on the vector norms `L^p` and `L̲^p` used in Section 11
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- A ball is contained in a bigger ball with a nearby centre. -/
theorem newres_eBall_subset {x y : Vec d} {r R : ℝ}
    (h : vecEuclideanNorm (x - y) + r ≤ R) : eBall x r ⊆ eBall y R := by
  intro w hw
  have hw' : vecEuclideanNorm (w - x) < r := hw
  have htri : vecEuclideanNorm (w - y) ≤ vecEuclideanNorm (w - x) + vecEuclideanNorm (x - y) := by
    have := vecEuclideanNorm_add_le (w - x) (x - y)
    rwa [sub_add_sub_cancel] at this
  change vecEuclideanNorm (w - y) < R
  linarith only [htri, hw', h]

/-- The plain norm is monotone in the set. -/
theorem newres_vecLpNorm_mono_set {p : ℝ≥0∞} {U V : Set (Vec d)} (h : U ⊆ V) (F : Vec d → Vec d) :
    vecLpNorm p U F ≤ vecLpNorm p V F :=
  eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

/-- The triangle inequality for the plain norm. -/
theorem newres_vecLpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (U : Set (Vec d))
    {F G : Vec d → Vec d} (hF : AEStronglyMeasurable F (volume.restrict U))
    (hG : AEStronglyMeasurable G (volume.restrict U)) :
    vecLpNorm p U (fun x => F x - G x) ≤ vecLpNorm p U F + vecLpNorm p U G := by
  unfold vecLpNorm
  refine (eLpNorm_mono_real (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hF.sub hG))
    (fun x => ?_)).trans (eLpNorm_add_le hp)
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), sub_eq_add_neg]
  exact (vecEuclideanNorm_add_le _ _).trans_eq (by
    rw [Pi.neg_apply, vecEuclideanNorm_neg, Pi.add_apply])

/-- Pointwise domination gives domination of the plain norms. -/
theorem newres_vecLpNorm_le_mul {p : ℝ≥0∞} {U : Set (Vec d)} {F G : Vec d → Vec d} {c : ℝ}
    (hc : 0 ≤ c) (hF : AEStronglyMeasurable F (volume.restrict U))
    (h : ∀ᵐ x ∂volume.restrict U, vecEuclideanNorm (F x) ≤ c * vecEuclideanNorm (G x)) :
    vecLpNorm p U F ≤ ENNReal.ofReal c * vecLpNorm p U G := by
  unfold vecLpNorm
  rw [← abs_of_nonneg hc, ← Real.enorm_eq_ofReal_abs, ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae_real (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hF) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  simpa [smul_eq_mul, abs_of_nonneg hc] using hx

/-- Pointwise domination gives domination of the normalized norms. -/
theorem newres_vecAvgLpNorm_le_mul {p : ℝ≥0∞} {U : Set (Vec d)} {F G : Vec d → Vec d} {c : ℝ}
    (hc : 0 ≤ c) (hF : AEStronglyMeasurable F (volume.restrict U))
    (h : ∀ᵐ x ∂volume.restrict U, vecEuclideanNorm (F x) ≤ c * vecEuclideanNorm (G x)) :
    vecAvgLpNorm p U F ≤ ENNReal.ofReal c * vecAvgLpNorm p U G := by
  unfold vecAvgLpNorm avgLpNorm
  have hμ : volume.restrict U ≪ volume.restrict U := Measure.AbsolutelyContinuous.refl _
  have hm := (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hF).mono_ac
    (Measure.smul_absolutelyContinuous (c := (volume U)⁻¹) (μ := volume.restrict U))
  rw [← abs_of_nonneg hc, ← Real.enorm_eq_ofReal_abs, ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae_real hm ?_
  filter_upwards [(Measure.ae_mono' (Measure.smul_absolutelyContinuous (c := (volume U)⁻¹)
    (μ := volume.restrict U))) h] with x hx
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
  simpa [smul_eq_mul, abs_of_nonneg hc] using hx

/-- The triangle inequality for finite sums of vectors. -/
theorem newres_norm_sum_le {ι : Type*} (u : Finset ι) (v : ι → Vec d) :
    vecEuclideanNorm (∑ z ∈ u, v z) ≤ ∑ z ∈ u, vecEuclideanNorm (v z) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  | insert z u hz ih =>
    rw [Finset.sum_insert hz, Finset.sum_insert hz]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Pointwise domination of a scalar function gives domination of the normalized norms. -/
theorem newres_avgLpNorm_mono_abs {p : ℝ≥0∞} {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U))
    (h : ∀ᵐ y ∂volume.restrict U, |f y| ≤ g y) : avgLpNorm p U f ≤ avgLpNorm p U g := by
  unfold avgLpNorm
  refine eLpNorm_mono_ae_real (hf.mono_ac (Measure.smul_absolutelyContinuous
    (c := (volume U)⁻¹) (μ := volume.restrict U))) ?_
  filter_upwards [h.filter_mono (Measure.ae_mono' (Measure.smul_absolutelyContinuous
    (c := (volume U)⁻¹) (μ := volume.restrict U)))] with y hy
  rwa [Real.norm_eq_abs]

end IsotropicDrift.Construction

end
