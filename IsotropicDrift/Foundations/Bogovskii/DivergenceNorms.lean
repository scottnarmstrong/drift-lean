/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SupportedPoincare

/-!
# Euclidean value and derivative norms for divergence lifts

Passing from coordinate estimates to the Euclidean
vector and Frobenius norms only costs fixed dimension factors.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Simultaneous Frobenius derivative and Euclidean value estimates
from uniform coordinate derivative estimates and zero trace. -/
theorem divergenceLift_euclidean_estimates {d : ℕ} (hd : 0 < d)
    {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D q : ℝ} (hD : 0 ≤ D) (hdiam : HasEuclideanDiameterLE V D) (hq : 1 < q)
    {w : Fin d → W1pFunction U (ENNReal.ofReal q)}
    (hw : ∀ i, (w i).HasSupportedSmoothApproximation) {A : ℝ≥0∞}
    (hA : ∀ i j, eLpNorm (fun x => (w i).grad x j) (ENNReal.ofReal q) (volumeOn U) ≤ A) :
    let p := ENNReal.ofReal q
    eLpNorm (fun x => vecEuclideanNorm (fun i => vecEuclideanNorm ((w i).grad x))) p (volumeOn U) ≤
        (d : ℝ≥0∞) * (d : ℝ≥0∞) * A ∧
    eLpNorm (fun x => vecEuclideanNorm (fun i => w i x)) p (volumeOn U) ≤
        ENNReal.ofReal (((2 : ℝ) ^ d + 1) * D) * ((d : ℝ≥0∞) * (d : ℝ≥0∞) * A) := by
  let p := ENNReal.ofReal q
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hs (i : Fin d) : (∑ j : Fin d, eLpNorm (fun x => (w i).grad x j) p (volumeOn U)) ≤
      (d : ℝ≥0∞) * A := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j _ => hA i j : (∑ j : Fin d, _) ≤ ∑ _j : Fin d, A)
  constructor
  · have hm (i : Fin d) : AEStronglyMeasurable (fun x => vecEuclideanNorm ((w i).grad x)) (volumeOn U) :=
      continuous_vecEuclideanNorm.comp_aestronglyMeasurable
        ((AEMeasurable.of_eval fun j => ((w i).gradMemLp j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    refine (eLpNorm_vecEuclideanNorm_le_sum hp hm).trans ?_
    calc
      _ ≤ ∑ _i : Fin d, (d : ℝ≥0∞) * A := Finset.sum_le_sum fun i _ =>
        (eLpNorm_vecEuclideanNorm_le_sum hp (fun j => ((w i).gradMemLp j).aestronglyMeasurable)).trans (hs i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · refine (eLpNorm_vecEuclideanNorm_le_sum hp (fun i => (w i).memLp.aestronglyMeasurable)).trans ?_
    calc
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal (((2 : ℝ) ^ d + 1) * D) * ((d : ℝ≥0∞) * A) :=
        Finset.sum_le_sum fun i _ =>
          (eLpNorm_le_diameter_mul_sum_gradient_of_supported hd hU hV hUV hD hdiam hq (hw i)).trans
            (mul_le_mul_right (hs i) _)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_left_comm (d : ℝ≥0∞), mul_assoc]

end IsotropicDrift.Foundations.Bogovskii
