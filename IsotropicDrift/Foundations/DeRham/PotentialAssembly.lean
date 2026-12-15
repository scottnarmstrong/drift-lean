/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.SupportedSobolev
public import PDEFoundation.Sobolev.W1p.Algebra

/-!
# Addition of supported Sobolev matrix potentials

This assembles the local skew potentials on the attached outer domains.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- The native matrix field represented by a family of scalar Sobolev entries. -/
@[expose] def sobolevMatrix {d : ℕ} {p : ℝ≥0∞}
    (H : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) p) (x : Vec d) : Mat d :=
  fun i j => (H i j).toFun x

/-- The coordinate Sobolev norm is subadditive under entrywise addition. -/
theorem matrixCoordinateSobolevNorm_add_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (H G : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) p) :
    matrixCoordinateSobolevNorm (fun i j => H i j + G i j) ≤
      matrixCoordinateSobolevNorm H + matrixCoordinateSobolevNorm G := by
  unfold matrixCoordinateSobolevNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hv : eLpNorm (H i j + G i j).toFun p volume ≤
      eLpNorm (H i j).toFun p volume + eLpNorm (G i j).toFun p volume :=
    eLpNorm_add_le Fact.out
  have hg (k : Fin d) : eLpNorm (fun x => (H i j + G i j).grad x k) p volume ≤
      eLpNorm (fun x => (H i j).grad x k) p volume + eLpNorm (fun x => (G i j).grad x k) p volume := by
    change eLpNorm ((fun x => (H i j).grad x k) + fun x => (G i j).grad x k) p volume ≤ _
    exact eLpNorm_add_le Fact.out
  refine (add_le_add hv (Finset.sum_le_sum fun k _ => hg k)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  ac_rfl

/-- The sum of two Sobolev matrix potentials has the sum of their
ambient column divergences. -/
theorem has_column_divergence_sobolevMatrix_add {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {H G : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) p} {J V : Vec d → Vec d}
    (hH : has_column_divergence (sobolevMatrix H) J) (hG : has_column_divergence (sobolevMatrix G) V)
    (hJ : ∀ j, LocallyIntegrable (fun x => J x j) volume)
    (hV : ∀ j, LocallyIntegrable (fun x => V x j) volume) :
    has_column_divergence (sobolevMatrix (fun i j => H i j + G i j)) (fun x => J x + V x) := by
  intro j φ
  have htest {u : Vec d → ℝ} (hu : LocallyIntegrable u volume) :
      Integrable (fun x => u x * φ x) :=
    hu.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hpot (A : Fin d → Fin d → W1pFunction (univ : Set (Vec d)) p) :
      Integrable (fun x => ∑ i, sobolevMatrix A x i j * φ.partialDeriv i x) := by
    apply integrable_finsetSum
    intro i _
    have hA : LocallyIntegrable (A i j).toFun volume := by
      simpa only [volumeOn, Measure.restrict_univ] using (A i j).locallyIntegrable_toFun
    exact hA.integrable_smul_right_of_hasCompactSupport
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have he (x : Vec d) :
      (∑ i, sobolevMatrix (fun i j => H i j + G i j) x i j * φ.partialDeriv i x) =
        (∑ i, sobolevMatrix H x i j * φ.partialDeriv i x) +
        (∑ i, sobolevMatrix G x i j * φ.partialDeriv i x) := by
    simp only [sobolevMatrix, W1pFunction.add_toFun, add_mul, Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_mul, he]
  rw [integral_add (htest (hJ j)) (htest (hV j)), integral_add (hpot H) (hpot G),
    hH j φ, hG j φ, neg_add]

end IsotropicDrift.Foundations.DeRham
