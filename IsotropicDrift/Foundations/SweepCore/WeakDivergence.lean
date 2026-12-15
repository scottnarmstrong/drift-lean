/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak divergence in the sweep

The columnwise weak identity in the homotopy argument (Section 8)
identifies the sum of the weak partial derivatives in (Section 8).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

private theorem integral_mul_test {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f φ : Vec d → ℝ} (hf : MemLp f p (volume.restrict U)) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) (volume.restrict U) := by
  simpa only [smul_eq_mul] using
    (hf.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport hφ hφc

/-- The weak column identity against smooth compactly supported tests gives
the a.e. column divergence of a Sobolev matrix, as in Section 8. -/
theorem colDiv_ae_eq_of_test {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {H : Vec d → Mat d}
    {DH : Fin d → Fin d → Vec d → Vec d} {J : Vec d → Vec d}
    (hH : IsW1pMat p U H DH) (hJ : VecMemLp p U J)
    (htest : ∀ (j : Fin d) (φ : WeakTestFunction U),
      (∑ i, ∫ x in U, H x i j * φ.partialDeriv i x) = -(∫ x in U, J x j * φ x)) :
    colDiv DH =ᵐ[volume.restrict U] J := by
  have hcol (j : Fin d) : (fun x => colDiv DH x j) =ᵐ[volume.restrict U] fun x => J x j := by
    let G : Vec d → ℝ := fun x => colDiv DH x j
    have hG : MemLp G p (volume.restrict U) := by
      change MemLp (fun x => ∑ i, DH i j x i) p (volume.restrict U)
      rw [show (fun x => ∑ i, DH i j x i) = ∑ i : Fin d, fun x => DH i j x i by
        funext x
        rw [Finset.sum_apply]]
      exact memLp_finsetSum' Finset.univ (fun i _ => hH.2.2 i j i)
    have hdiff : LocallyIntegrableOn (fun x => G x - J x j) U volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((hG.sub (hJ j)).locallyIntegrable hp)
    have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff (fun φ hs hc hu => by
      let T : WeakTestFunction U := ⟨φ, hs, hc, hu⟩
      have hparts (i : Fin d) :
          (∫ x in U, H x i j * T.partialDeriv i x) = -(∫ x in U, DH i j x i * φ x) :=
        hasWeakPartialDerivOn_iff_forall_testFunction.mp (hH.2.1 i j i) T
      have heq := htest j T
      simp_rw [hparts, Finset.sum_neg_distrib, neg_inj] at heq
      have hGφ : (∫ x in U, G x * φ x) = ∑ i, ∫ x in U, DH i j x i * φ x := by
        simp only [G, colDiv, Finset.sum_mul]
        exact integral_finsetSum _ (fun i _ => integral_mul_test hp (hH.2.2 i j i) hs.continuous hc)
      change (∫ x, φ x * (G x - J x j)) = 0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hu ht)), zero_mul])]
      simp_rw [mul_comm (φ _), sub_mul]
      rw [integral_sub (integral_mul_test hp hG hs.continuous hc)
        (integral_mul_test hp (hJ j) hs.continuous hc), hGφ, heq]
      exact sub_self _)
    filter_upwards [(ae_restrict_iff' hU.measurableSet).2 hzero] with x hx using sub_eq_zero.mp hx
  filter_upwards [ae_all_iff.mpr hcol] with x hx using funext hx

end IsotropicDrift.Foundations.SweepCore
