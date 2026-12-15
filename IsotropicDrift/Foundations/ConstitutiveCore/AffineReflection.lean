/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.Reflection
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import PDEFoundation.Sobolev.WeakDerivative.Congruence

/-!
# Affine data in the even reflection

The even reflection of a linear function is Euclidean-Lipschitz
with constant equal to the length of its slope (Section 11).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open IsotropicDrift.Construction
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem vecDot_sub_second (a b c : Vec d) : vecDot a (b - c) = vecDot a b - vecDot a c := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem exists_h1_of_eucLip {D : Set (Vec d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {K : ℝ} (hK : 0 ≤ K) {f : Vec d → ℝ} (hf : EucLip K f) :
    ∃ w : H1Function D, w.toFun = f ∧
      w.grad = classicalGradient f ∧
      ∀ᵐ x ∂volume.restrict D, vecEuclideanNorm (w.grad x) ≤ K := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Vec d)).mp hDb
  have hfL : MemLp f 2 (volume.restrict D) := by
    refine MemLp.of_bound (hf.continuous hK).aestronglyMeasurable
      (|f 0| + K * (Real.sqrt d * R)) ?_
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have h := hf x 0
    rw [sub_zero] at h
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
    rw [Real.norm_eq_abs]
    calc
      |f x| = |f 0 + (f x - f 0)| := by ring_nf
      _ ≤ |f 0| + |f x - f 0| := abs_add_le _ _
      _ ≤ |f 0| + K * (Real.sqrt d * R) := add_le_add_right
        (h.trans (mul_le_mul_of_nonneg_left ((vecEuclideanNorm_le_sqrt_natCast_mul_norm x).trans
          (mul_le_mul_of_nonneg_left hxR (Real.sqrt_nonneg _))) hK)) _
  let w : H1Function D := ⟨f, classicalGradient f, hfL, fun i =>
    MemLp.of_bound (EucLip.aestronglyMeasurable_partialDeriv i).restrict K
      (by
        have h : ∀ᵐ x ∂volume.restrict D, |fderiv ℝ f x (basisVec i)| ≤ K :=
          ae_mono Measure.restrict_le_self (hf.ae_abs_partialDeriv_le hK i)
        exact h.mono fun x hx => by rwa [Real.norm_eq_abs]),
    fun i => (hf.hasWeakPartialDerivOn_univ hK i).restrict hD (subset_univ _)⟩
  refine ⟨w, rfl, rfl, ?_⟩
  have hdiff : ∀ᵐ x ∂volume.restrict D, DifferentiableAt ℝ f x :=
    ae_mono Measure.restrict_le_self (hf.ae_differentiableAt hK)
  exact hdiff.mono fun _ hx => hf.vecEuclideanNorm_classicalGradient_le hK hx

/-- Linear data have the constant weak gradient given by the slope. -/
theorem exists_h1_linear_datum {D : Set (Vec d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (pp : Vec d) :
    ∃ w : H1Function D, w.toFun = vecDot pp ∧ w.grad = fun _ => pp := by
  have hf : EucLip (vecEuclideanNorm pp) (vecDot pp) := fun x y => by
    rw [← vecDot_sub_second]
    exact abs_vecDot_le_vecEuclideanNorm_mul _ _
  obtain ⟨w, hw, hwg, _⟩ := exists_h1_of_eucLip hD hDb (vecEuclideanNorm_nonneg pp) hf
  refine ⟨w, hw, hwg.trans ?_⟩
  let L : Vec d →L[ℝ] ℝ := ∑ i, pp i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
  have hL : (L : Vec d → ℝ) = vecDot pp := by
    funext x
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, vecDot]
  funext x i
  rw [classicalGradient_apply, ← hL, L.fderiv, hL, vecDot_basisVec_right]

/-- The reflected linear datum on the tripled cube has gradient length at
most the length of its slope (Section 11). -/
theorem exists_h1_reflected_linear_datum (c : Vec d) {L : ℝ} (hL : 0 < L) (pp : Vec d) :
    ∃ w : H1Function (cube c (3 * L)), w.toFun = (fun x => vecDot pp (foldCube c L x)) ∧
      ∀ᵐ x ∂volume.restrict (cube c (3 * L)), vecEuclideanNorm (w.grad x) ≤ vecEuclideanNorm pp := by
  let D := cube c (3 * L)
  let f := fun x => vecDot pp (PoincareForms.cubeFold c L x)
  let g := fun x => vecDot pp (foldCube c L x)
  have hD : IsOpen D := PoincareForms.isOpen_cube c _
  have hDb := (PoincareForms.isOpenBoundedConvexDomain_cube c (3 * L)).isBoundedDomain.isBounded
  have hf : EucLip (vecEuclideanNorm pp) f := fun x y => by
    dsimp only [f]
    rw [← vecDot_sub_second]
    exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (PoincareForms.vecEuclideanNorm_cubeFold_sub_le c hL.le x y) (vecEuclideanNorm_nonneg pp))
  obtain ⟨w, hw, _, hwb⟩ := exists_h1_of_eucLip hD hDb (vecEuclideanNorm_nonneg pp) hf
  have hfg : w.toFun =ᵐ[volume.restrict D] g := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    simp only [hw, f, g, foldCube_eq_cubeFold hL hx]
  have hg := w.memL2.ae_eq hfg
  have hloc {a : Vec d → ℝ} (ha : MemLp a 2 (volume.restrict D)) :
      LocallyIntegrableOn a D volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
  exact ⟨⟨g, w.grad, hg, w.gradMemL2, fun i =>
    (w.hasWeakPartialDerivOn i).congr_value_ae hD.measurableSet (hloc w.memL2) (hloc hg)
      (hloc (w.gradMemL2 i)) hfg⟩, rfl, hwb⟩

end IsotropicDrift.Foundations.ConstitutiveCore
