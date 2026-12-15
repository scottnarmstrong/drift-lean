/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.Pullback
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.Poincare.SegmentPoincare
import PDEFoundation.Sobolev.Inequalities.CubeShellPoincareMean
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Quantitative Poincaré transport through a smooth chart

This is the change-of-coordinates step for the local crescents in
Section 4 of an earlier version and the annular Poincaré estimates. The geometric premises give an explicit energy and
volume distortion factor.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {A B : Set (Vec d)} {f g : Vec d → Vec d}

/-- Transfer a model-domain squared Poincaré estimate through an invertible
smooth map. The two volume distortions are bounded by the Lipschitz constants
and the energy distortion is bounded by the squared Frobenius norm. -/
theorem poincare_sq_of_chart {K L : ℝ≥0} {M C : ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hB0 : 0 < volume B)
    (hAfin : volume A < ∞) (hBfin : volume B < ∞)
    (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f) (hgm : Measurable g)
    (hAB : MapsTo f A B) (hBA : MapsTo g B A)
    (hgf : LeftInvOn g f A) (hfg : LeftInvOn f g B)
    (hLf : LipschitzOnWith K f A) (hLg : LipschitzOnWith L g B)
    (hM : 0 ≤ M)
    (hDer : ∀ x ∈ A, (∑ i : Fin d, vecNormSq (fderiv ℝ f x (basisVec i))) ≤ M)
    (hC : 0 ≤ C)
    (hP : ∀ v : H1Function A, (∫ x in A, (v x - integralAverage A v) ^ 2) ≤
      C * ∫ x in A, vecNormSq (v.grad x))
    (u : H1Function B) :
    (∫ x in B, (u x - integralAverage B u) ^ 2) ≤
      ((K : ℝ) ^ d * C * M * (L : ℝ) ^ d) * ∫ x in B, vecNormSq (u.grad x) := by
  have hcoord (x : Vec d) (hx : x ∈ A) (i j : Fin d) :
      |(fderiv ℝ f x (basisVec i)) j| ≤ Real.sqrt M := by
    apply Real.abs_le_sqrt
    refine (sq_apply_le_vecNormSq _ _).trans ?_
    exact (Finset.single_le_sum
      (f := fun i => vecNormSq (fderiv ℝ f x (basisVec i)))
      (fun _ _ => vecNormSq_nonneg _) (Finset.mem_univ i)).trans (hDer x hx)
  let v := pullbackH1 hA hB hf hfm hAB hgf hLg (Real.sqrt_nonneg M) hcoord u
  let c := integralAverage A v
  let a := fun x => (v x - c) ^ 2
  let b := fun x => vecNormSq (u.grad x)
  have ha : IntegrableOn a A := integrableOn_sq_sub_const v Subset.rfl hAfin c
  have hb : IntegrableOn b B := integrableOn_vecNormSq_of_memVectorL2On u.gradMemL2
  have hvE : IntegrableOn (fun x => vecNormSq (v.grad x)) A :=
    integrableOn_vecNormSq_of_memVectorL2On v.gradMemL2
  have hmap := map_volume_restrict_le_of_inverse hfm hAB hgf hLg
  have hbcomp : IntegrableOn (b ∘ f) A :=
    ((hb.smul_measure (c := (L : ℝ≥0∞) ^ d) (by finiteness)).mono_measure hmap)
      |>.comp_aemeasurable hfm.aemeasurable
  have hva : (∫ x in B, (u x - c) ^ 2) = ∫ x in B, a (g x) := by
    refine setIntegral_congr_fun hB.measurableSet fun x hx => ?_
    change (u x - c) ^ 2 = (u (f (g x)) - c) ^ 2
    rw [hfg hx]
  have hept (x : Vec d) (hx : x ∈ A) : vecNormSq (v.grad x) ≤ M * b (f x) := by
    exact (vecNormSq_pullbackGradient_le f u.grad x).trans
      (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hDer x hx) (vecNormSq_nonneg _))
  have hE : (∫ x in A, vecNormSq (v.grad x)) ≤ M * (L : ℝ) ^ d * ∫ x in B, b x := by
    calc
      _ ≤ ∫ x in A, M * b (f x) :=
        setIntegral_mono_on hvE (hbcomp.const_mul M) hA.measurableSet hept
      _ = M * ∫ x in A, b (f x) := integral_const_mul _ _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_comp_le_of_inverse hfm hAB hgf hLg hb (fun _ => vecNormSq_nonneg _)) hM
  calc
    _ ≤ ∫ x in B, (u x - c) ^ 2 :=
      setIntegral_sq_sub_integralAverage_le u.memL2 hB0 hBfin c
    _ ≤ (K : ℝ) ^ d * ∫ x in A, a x := by
      rw [hva]
      exact setIntegral_comp_le_of_inverse hgm hBA hfg hLf ha (fun _ => sq_nonneg _)
    _ ≤ (K : ℝ) ^ d * (C * ∫ x in A, vecNormSq (v.grad x)) :=
      mul_le_mul_of_nonneg_left (hP v) (by positivity)
    _ ≤ _ := by
      calc
        _ ≤ (K : ℝ) ^ d * (C * (M * (L : ℝ) ^ d * ∫ x in B, b x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hC) (by positivity)
        _ = _ := by ring

end IsotropicDrift.Foundations.Poincare
