/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.DirichletCore.RetainedPairing
import IsotropicDrift.Foundations.DirichletCore.CubeOscillation
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The quantitative pairing on the retained cubes

The paper, Section 15.
-/

public section

open Set Function MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U E : Set (Vec d)}

/-- Subtracting the mean of the Poisson gradient on each retained cube
bounds their contribution as in Section 15. The right side is the
signed-mean norm times the gradient norm plus the side length times the
current norm and the Hessian norm. -/
theorem abs_setIntegral_retained_pairing_le {ι : Type*} [Fintype ι]
    (z : ι → Vec d) {l : ℝ} (hl : 0 < l)
    (hdisj : Pairwise (Disjoint on fun i => cube (z i) l))
    (hQ : ∀ i, cube (z i) l ⊆ E) (hEU : E ⊆ U)
    {J : Vec d → Vec d} (hJ : MemVectorL2On E J)
    (g : Fin d → H1Function U) :
    let Q := fun i => cube (z i) l
    let G := fun x i => (g i).toFun x
    |∫ x in ⋃ i, Q i, vecDot (J x) (G x)| ≤
      Real.sqrt (∑ i, l ^ d * vecNormSq (⨍ x in Q i, J x)) *
        Real.sqrt (∫ x in U, vecNormSq (G x)) +
      (2 : ℝ) ^ d * (Real.sqrt d * l) * Real.sqrt (∫ x in E, vecNormSq (J x)) *
        Real.sqrt (∑ j : Fin d, ∫ x in U, vecNormSq ((g j).grad x)) := by
  classical
  intro Q G
  let A := ⋃ i, Q i
  let K := (2 : ℝ) ^ d * (Real.sqrt d * l)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hAE : A ⊆ E := iUnion_subset hQ
  have hAU := hAE.trans hEU
  have hJ' : MemVectorL2On A J :=
    fun j => (hJ j).mono_measure (Measure.restrict_mono_set volume hAE)
  have hG : MemVectorL2On U G := fun j => (g j).memL2
  have hG' : MemVectorL2On A G :=
    fun j => (hG j).mono_measure (Measure.restrict_mono_set volume hAU)
  have hO (i : ι) := PoincareForms.isOpen_cube (z i) l
  have htop (i : ι) := PoincareForms.volume_cube_lt_top (z i) hl
  have hPos (i : ι) := PoincareForms.volume_cube_pos (z i) hl
  have h := abs_setIntegral_vecDot_le_signed_means_add_oscillation Q
    (fun i => (hO i).measurableSet) hdisj hPos htop hJ' hG'
  have hmeans (i : ι) : vectorIntegralAverage (Q i) J = ⨍ x in Q i, J x :=
    vectorIntegralAverage_eq_setAverage (htop i).ne fun j =>
      (hJ j).mono_measure (Measure.restrict_mono_set volume (hQ i))
  have hvol (i : ι) : volume.real (Q i) = l ^ d := by
    rw [measureReal_def, show Q i = cube (z i) l from rfl, PoincareForms.volume_cube _ hl,
      ENNReal.toReal_ofReal (pow_nonneg hl.le _)]
  simp only [hmeans, hvol] at h
  have hJ₂ : (∫ x in A, vecNormSq (J x)) ≤ ∫ x in E, vecNormSq (J x) :=
    setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On hJ)
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _) hAE.eventuallyLE
  have hG₂ : (∫ x in A, vecNormSq (G x)) ≤ ∫ x in U, vecNormSq (G x) :=
    setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On hG)
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _) hAU.eventuallyLE
  have hosc (i : ι) :
      (∫ x in Q i, vecNormSq (G x - vectorIntegralAverage (Q i) G)) ≤
        K ^ 2 * ∑ j, ∫ x in Q i, vecNormSq ((g j).grad x) := by
    have hh := setIntegral_vecNormSq_sub_mean_le (z i) hl (fun j =>
      (g j).restrict (hO i) ((hQ i).trans hEU))
    simpa only [H1Function.restrict_toFun, H1Function.restrict_grad] using hh
  have hCov (j : Fin d) : (∑ i, ∫ x in Q i, vecNormSq ((g j).grad x)) ≤
      ∫ x in U, vecNormSq ((g j).grad x) := by
    have hInt := integrableOn_vecNormSq_of_memVectorL2On (g j).gradMemL2
    rw [← integral_iUnion_fintype (fun i => (hO i).measurableSet) hdisj
      (fun i => hInt.mono_set ((hQ i).trans hEU))]
    exact setIntegral_mono_set hInt (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
      hAU.eventuallyLE
  have hOsc : (∑ i, ∫ x in Q i, vecNormSq (G x - vectorIntegralAverage (Q i) G)) ≤
      K ^ 2 * ∑ j, ∫ x in U, vecNormSq ((g j).grad x) := by
    refine (Finset.sum_le_sum fun i _ => hosc i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hCov j) (sq_nonneg _)
  have hJnorm := Real.sqrt_le_sqrt hJ₂
  have hGnorm := Real.sqrt_le_sqrt hG₂
  have hOscNorm := Real.sqrt_le_sqrt hOsc
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hOscNorm
  apply h.trans
  refine add_le_add (mul_le_mul_of_nonneg_left hGnorm (Real.sqrt_nonneg _)) ?_
  have hprod := mul_le_mul hJnorm hOscNorm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact hprod.trans_eq (by dsimp only [K]; ring)

end IsotropicDrift.Foundations.DirichletCore
