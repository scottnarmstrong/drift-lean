/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.VectorMeanRestriction
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The retained-cube mean and oscillation pairing

The paper, Section 15.
-/

public section

open MeasureTheory Set PDE Function

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {Q : Set (Vec d)}

private theorem setIntegral_vecDot_const_right {J : Vec d → Vec d} (hJ : MemVectorL2On Q J)
    (hQ₀ : 0 < volume Q) (hQ₁ : volume Q < ⊤) (v : Vec d) :
    (∫ x in Q, vecDot (J x) v) = volume.real Q * vecDot (vectorIntegralAverage Q J) v := by
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ₁.ne
  have hm : 0 < volume.real Q := ENNReal.toReal_pos hQ₀.ne' hQ₁.ne
  unfold vecDot
  rw [integral_finsetSum _ (fun i _ => ((hJ i).integrable (by norm_num)).mul_const _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const]
  change (∫ x in Q, J x i) * v i = volume.real Q * (integralAverage Q (fun x => J x i) * v i)
  unfold integralAverage
  change (∫ x in Q, J x i) * v i =
    volume.real Q * ((volume.real Q)⁻¹ * (∫ x in Q, J x i) * v i)
  rw [← mul_assoc (volume.real Q), ← mul_assoc (volume.real Q),
    mul_inv_cancel₀ hm.ne', one_mul]

private theorem sqrt_volume_mul_mean_le {G : Vec d → Vec d} (hG : MemVectorL2On Q G)
    (hQ₀ : 0 < volume Q) (hQ₁ : volume Q < ⊤) :
    Real.sqrt (volume.real Q * vecNormSq (vectorIntegralAverage Q G)) ≤
      Real.sqrt (∫ x in Q, vecNormSq (G x)) := by
  have h := vecEuclideanNorm_vectorIntegralAverage_le_sqrt_integralAverage_vecNormSq hG hQ₀ hQ₁
  have hm : 0 < volume.real Q := ENNReal.toReal_pos hQ₀.ne' hQ₁.ne
  rw [Real.sqrt_mul hm.le]
  change Real.sqrt (volume.real Q) * vecEuclideanNorm (vectorIntegralAverage Q G) ≤ _
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_integralAverage_vecNormSq_eq]
  change Real.sqrt (volume.real Q) * (Real.sqrt (∫ x in Q, vecNormSq (G x)) /
    Real.sqrt (volume.real Q)) = _
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hm).ne'

private theorem abs_mean_pair_le {J G : Vec d → Vec d}
    (hJ : MemVectorL2On Q J) (hG : MemVectorL2On Q G)
    (hQ₀ : 0 < volume Q) (hQ₁ : volume Q < ⊤) :
    |∫ x in Q, vecDot (J x) (vectorIntegralAverage Q G)| ≤
      Real.sqrt (volume.real Q * vecNormSq (vectorIntegralAverage Q J)) *
        Real.sqrt (∫ x in Q, vecNormSq (G x)) := by
  have hm : 0 ≤ volume.real Q := ENNReal.toReal_nonneg
  rw [setIntegral_vecDot_const_right hJ hQ₀ hQ₁, abs_mul, abs_of_nonneg hm]
  refine (mul_le_mul_of_nonneg_left (abs_vecDot_le_vecEuclideanNorm_mul _ _) hm).trans ?_
  have he : volume.real Q * (vecEuclideanNorm (vectorIntegralAverage Q J) *
        vecEuclideanNorm (vectorIntegralAverage Q G)) =
      Real.sqrt (volume.real Q * vecNormSq (vectorIntegralAverage Q J)) *
        Real.sqrt (volume.real Q * vecNormSq (vectorIntegralAverage Q G)) := by
    rw [Real.sqrt_mul hm, Real.sqrt_mul hm]
    change volume.real Q * (_ * _) =
      (Real.sqrt (volume.real Q) * vecEuclideanNorm (vectorIntegralAverage Q J)) *
        (Real.sqrt (volume.real Q) * vecEuclideanNorm (vectorIntegralAverage Q G))
    calc
      _ = (Real.sqrt (volume.real Q) * Real.sqrt (volume.real Q)) *
          (vecEuclideanNorm (vectorIntegralAverage Q J) * vecEuclideanNorm (vectorIntegralAverage Q G)) := by
        rw [← pow_two, Real.sq_sqrt hm]
      _ = _ := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (sqrt_volume_mul_mean_le hG hQ₀ hQ₁) (Real.sqrt_nonneg _)

private theorem abs_pair_le_mean_add_oscillation {J G : Vec d → Vec d}
    (hJ : MemVectorL2On Q J) (hG : MemVectorL2On Q G)
    (hQ₀ : 0 < volume Q) (hQ₁ : volume Q < ⊤) :
    |∫ x in Q, vecDot (J x) (G x)| ≤
      Real.sqrt (volume.real Q * vecNormSq (vectorIntegralAverage Q J)) *
        Real.sqrt (∫ x in Q, vecNormSq (G x)) +
      Real.sqrt (∫ x in Q, vecNormSq (J x)) *
        Real.sqrt (∫ x in Q, vecNormSq (G x - vectorIntegralAverage Q G)) := by
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ₁.ne
  let m := vectorIntegralAverage Q G
  have hm : MemVectorL2On Q (fun _ => m) := fun i => memLp_const (m i)
  have hGc : MemVectorL2On Q (fun x => G x - m) := memVectorL2On_sub_const hG hQ₁ m
  have he : (∫ x in Q, vecDot (J x) (G x)) =
      (∫ x in Q, vecDot (J x) m) + ∫ x in Q, vecDot (J x) (G x - m) := by
    rw [← integral_add (integrableOn_vecDot_of_memVectorL2On hJ hm)
      (integrableOn_vecDot_of_memVectorL2On hJ hGc)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change J x ⬝ᵥ G x = J x ⬝ᵥ m + J x ⬝ᵥ (G x - m)
      rw [dotProduct_sub, add_sub_cancel]
  rw [he]
  exact (abs_add_le ..).trans (add_le_add (abs_mean_pair_le hJ hG hQ₀ hQ₁)
    (abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul hJ hGc))

/-- The retained-cube current pairing splits into its signed means and the
oscillation of the test gradient, Section 15.
The cubes are disjoint and the norms are the raw L² norms. -/
theorem abs_setIntegral_vecDot_le_signed_means_add_oscillation
    {ι : Type*} [Fintype ι] (Q : ι → Set (Vec d)) (hQ : ∀ i, MeasurableSet (Q i))
    (hdisj : Pairwise (Disjoint on Q)) (hvol₀ : ∀ i, 0 < volume (Q i))
    (hvol₁ : ∀ i, volume (Q i) < ⊤) {J G : Vec d → Vec d}
    (hJ : MemVectorL2On (⋃ i, Q i) J) (hG : MemVectorL2On (⋃ i, Q i) G) :
    |∫ x in ⋃ i, Q i, vecDot (J x) (G x)| ≤
      Real.sqrt (∑ i, volume.real (Q i) * vecNormSq (vectorIntegralAverage (Q i) J)) *
        Real.sqrt (∫ x in ⋃ i, Q i, vecNormSq (G x)) +
      Real.sqrt (∫ x in ⋃ i, Q i, vecNormSq (J x)) *
        Real.sqrt (∑ i, ∫ x in Q i, vecNormSq (G x - vectorIntegralAverage (Q i) G)) := by
  classical
  have hJloc (i : ι) : MemVectorL2On (Q i) J :=
    fun j => (hJ j).mono_measure (Measure.restrict_mono_set volume (subset_iUnion Q i))
  have hGloc (i : ι) : MemVectorL2On (Q i) G :=
    fun j => (hG j).mono_measure (Measure.restrict_mono_set volume (subset_iUnion Q i))
  have hsum (f : Vec d → ℝ) (hf : IntegrableOn f (⋃ i, Q i)) :
      (∫ x in ⋃ i, Q i, f x) = ∑ i, ∫ x in Q i, f x :=
    integral_iUnion_fintype hQ hdisj (fun i => hf.mono_set (subset_iUnion Q i))
  rw [hsum _ (integrableOn_vecDot_of_memVectorL2On hJ hG),
    hsum _ (integrableOn_vecNormSq_of_memVectorL2On hJ),
    hsum _ (integrableOn_vecNormSq_of_memVectorL2On hG)]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_pair_le_mean_add_oscillation (hJloc i) (hGloc i)
    (hvol₀ i) (hvol₁ i)).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · exact Real.sum_sqrt_mul_sqrt_le _
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (vecNormSq_nonneg _))
      (fun _ => integral_nonneg fun _ => vecNormSq_nonneg _)
  · exact Real.sum_sqrt_mul_sqrt_le _
      (fun _ => integral_nonneg fun _ => vecNormSq_nonneg _)
      (fun _ => integral_nonneg fun _ => vecNormSq_nonneg _)

end IsotropicDrift.Foundations.DirichletCore
