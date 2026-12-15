/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CurrentSolution
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentCover
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingCutoff
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingWeights
import PDEFoundation.Ambient.MatrixPerturbation
import PDEFoundation.Ambient.EllipticNormalization

/-!
# The localized energy bound for the current representative

On an interior component the bad coefficient region lies in the
sampling plateaux and the source multiplier is at most the largest
relevant radius (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

/-- The energy density bounds the squared current where the coefficient
is within (1/8) of the identity (Section 11). -/
theorem vecNormSq_flux_le_8_mul_energy {c : Mat d} (hc : OpNormLe (c - 1) (1 / 8)) (v : Vec d) :
    vecNormSq (matVecMul c v) ≤ 8 * vecDot v (matVecMul (symmPart c) v) := by
  have h₁ := one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hc v
  rw [← vecDot_symmPart_matVecMul] at h₁
  have h₂ := vecEuclideanNorm_matVecMul_le_one_add_delta_mul_of_isMatrixPerturbationLE hc v
  have h₃ : vecEuclideanNorm (matVecMul c v) ≤ 2 * vecEuclideanNorm v :=
    h₂.trans (mul_le_mul_of_nonneg_right (by norm_num) (vecEuclideanNorm_nonneg _))
  have hn : vecNormSq (matVecMul c v) ≤ 4 * vecNormSq v := by
    have hs := sq_le_sq.mpr (show |vecEuclideanNorm (matVecMul c v)| ≤ |2 * vecEuclideanNorm v| by
      rwa [abs_of_nonneg (vecEuclideanNorm_nonneg _), abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (vecEuclideanNorm_nonneg v))])
    rw [mul_pow, vecEuclideanNorm_sq, vecEuclideanNorm_sq] at hs
    norm_num at hs
    exact hs
  linarith only [h₁, hn, vecNormSq_nonneg v]

private theorem badRegion_subset_flatK (hH : IsAdmissibleHierarchy p.S N H) {x : Vec d} :
    let C := connectedComponentIn (fillBalls H 10) x
    C ∩ ballUnion 1.60 H ⊆ flatK (sampLabel '' labelsInside H 10 C) (sampCutoff H) := by
  intro C y hy
  obtain ⟨β, hβ, hyβ⟩ := mem_iUnion₂.mp hy.2
  have hR := expanded_radius_pos hH hβ
  have hr := (hH.1.1 β hβ).1
  have hrad : (7 : ℝ) ≤ cRad d := by
    unfold cRad
    have hp : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [hp]
  have hmono : 1.60 * β.radius ≤ (1 / 4) * (cRad d * β.radius) := by
    have h := mul_le_mul_of_nonneg_right hrad hr.le
    linarith only [h, hr]
  have hp : y ∈ eBall β.center ((1 / 4) * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (y - β.center) < 1.60 * β.radius from hyβ).trans_le hmono
  have ht : y ∈ eBall β.center (10 * (cRad d * β.radius)) :=
    (show vecEuclideanNorm (y - β.center) < 1 / 4 * (cRad d * β.radius) from hp).trans
      (mul_lt_mul_of_pos_right (by norm_num) hR)
  have hm : β ∈ labelsInside H 10 C := by
    refine ⟨hβ, ?_⟩
    change eBall β.center (10 * (cRad d * β.radius)) ⊆ connectedComponentIn (fillBalls H 10) x
    rw [connectedComponentIn_eq hy.1]
    exact ball_subset_component (by norm_num) hH hβ ht
  exact mem_iUnion₂.mpr ⟨sampLabel β, mem_image_of_mem _ hm, sampCutoff_eq_one hH hβ hp⟩

/-- The component estimate in Section 11 before applying the exterior-energy
bound. The norms of the current, original flux, and source are unnormalized. -/
theorem current_component_norm_le
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep) {q : Vec d → Vec d} {f : Vec d → ℝ}
    (hq : VecMemLp 2 U q) (hf : MemLp f 2 (volume.restrict U))
    (hEq : ∀ φ : H10Function U, ∫ x in U, vecDot (q x) (φ.grad x) = ∫ x in U, f x * φ x)
    {x : Vec d} (hc : closure (connectedComponentIn (fillBalls H 10) x) ⊆ U) :
    let C := connectedComponentIn (fillBalls H 10) x
    let qhat := constitutiveQhat kit H U q f
    vecLpNorm 2 C qhat ≤ ENNReal.ofReal κ.C *
      (vecLpNorm 2 (C \ ballUnion 1.60 H) q + ENNReal.ofReal (uStar H U) *
        eLpNorm f 2 (volume.restrict C)) := by
  intro C qhat
  let S := sampLabel '' labelsInside H 10 C
  let K := flatK S (sampCutoff H)
  have hCU : C ⊆ U := subset_closure.trans hc
  have hCo : IsOpen C := (isOpen_biUnion fun β (_ : β ∈ H) =>
    isOpen_eBall β.center (10 * (cRad d * β.radius))).connectedComponentIn
  have hFb := sampCutoff_flatHyp hH hCo (hUb.subset hCU) hsupp
  have hu := uStar_nonneg (U := U) hH
  have hmax : ∀ β ∈ S, β.radius ≤ uStar H U := by
    rintro _ ⟨β, hβ, rfl⟩
    have hpos := expanded_radius_pos hH hβ.1
    have hm : β.center ∈ eBall β.center (10 * (cRad d * β.radius)) := by
      change vecEuclideanNorm (β.center - β.center) < _
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_pos (by norm_num) hpos
    have hu' := expanded_radius_le_uStar hH hβ.1 ⟨β.center, hm, hCU (hβ.2 hm)⟩
    change 3 / 4 * (cRad d * β.radius) ≤ _
    exact (mul_le_of_le_one_left hpos.le (by norm_num)).trans hu'
  have hΛ := flatLambda_continuous_nonneg_le hFb hu hmax
  have hfC := hf.mono_measure (Measure.restrict_mono_set volume hCU)
  obtain ⟨_, _, hEstimate⟩ := (hflat C S (sampCutoff H) hFb).1 q f
    ⟨fun i => (hq i).mono_measure (Measure.restrict_mono_set volume hCU),
      hfC, setIntegral_weak_current_restrict hU hCo hCU hEq⟩
  have hflatnorm := hEstimate C hCo.measurableSet Subset.rfl fun β hβ _ =>
    subset_closure.trans (hFb.2.2.1 β hβ).2
  have hsrc : eLpNorm (flatLambda S (sampCutoff H) * f) 2 (volume.restrict C) ≤
      ENNReal.ofReal (uStar H U) * eLpNorm f 2 (volume.restrict C) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hΛ.1.aestronglyMeasurable.mul hfC.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hΛ.2 x).1]
      exact mul_le_mul_of_nonneg_right (hΛ.2 x).2 (norm_nonneg _)
  have hOut : C \ K ⊆ C \ ballUnion 1.60 H := by
    rintro y ⟨hy, hn⟩
    exact ⟨hy, fun hyB => hn (badRegion_subset_flatK hH ⟨hy, hyB⟩)⟩
  have hmono : vecLpNorm 2 (C \ K) q ≤ vecLpNorm 2 (C \ ballUnion 1.60 H) q :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hOut)
  have hqHat : vecLpNorm 2 C qhat = vecLpNorm 2 C (kit.currentRep C S (sampCutoff H) q f) := by
    unfold vecLpNorm
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hCo.measurableSet] with y hy
    exact congrArg vecEuclideanNorm (constitutiveQhat_eqOn_component kit hc q f hy)
  rw [hqHat]
  exact hflatnorm.trans (mul_le_mul_right (add_le_add hmono hsrc) _)

end IsotropicDrift.Foundations.ConstitutiveCore
