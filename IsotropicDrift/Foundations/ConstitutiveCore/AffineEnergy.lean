/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Algebra
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentComponentBound
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.ConstitutiveCore.FaceEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# Energy tested against the affine free lift

Testing with `V - G` moves the pairing to the exterior of the filling
plateaux, where the flux is controlled by the energy (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)}

private theorem toReal_vecLpNorm_two_eq {a : Vec d → Vec d} (ha : MemVectorL2On U a) :
    (vecLpNorm 2 U a).toReal = Real.sqrt (∫ x in U, vecNormSq (a x)) := by
  rw [← Real.sqrt_sq (show 0 ≤ (vecLpNorm 2 U a).toReal from ENNReal.toReal_nonneg)]
  congr 1
  have he := toReal_eLpNorm_two_sq_eq_integral_sq ha.memLp_vecEuclideanNorm
  simpa only [vecLpNorm, vecEuclideanNorm_sq] using he

/-- The factor-three energy bound of Section 11 for an unforced comparison whose
datum gradient vanishes on the plateaux. All norms are unnormalized. -/
theorem affineFreeFill_energy_le (hH : IsAdmissibleHierarchy p.S N H)
    {c : Vec d → Mat d} (G V : H1Function U)
    (hz : IsW10pIn 2 U (V - G).toFun (V - G).grad)
    (hG : G.grad =ᵐ[volume.restrict (U ∩ fillBalls H 3.20)] 0)
    (hclose : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff))
    (hpos : ∀ᵐ x ∂volume.restrict U,
      0 ≤ vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
    (hq : MemVectorL2On U (fun x => matVecMul (c x) (V.grad x)))
    (hEq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (matVecMul (c x) (V.grad x)) (φ.grad x) = 0) :
    Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) ≤
      3 * (vecLpNorm 2 U G.grad).toReal := by
  let B := fillBalls H 3.20
  let E := U \ B
  let q := fun x => matVecMul (c x) (V.grad x)
  let e := fun x => vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))
  have heq : ∀ x, e x = vecDot (q x) (V.grad x) := fun x =>
    (vecDot_symmPart_matVecMul _ _).trans (vecDot_comm _ _)
  have heI : IntegrableOn e U :=
    (integrableOn_vecDot_of_memVectorL2On hq V.gradMemL2).congr (Eventually.of_forall fun x => (heq x).symm)
  obtain ⟨w, _, hw⟩ := exists_h10_of_isW10pIn hz
  have hw' : ∀ᵐ x ∂volume.restrict U, w.grad x = V.grad x - G.grad x :=
    hw.mono fun x hx => hx
  have hp := hEq w
  change (∫ x in U, vecDot (q x) (w.grad x)) = 0 at hp
  have hchange : (∫ x in U, vecDot (q x) (w.grad x)) =
      ∫ x in U, e x - vecDot (q x) (G.grad x) := by
    apply integral_congr_ae
    filter_upwards [hw'] with x hx
    rw [hx, heq]
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hchange, integral_sub heI (integrableOn_vecDot_of_memVectorL2On hq G.gradMemL2), sub_eq_zero] at hp
  have hB : MeasurableSet B := (isOpen_biUnion fun β _ => isOpen_eBall β.center _).measurableSet
  have hzero : (∫ x in U ∩ B, vecDot (q x) (G.grad x)) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hG] with x hx
    rw [hx]
    simp only [vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hInt : (∫ x in U, e x) = ∫ x in E, vecDot (q x) (G.grad x) := by
    rw [hp, ← integral_inter_add_sdiff hB (integrableOn_vecDot_of_memVectorL2On hq G.gradMemL2),
      hzero, zero_add]
  have hsub : E ⊆ U := sdiff_subset
  have hsubB : E ⊆ U \ ballUnion 1.60 H :=
    sdiff_subset_sdiff_right (badRegion_subset_fillPlateaux hH)
  have hqE : MemVectorL2On E q := fun i =>
    (hq i).mono_measure (Measure.restrict_mono_set volume hsub)
  have hGE : MemVectorL2On E G.grad := fun i =>
    (G.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume hsub)
  have hc : ∀ᵐ x ∂volume.restrict E, OpNormLe (c x - 1) (2 * p.K.cEff) :=
    ae_mono (Measure.restrict_mono_set volume hsubB) hclose
  have hqE' : (∫ x in E, vecNormSq (q x)) ≤ 8 * ∫ x in U, e x := by
    calc
      _ ≤ ∫ x in E, 8 * e x := by
        apply integral_mono_ae (integrableOn_vecNormSq_of_memVectorL2On hqE)
          ((heI.mono_set hsub).const_mul 8)
        exact hc.mono fun x hx => vecNormSq_flux_le_8_mul_energy
          (fun v => (hx v).trans (mul_le_mul_of_nonneg_right
            (by linarith only [p.K.cEff_le]) (vecEuclideanNorm_nonneg v))) _
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set heI hpos (Eventually.of_forall hsub)) (by norm_num)
  have hGc : (∫ x in E, vecNormSq (G.grad x)) ≤ ∫ x in U, vecNormSq (G.grad x) :=
    setIntegral_mono_set (integrableOn_vecNormSq_of_memVectorL2On G.gradMemL2)
      (Eventually.of_forall fun _ => vecNormSq_nonneg _) (Eventually.of_forall hsub)
  let A := ∫ x in U, e x
  have hA : 0 ≤ A := integral_nonneg_of_ae hpos
  have hbound : A ≤ 3 * Real.sqrt A * (vecLpNorm 2 U G.grad).toReal := calc
    A ≤ |∫ x in E, vecDot (q x) (G.grad x)| := hInt.le.trans (le_abs_self _)
    _ ≤ Real.sqrt (∫ x in E, vecNormSq (q x)) * Real.sqrt (∫ x in E, vecNormSq (G.grad x)) :=
      abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul hqE hGE
    _ ≤ (3 * Real.sqrt A) * (vecLpNorm 2 U G.grad).toReal := by
      apply mul_le_mul _ _ (Real.sqrt_nonneg _) (by positivity)
      · refine (Real.sqrt_le_sqrt hqE').trans ?_
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
      · rw [toReal_vecLpNorm_two_eq G.gradMemL2]
        exact Real.sqrt_le_sqrt hGc
  change Real.sqrt A ≤ _
  rcases hA.eq_or_lt with hA₀ | hA₀
  · rw [← hA₀, Real.sqrt_zero]
    positivity
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hA₀)
    rw [← pow_two, Real.sq_sqrt hA]
    exact hbound.trans_eq (by ring)

/-- A pointwise vector bound yields the corresponding unnormalized
gradient norm with the square root of the volume (Section 11). -/
theorem vecLpNorm_two_toReal_le_const_mul_sqrt_volume {D : Vec d → Vec d} {L : ℝ}
    (hD : MemVectorL2On U D) (hUb : Bornology.IsBounded U)
    (hL : 0 ≤ L) (hb : ∀ᵐ x ∂volume.restrict U, vecEuclideanNorm (D x) ≤ L) :
    (vecLpNorm 2 U D).toReal ≤ L * Real.sqrt (volume.real U) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hs : ∀ᵐ x ∂volume.restrict U, vecNormSq (D x) ≤ L ^ 2 := hb.mono fun x hx => by
    rw [← vecEuclideanNorm_sq]
    exact (sq_le_sq₀ (vecEuclideanNorm_nonneg _) hL).mpr hx
  rw [toReal_vecLpNorm_two_eq hD, ← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg L)]
  apply Real.sqrt_le_sqrt
  refine (integral_mono_ae (integrableOn_vecNormSq_of_memVectorL2On hD) (integrable_const _) hs).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

end IsotropicDrift.Foundations.ConstitutiveCore
