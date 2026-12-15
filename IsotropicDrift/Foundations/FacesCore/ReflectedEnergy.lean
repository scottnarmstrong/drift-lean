/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.ReflectionData
public import PDEFoundation.Measure.NormalizedLp
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.Mean
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exterior energy after reflection

The unweighted `L²` estimate in Section 8. Each reflected
exterior contributes at most the original energy plus the cost of `wᵃ`.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- The normalized exterior `L²` norm on `3Q`, in terms of the exterior
energy on `Q` and the uniform trial-gradient bound. -/
theorem faceReflected_exteriorMeanNorm_le {y : Vec d} {h B E : ℝ} (hh : 0 < h)
    {K : Set (Vec d)} (hK : MeasurableSet K) (hKQ : K ⊆ cube y h)
    (u v w : H1Function (cube y h)) (U : H1Function (cube y (3 * h)))
    (hU : ∀ ε, ∀ x ∈ faceTile y h ε, let z := reflectPoint y h ε x
      U.grad x = faceTileMatrix ε *ᵥ (if faceTileParity ε = 1 then
        u.grad z - (1 / 2 : ℝ) • w.grad z else -v.grad z + (1 / 2 : ℝ) • w.grad z))
    (hw : ∀ᵐ x ∂volumeOn (cube y h), vecEuclideanNorm (w.grad x) ≤ B)
    (he : (∫ x in cube y h \ K, vecNormSq (u.grad x) + vecNormSq (v.grad x)) ≤ volume.real (cube y h) * E) :
    eLpMeanNormOn (cube y (3 * h)) 2
      ((faceReflectedSet y h K)ᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))) ≤
        ENNReal.ofReal (Real.sqrt (2 * E + B ^ 2 / 2)) := by
  let Q := cube y h
  let Q3 := cube y (3 * h)
  let D := faceReflectedSet y h K
  let f : Vec d → ℝ := Dᶜ.indicator (fun x => vecEuclideanNorm (U.grad x))
  let R : Vec d → ℝ := Kᶜ.indicator (fun x => vecNormSq (u.grad x) + vecNormSq (v.grad x))
  have hD := measurableSet_faceReflectedSet y h hK
  have hV := PoincareForms.volume_cube_pos y (show 0 < 3 * h by positivity)
  have hVtop := PoincareForms.volume_cube_lt_top y (show 0 < 3 * h by positivity)
  have hf : MemLp f 2 (normalizedVolumeOn Q3) :=
    memLp_normalizedVolumeOn_of_memLpOn (U.gradMemL2.memLp_vecEuclideanNorm.indicator hD.compl) hV
  have hfi : Integrable (fun x => f x ^ 2) (volumeOn Q3) := by
    have ht := (integrableOn_vecNormSq_of_memVectorL2On U.gradMemL2).indicator hD.compl
    refine ht.congr (Eventually.of_forall fun x => ?_)
    change Dᶜ.indicator (fun x => vecNormSq (U.grad x)) x = f x ^ 2
    by_cases hx : x ∈ Dᶜ
    · rw [show f x = vecEuclideanNorm (U.grad x) from indicator_of_mem hx _, indicator_of_mem hx,
        vecEuclideanNorm_sq]
    · rw [show f x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hR : Integrable R (volumeOn Q) :=
    ((integrableOn_vecNormSq_of_memVectorL2On u.gradMemL2).add
      (integrableOn_vecNormSq_of_memVectorL2On v.gradMemL2)).indicator hK.compl
  have hRi : (∫ x in Q, R x) ≤ volume.real Q * E := by
    change (∫ x, Kᶜ.indicator (fun x => vecNormSq (u.grad x) + vecNormSq (v.grad x)) x ∂volumeOn Q) ≤ _
    rw [integral_indicator hK.compl, volumeOn, Measure.restrict_restrict hK.compl, inter_comm]
    exact he
  have hpt (ε : Fin d → SignType) : ∀ᵐ x ∂volumeOn Q,
      f (reflectPoint y h ε x) ^ 2 ≤ 2 * R x + B ^ 2 / 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (PoincareForms.isOpen_cube y h).measurableSet, hw] with
      x hx hgw
    let z := reflectPoint y h ε x
    have hz : z ∈ faceTile y h ε := reflectPoint_image_cube y h ε hx
    have hmem := mem_faceReflectedSet_iff hh hKQ ε hz
    rw [reflectPoint_involutive] at hmem
    by_cases hk : x ∈ K
    · change f z ^ 2 ≤ _
      rw [show f z = 0 from indicator_of_notMem (show z ∉ Dᶜ from fun hd => hd (hmem.mpr hk)) _,
        show R x = 0 from indicator_of_notMem (show x ∉ Kᶜ from fun hd => hd hk) _]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
      positivity
    · have hnot : z ∉ D := mt hmem.mp hk
      change f z ^ 2 ≤ _
      rw [show f z = vecEuclideanNorm (U.grad z) from indicator_of_mem hnot _,
        vecEuclideanNorm_sq, hU ε z hz, vecNormSq_faceTileMatrix, reflectPoint_involutive,
        show R x = vecNormSq (u.grad x) + vecNormSq (v.grad x) from indicator_of_mem hk _]
      have hW : vecNormSq (w.grad x) ≤ B ^ 2 := by
        rw [← vecEuclideanNorm_sq]
        exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hgw 2
      have h₁ := vecNormSq_nonneg (u.grad x)
      have h₂ := vecNormSq_nonneg (v.grad x)
      split_ifs
      · have hT := vecNormSq_sub_le (u.grad x) ((1 / 2 : ℝ) • w.grad x)
        rw [vecNormSq_smul] at hT
        linarith only [hT, hW, h₂]
      · have hT := vecNormSq_sub_le ((1 / 2 : ℝ) • w.grad x) (v.grad x)
        rw [vecNormSq_smul] at hT
        have eq : -v.grad x + (1 / 2 : ℝ) • w.grad x = (1 / 2 : ℝ) • w.grad x - v.grad x := by abel
        rw [eq]
        linarith only [hT, hW, h₁]
  have hsum := restrict_threeCube_eq_sum_tiles y hh
  have hI (ε : Fin d → SignType) :
      (∫ x in faceTile y h ε, f x ^ 2) ≤ volume.real Q * (2 * E + B ^ 2 / 2) := by
    have : IsFiniteMeasure (volumeOn Q) := isFiniteMeasure_restrict.mpr
      (PoincareForms.volume_cube_lt_top y hh).ne
    have hvol := (measurePreserving_reflectPoint_cube y h ε)
    have hf' := (hfi.mono_measure (Measure.restrict_mono_set volume (faceTile_subset_threeCube y hh ε)))
    rw [← hvol.integral_comp (reflectPoint_measurableEmbedding y h ε) (fun x => f x ^ 2)]
    refine (integral_mono_ae (hvol.integrable_comp_of_integrable hf')
      ((hR.const_mul 2).add (integrable_const (B ^ 2 / 2))) (hpt ε)).trans ?_
    change (∫ x, 2 * R x + B ^ 2 / 2 ∂volumeOn Q) ≤ _
    rw [integral_add (hR.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul, volumeOn, measureReal_def, Measure.restrict_apply_univ]
    change 2 * (∫ x in Q, R x) + volume.real Q * (B ^ 2 / 2) ≤ _
    have hk := mul_le_mul_of_nonneg_left hRi (show (0 : ℝ) ≤ 2 by norm_num)
    linarith only [hk, show 2 * (volume.real Q * E) + volume.real Q * (B ^ 2 / 2) =
      volume.real Q * (2 * E + B ^ 2 / 2) by ring]
  have hi : (∫ x in Q3, f x ^ 2) ≤ volume.real Q3 * (2 * E + B ^ 2 / 2) := by
    change (∫ x, f x ^ 2 ∂volumeOn Q3) ≤ _
    have hf' := hfi
    rw [hsum] at hf' ⊢
    rw [integral_sum_measure hf', tsum_fintype]
    refine (Finset.sum_le_sum fun ε _ => hI ε).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card SignType = 3 by decide, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hvol : (3 : ℝ) ^ d * volume.real Q = volume.real Q3 := by
      change (3 : ℝ) ^ d * (volume (cube y h)).toReal = (volume (cube y (3 * h))).toReal
      rw [PoincareForms.volume_cube y hh, ENNReal.toReal_ofReal (pow_nonneg hh.le _),
        PoincareForms.volume_cube y (show 0 < 3 * h by positivity),
        ENNReal.toReal_ofReal (by positivity), mul_pow]
    rw [← hvol, mul_assoc]
  have havg : (eLpNorm f 2 (normalizedVolumeOn Q3)).toReal ^ 2 ≤ 2 * E + B ^ 2 / 2 := by
    rw [toReal_eLpNorm_two_sq_eq_integral_sq hf, integral_normalizedVolumeOn_eq_integralAverage,
      integralAverage]
    have hV' : 0 < volume.real Q3 := ENNReal.toReal_pos hV.ne' hVtop.ne
    change (volume.real Q3)⁻¹ * (∫ x in Q3, f x ^ 2) ≤ _
    rw [inv_mul_eq_div, div_le_iff₀ hV']
    exact hi.trans_eq (mul_comm _ _)
  have hreal := Real.sqrt_le_sqrt havg
  rw [Real.sqrt_sq ENNReal.toReal_nonneg] at hreal
  have hnorm := hf.eLpNorm_lt_top.ne
  change eLpNorm f 2 (normalizedVolumeOn Q3) ≤ _
  rw [← ENNReal.ofReal_toReal hnorm]
  exact ENNReal.ofReal_le_ofReal hreal

end IsotropicDrift.Foundations.FacesCore
