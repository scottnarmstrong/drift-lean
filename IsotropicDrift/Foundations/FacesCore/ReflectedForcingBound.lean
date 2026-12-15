/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.ReflectionData
public import PDEFoundation.Ambient.EllipticNormalization
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.ContractionClaim.Weights
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import PDEFoundation.Ambient.MatrixPerturbation
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The reflected forcing estimate

The forcing vanishes on the reflected inner obstacle and has a dimensional
bound after weighting by the inverse square root (Section 8).
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

private theorem half_elliptic_of_close {A : Mat d} {c : ℝ} (hc : 2 * c ≤ 1 / 8)
    (hA : IsMatrixPerturbationLE (2 * c) A 1) (ξ : Vec d) :
    (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart A) ξ) := by
  rw [vecDot_symmPart_matVecMul]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hc]) (vecNormSq_nonneg ξ)).trans
    (one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hA ξ)

private theorem norm_inverse_root_le {A : Mat d}
    (hA : ∀ ξ, (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart A) ξ)) (w : Vec d) :
    vecEuclideanNorm (matVecMul (ellipticNormalizer A) w) ≤ 2 * vecEuclideanNorm w := by
  let S := symmPart A
  let T := CFC.sqrt S
  have hS : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.2 (matTranspose_symmPart A)) fun ξ => by
      simp only [star_trivial]
      exact (mul_nonneg (by norm_num) (vecNormSq_nonneg ξ)).trans (hA ξ)
  have hu : IsUnit T := (CFC.isUnit_sqrt_iff S hS.nonneg).2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_symmPart (by norm_num : (0 : ℝ) < 1 / 2) hA))
  have hm := hA (T⁻¹ *ᵥ w)
  change (1 / 2 : ℝ) * vecNormSq (T⁻¹ *ᵥ w) ≤ (T⁻¹ *ᵥ w) ⬝ᵥ (S *ᵥ (T⁻¹ *ᵥ w)) at hm
  rw [← vecEuclideanNorm_sq_sqrt_mulVec hS, ← vecEuclideanNorm_sq,
    show CFC.sqrt S = T from rfl, mulVec_mulVec,
    mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hu), one_mulVec] at hm
  change vecEuclideanNorm (T⁻¹ *ᵥ w) ≤ 2 * vecEuclideanNorm w
  apply (pow_le_pow_iff_left₀ (vecEuclideanNorm_nonneg _) (mul_nonneg (by norm_num) (vecEuclideanNorm_nonneg _))
    (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow]
  linarith only [hm, sq_nonneg (vecEuclideanNorm w)]

/-- The two reflected forcing bounds and genuine `L^p` membership.
The norm on the coefficient acts on the native Euclidean vector carrier. -/
theorem faceReflectedForcing_bounds {y : Vec d} {h c B : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hε : 2 * c ≤ 1 / 8) {K : Set (Vec d)} (hK : MeasurableSet K) (hKQ : K ⊆ cube y h)
    {a : Vec d → Mat d} (ha : IsNearIdentityOff c (cube y h) K a)
    {G Y : Vec d → Vec d} (hG : MemVectorL2On (cube y h) G) (hY : MemVectorL2On (cube y h) Y)
    (hzero : ∀ᵐ x ∂volumeOn (cube y h), x ∈ K → G x = 0 ∧ Y x = 0)
    (hB : 0 ≤ B) (hbound : ∀ᵐ x ∂volumeOn (cube y h), vecEuclideanNorm (G x) + vecEuclideanNorm (Y x) ≤ B) :
    let Q3 := cube y (3 * h)
    let K' := faceReflectedSet y h K
    let F := faceReflectedForcing y h a G Y
    let a' := faceReflectedCoeff y h a
    (∀ p : ℝ≥0∞, MemLp (toHilbertVecField F) p (volumeOn Q3)) ∧
    (∀ᵐ x ∂volumeOn Q3, x ∈ K' → F x = 0) ∧
    (∀ᵐ x ∂volumeOn Q3, vecEuclideanNorm (matVecMul (ellipticNormalizer (a' x)) (F x)) ≤ 2 * B) := by
  dsimp only
  let Q := cube y h
  let Q3 := cube y (3 * h)
  let D := faceReflectedSet y h K
  let F := faceReflectedForcing y h a G Y
  let a' := faceReflectedCoeff y h a
  have hD := measurableSet_faceReflectedSet y h hK
  have hsum := restrict_threeCube_eq_sum_tiles y hh
  have hC : ∀ᵐ x ∂volumeOn Q, x ∉ K → IsMatrixPerturbationLE (2 * c) (a x) 1 := by
    apply (ae_restrict_iff' hK.compl).mp
    rw [volumeOn, Measure.restrict_restrict hK.compl, inter_comm]
    exact ha.2.2.2
  have hF (ε : Fin d → SignType) (x : Vec d) (hx : x ∈ faceTile y h ε) :
      F x = (1 / 2 : ℝ) • (faceTileMatrix ε *ᵥ (faceTileParity ε •
        (faceOrientedCoeff ε (a (reflectPoint y h ε x)) *ᵥ G (reflectPoint y h ε x)) -
        Y (reflectPoint y h ε x))) := onFaceTiles_apply y hh _ ε hx
  have hFb : ∀ᵐ x ∂volumeOn Q3, (x ∈ D → F x = 0) ∧ vecEuclideanNorm (F x) ≤ B := by
    rw [hsum, Measure.ae_sum_iff]
    intro ε
    have hmp := (measurePreserving_reflectPoint_tile y h ε).quasiMeasurePreserving
    filter_upwards [ae_restrict_mem (μ := volume) (faceTile_isOpen y h ε).measurableSet,
      hmp.ae hzero, hmp.ae hbound, hmp.ae hC] with x hx hz hb hcx
    let z := reflectPoint y h ε x
    have hKin := mem_faceReflectedSet_iff hh hKQ ε hx
    have hzero' (hk : x ∈ D) : F x = 0 := by
      rw [hF ε x hx, (hz (hKin.mp hk)).1, (hz (hKin.mp hk)).2]
      simp only [mulVec_zero, smul_zero, sub_zero]
    refine ⟨hzero', ?_⟩
    by_cases hk : x ∈ D
    · rw [hzero' hk, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]
      exact hB
    · have hcA := hcx (mt hKin.mpr hk)
      have hA (ξ : Vec d) : vecEuclideanNorm (matVecMul (a z) ξ) ≤ 2 * vecEuclideanNorm ξ :=
        (vecEuclideanNorm_matVecMul_le_one_add_delta_mul_of_isMatrixPerturbationLE hcA ξ).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hε]) (vecEuclideanNorm_nonneg _))
      have hO : vecEuclideanNorm (faceOrientedCoeff ε (a z) *ᵥ G z) ≤ 2 * vecEuclideanNorm (G z) := by
        unfold faceOrientedCoeff
        split_ifs
        · exact hA _
        · exact RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (by norm_num) hA _
      have hN (ξ : Vec d) : vecEuclideanNorm (faceTileMatrix ε *ᵥ ξ) = vecEuclideanNorm ξ := by
        unfold vecEuclideanNorm
        rw [vecNormSq_faceTileMatrix]
      have hπ : |faceTileParity ε| = 1 := by
        rcases faceTileParity_eq_one_or_neg_one ε with hp | hp <;> rw [hp] <;> norm_num
      rw [hF ε x hx, vecEuclideanNorm_smul, hN, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have ht := vecEuclideanNorm_add_le (faceTileParity ε • (faceOrientedCoeff ε (a z) *ᵥ G z)) (-Y z)
      rw [← sub_eq_add_neg, vecEuclideanNorm_smul, hπ, one_mul, vecEuclideanNorm_neg] at ht
      change vecEuclideanNorm (G z) + vecEuclideanNorm (Y z) ≤ B at hb
      have hy := vecEuclideanNorm_nonneg (Y z)
      change (1 / 2 : ℝ) * vecEuclideanNorm (faceTileParity ε • _ - Y z) ≤ B
      linarith only [ht, hb, hy, hO]
  have hfm : AEStronglyMeasurable F (volumeOn Q3) := by
    rw [hsum, aestronglyMeasurable_sum_measure_iff]
    intro ε
    have mp := (measurePreserving_reflectPoint_tile y h ε).quasiMeasurePreserving
    let z := reflectPoint y h ε
    have ha' : AEStronglyMeasurable (fun x => faceOrientedCoeff ε (a (z x))) (volumeOn (faceTile y h ε)) := by
      unfold faceOrientedCoeff
      split_ifs
      · exact ha.1.comp_quasiMeasurePreserving mp
      · exact (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha.1).comp_quasiMeasurePreserving mp
    have hg' := (memLp_pi_iff.mpr hG).aestronglyMeasurable.comp_quasiMeasurePreserving mp
    have hy' := (memLp_pi_iff.mpr hY).aestronglyMeasurable.comp_quasiMeasurePreserving mp
    have hm := ((continuous_fst.matrix_mulVec continuous_snd).comp_aestronglyMeasurable (ha'.prodMk hg'))
    have hc' : Continuous (fun v : Vec d => faceTileMatrix ε *ᵥ v) := continuous_const.matrix_mulVec continuous_id
    have hf := (hc'.comp_aestronglyMeasurable ((hm.const_smul (faceTileParity ε)).sub hy')).const_smul (1 / 2 : ℝ)
    apply hf.congr
    exact ae_restrict_of_forall_mem (faceTile_isOpen y h ε).measurableSet fun x hx => (hF ε x hx).symm
  have hft : IsFiniteMeasure (volumeOn Q3) :=
    isFiniteMeasure_restrict.mpr (PoincareForms.volume_cube_lt_top y (by positivity)).ne
  have hFmem (p : ℝ≥0∞) : MemLp (toHilbertVecField F) p (volumeOn Q3) := by
    apply gradMemLpOn_iff_memLp_toHilbertVecField.mp
    intro i
    apply MemLp.of_bound ((continuous_apply i).comp_aestronglyMeasurable hfm) B
    filter_upwards [hFb] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm _ _).trans hx.2
  refine ⟨hFmem, hFb.mono fun _ hx => hx.1, ?_⟩
  have haR := isNearIdentityOff_faceReflectedCoeff hh hc hK hKQ ha
  have hRc : ∀ᵐ x ∂volumeOn Q3, x ∉ D → IsMatrixPerturbationLE (2 * c) (a' x) 1 := by
    apply (ae_restrict_iff' hD.compl).mp
    rw [volumeOn, Measure.restrict_restrict hD.compl, inter_comm]
    exact haR.2.2.2
  change ∀ᵐ x ∂volumeOn Q3, vecEuclideanNorm (matVecMul (ellipticNormalizer (a' x)) (F x)) ≤ 2 * B
  filter_upwards [hFb, hRc] with x hx hxc
  by_cases hk : x ∈ D
  · rw [hx.1 hk, show matVecMul (ellipticNormalizer (a' x)) 0 = 0 from mulVec_zero _,
      (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]
    exact mul_nonneg (by norm_num) hB
  · exact (norm_inverse_root_le (half_elliptic_of_close hε (hxc hk)) (F x)).trans
      (mul_le_mul_of_nonneg_left hx.2 (by norm_num))

end IsotropicDrift.Foundations.FacesCore
