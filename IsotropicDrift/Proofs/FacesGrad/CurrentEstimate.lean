/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Frozen.Defs.IsSolZero
public import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.ContractionClaim.SqrtPerturbation
import IsotropicDrift.Foundations.ContractionClaim.Weights
import Mathlib.Tactic.NoncommRing

/-! # Weighted error of a face trial current (Section 10) -/

public section

open MeasureTheory Set Matrix PDE
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace IsotropicDrift.Construction

open Foundations Foundations.ContractionClaim

variable {d : ℕ}

private theorem norm_sub_le (v w : Vec d) :
    vecEuclideanNorm (v - w) ≤ vecEuclideanNorm v + vecEuclideanNorm w := by
  simpa only [← sub_eq_add_neg, vecEuclideanNorm_neg] using vecEuclideanNorm_add_le v (-w)

private theorem normalizer_bounds {a : Mat d} {κ : ℝ} (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 8)
    (ha : MatOpNormLE (a - 1) κ) (hS : (symmPart a).PosDef) :
    MatOpNormLE (ellipticNormalizer a - 1) κ ∧ MatOpNormLE (ellipticNormalizer a) 2 := by
  let R := CFC.sqrt (symmPart a)
  let T := ellipticNormalizer a
  have hunit : IsUnit R := (CFC.isUnit_sqrt_iff (symmPart a) hS.posSemidef.nonneg).mpr hS.isUnit
  have hRT : R * T = 1 := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hRR : R * R = symmPart a := CFC.sqrt_mul_sqrt_self _
  have hab := matOpNormLE_sqrt_symmPart_sub_one hκ ha hS.posSemidef
  have hl (v : Vec d) : (1 - κ) * vecEuclideanNorm v ≤ vecEuclideanNorm (R *ᵥ v) := by
    have h := norm_sub_le (R *ᵥ v) ((R - 1) *ᵥ v)
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at h
    rw [sub_mul, one_mul]
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right (hab v) _))
  have hl' (v : Vec d) : (2 - κ) * vecEuclideanNorm v ≤ vecEuclideanNorm ((R + 1) *ᵥ v) := by
    have h := norm_sub_le ((R + 1) *ᵥ v) ((R - 1) *ᵥ v)
    rw [← sub_mulVec, show R + 1 - (R - 1) = (2 : ℝ) • (1 : Mat d) by module,
      smul_mulVec, one_mulVec] at h
    change vecEuclideanNorm ((2 : ℝ) • v) ≤ _ at h
    rw [vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    rw [sub_mul]
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add_right (hab v) _))
  have hProd : (R + 1) * R * (T - 1) = 1 - symmPart a := by
    rw [mul_assoc, mul_sub, hRT, mul_one, mul_sub, mul_one, ← hRR]
    noncomm_ring
  have hfactor : 1 ≤ (2 - κ) * (1 - κ) := by
    have h := mul_le_mul (show (3 / 2 : ℝ) ≤ 2 - κ by linarith only [hκ'])
      (show (3 / 4 : ℝ) ≤ 1 - κ by linarith only [hκ']) (by norm_num)
      (by linarith only [hκ'] : 0 ≤ 2 - κ)
    linarith only [h]
  obtain ⟨hlo, hhi⟩ := symmPart_bounds_of_sub_one ha
  have hsymm := opNormLE_sub_one_of_loewner hS.isHermitian hκ hlo hhi
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have h := (mul_le_mul_of_nonneg_left (hl ((T - 1) *ᵥ v))
      (by linarith only [hκ'] : 0 ≤ 2 - κ)).trans (hl' _)
    rw [← mul_assoc, mulVec_mulVec, mulVec_mulVec, hProd, show (1 : Mat d) - symmPart a = -(symmPart a - 1) by abel, neg_mulVec,
      vecEuclideanNorm_neg] at h
    exact (le_mul_of_one_le_left (vecEuclideanNorm_nonneg _) hfactor).trans (h.trans (hsymm v))
  · have h := hl (T *ᵥ v)
    rw [mulVec_mulVec, hRT, one_mulVec] at h
    have h' := (mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - κ by
      linarith only [hκ']) (vecEuclideanNorm_nonneg (T *ᵥ v))).trans h
    change vecEuclideanNorm (T *ᵥ v) ≤ _
    linarith only [h']

private theorem square_average_le {Q U : Set (Vec d)} (hU : MeasurableSet U) (hUQ : U ⊆ Q)
    (hQ₀ : volume Q ≠ 0) (hQtop : volume Q ≠ ⊤) {f : Vec d → ℝ} {a b θ : ℝ}
    (hf : IntegrableOn f Q) (hb : 0 ≤ b)
    (hbound : ∀ᵐ x ∂volume.restrict Q, f x ≤ a + U.indicator (fun _ => b) x)
    (hvolume : volume.real U ≤ θ * volume.real Q) :
    (⨍ x in Q, f x) ≤ a + b * θ := by
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQtop
  have hmono := integral_mono_ae hf ((integrable_const a).add ((integrable_const b).indicator hU)) hbound
  have hQpos : 0 < volume.real Q := ENNReal.toReal_pos hQ₀ hQtop
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
  apply (div_le_iff₀ hQpos).mpr
  simp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const a) ((integrable_const b).indicator hU),
    integral_indicator hU, Measure.restrict_restrict_of_subset hUQ, integral_const, integral_const,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, smul_eq_mul, smul_eq_mul] at hmono
  calc
    _ ≤ volume.real Q * a + volume.real U * b := hmono
    _ ≤ volume.real Q * a + (θ * volume.real Q) * b :=
      add_le_add_right (mul_le_mul_of_nonneg_right hvolume hb) _
    _ = _ := by ring

/-- The trial current's normalized weighted error, with the volume fraction of its sampling
support and the sharp contrast coefficient outside that support. -/
theorem face_current_average_bound {Q K U : Set (Vec d)} (hK : IsClosed K)
    (hU : MeasurableSet U) (hUQ : U ⊆ Q) (hKU : K ⊆ U)
    (hQ₀ : volume Q ≠ 0) (hQtop : volume Q ≠ ⊤)
    {cEff C θ : ℝ} (hc : 0 ≤ cEff) (hc' : cEff ≤ 1 / 16) (hC : 0 ≤ C)
    {a : Vec d → Mat d} (ha : IsNearIdentityOff cEff Q K a)
    (q : Vec d) (J : Vec d → Vec d) (hJ : IsSolZero Q (fun x => J x - q))
    (hOutside : ∀ᵐ x ∂volume.restrict (Q \ U), J x = q)
    (hZero : ∀ᵐ x ∂volume.restrict K, J x = 0)
    (hBound : ∀ᵐ x ∂volume.restrict Q, vecEuclideanNorm (J x) ≤ C * vecEuclideanNorm q)
    (hvolume : volume.real U ≤ θ * volume.real Q) :
    (⨍ x in Q, vecEuclideanNorm (ellipticNormalizer (a x) *ᵥ J x - q) ^ 2) ≤
      ((2 * cEff) ^ 2 + (2 * C + 1) ^ 2 * θ) * vecEuclideanNorm q ^ 2 := by
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQtop
  let κ := 2 * cEff
  obtain ⟨haMeas, ⟨M, hM⟩, ⟨μ, hμ, hco⟩, hNear⟩ := ha
  have he : EllipticOn Q a μ M := ⟨haMeas, hμ, hM, hco⟩
  have hq : MemVectorL2On Q (fun _ => q) := fun _ => memLp_const _
  have hJ' : MemVectorL2On Q J := fun i => by
    have hm := MemLp.add ((isSolZero_iff_isSolenoidalZero _).mp hJ |>.1 i) (hq i)
    exact (memLp_congr_ae (Filter.Eventually.of_forall fun x => sub_add_cancel (J x i) (q i))).mp hm
  have hJT := memVectorL2On_ellipticNormalizer_mulVec he hJ'
  have hf : IntegrableOn (fun x => vecEuclideanNorm (ellipticNormalizer (a x) *ᵥ J x - q) ^ 2) Q := by
    simp only [vecEuclideanNorm_sq]
    exact integrableOn_vecNormSq_of_memVectorL2On (fun i => (hJT i).sub (hq i))
  have hN := ae_restrict_iff' hK.measurableSet.compl |>.mp (by
    rwa [sdiff_eq_compl_inter, ← Measure.restrict_restrict hK.measurableSet.compl] at hNear)
  have hO := ae_restrict_iff' hU.compl |>.mp (by
    rwa [sdiff_eq_compl_inter, ← Measure.restrict_restrict hU.compl] at hOutside)
  have hZ := ae_mono (Measure.restrict_le_self (s := Q)) ((ae_restrict_iff' hK.measurableSet).mp hZero)
  have hκ : 0 ≤ κ := mul_nonneg (by norm_num) hc
  have hκ' : κ ≤ 1 / 8 := by dsimp [κ]; linarith only [hc']
  have hpoint : ∀ᵐ x ∂volume.restrict Q,
      vecEuclideanNorm (ellipticNormalizer (a x) *ᵥ J x - q) ^ 2 ≤
        (κ * vecEuclideanNorm q) ^ 2 +
          U.indicator (fun _ => ((2 * C + 1) * vecEuclideanNorm q) ^ 2) x := by
    filter_upwards [hN, hO, hZ, hco, hBound] with x hn ho hz hs hb
    have hSp : (symmPart (a x)).PosDef := by
      apply Matrix.PosDef.of_dotProduct_mulVec_pos (matTranspose_symmPart _)
      intro v hv
      have hv' : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg _) (fun h => hv (vecNormSq_eq_zero h.symm))
      exact (mul_pos hμ hv').trans_le (hs v)
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      apply le_add_of_nonneg_of_le (sq_nonneg _)
      apply pow_le_pow_left₀ (vecEuclideanNorm_nonneg _)
      by_cases hk : x ∈ K
      · rw [hz hk, mulVec_zero, zero_sub, vecEuclideanNorm_neg]
        refine le_mul_of_one_le_left (vecEuclideanNorm_nonneg _) ?_
        linarith only [hC]
      · have ht := (normalizer_bounds hκ hκ' (hn hk) hSp).2
        calc
          _ ≤ vecEuclideanNorm (ellipticNormalizer (a x) *ᵥ J x) + vecEuclideanNorm q :=
            norm_sub_le _ _
          _ ≤ 2 * (C * vecEuclideanNorm q) + vecEuclideanNorm q :=
            add_le_add_left ((ht _).trans (mul_le_mul_of_nonneg_left hb (by norm_num))) _
          _ = _ := by ring
    · rw [indicator_of_notMem hx, add_zero, ho hx]
      have ht := (normalizer_bounds hκ hκ' (hn (fun hk => hx (hKU hk))) hSp).1 q
      change vecEuclideanNorm ((ellipticNormalizer (a x) - 1) *ᵥ q) ≤ _ at ht
      rw [sub_mulVec, one_mulVec] at ht
      exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) ht 2
  refine (square_average_le hU hUQ hQ₀ hQtop hf (sq_nonneg _) hpoint hvolume).trans_eq ?_
  dsimp only [κ]
  ring

end IsotropicDrift.Construction

end
