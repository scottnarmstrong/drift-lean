/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.HarnackFaces
import IsotropicDrift.Proofs.Excess.FaceEnergy
import IsotropicDrift.Foundations.CoarseGrained.ExistsUnique
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.MainDeduction.EquationScale
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Hypothesis (S2) of the gauge sensitivity lemma from the face estimates (Section 12) -/

public section

open MeasureTheory Set PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- Existence of a coarse-grained matrix for data of `d.cg`. -/
theorem exists_isCoarseGrainedMatrix_of_isCGData {Q : Set (Vec d)} {a : Vec d → Mat d}
    (h : IsCGData Q a) : ∃ A : Mat2 d, IsCoarseGrainedMatrix Q a A := by
  obtain ⟨hO, hb, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp h
  obtain ⟨A, hA⟩ := exists_isCoarseGrained hO hb hell
  exact ⟨A, (isCoarseGrainedMatrix_iff_isCoarseGrained A).mpr hA⟩

private theorem transpose_apply_le {a : Mat d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : Vec d, vecEuclideanNorm (matVecMul a v) ≤ M * vecEuclideanNorm v) (v : Vec d) :
    vecEuclideanNorm (matVecMul aᵀ v) ≤ M * vecEuclideanNorm v := by
  set w := matVecMul aᵀ v with hw
  have hsq : vecEuclideanNorm w ^ 2 = vecDot v (matVecMul a w) := by
    rw [vecEuclideanNorm_sq]
    change w ⬝ᵥ w = v ⬝ᵥ (a *ᵥ w)
    conv_lhs => lhs; rw [hw]
    change (aᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (a *ᵥ w)
    rw [mulVec_transpose, dotProduct_mulVec]
  have hcs := (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul v (matVecMul a w))
  rcases (vecEuclideanNorm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hM (vecEuclideanNorm_nonneg _)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← sq, hsq]
  refine (hcs.trans (mul_le_mul_of_nonneg_left (h w) (vecEuclideanNorm_nonneg _))).trans_eq ?_
  ring

private theorem matOpNorm_le_of_forall {a : Mat d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : Vec d, vecEuclideanNorm (matVecMul a v) ≤ M * vecEuclideanNorm v) :
    matOpNorm a ≤ M := by
  refine Real.sSup_le ?_ hM
  rintro _ ⟨v, hv, rfl⟩
  exact (h v).trans (mul_le_of_le_one_right hM hv)

private theorem four_terms_le {a : Mat d}
    (ha : ∀ v : Vec d, vecEuclideanNorm (matVecMul a v) ≤ 2 * vecEuclideanNorm v)
    (g h : Vec d) :
    vecNormSq g + vecNormSq h + vecNormSq (g + h) +
        vecNormSq (matVecMul a g - matVecMul aᵀ h) ≤
      16 * (vecNormSq g + vecNormSq h) := by
  have hsq (x y : Vec d) (hxy : vecEuclideanNorm x ≤ 2 * vecEuclideanNorm y) :
      vecNormSq x ≤ 4 * vecNormSq y := by
    rw [← vecEuclideanNorm_sq, ← vecEuclideanNorm_sq]
    have := pow_le_pow_left₀ (vecEuclideanNorm_nonneg x) hxy 2
    linarith only [this]
  have hsum (x y : Vec d) : vecNormSq (x + y) ≤ 2 * (vecNormSq x + vecNormSq y) := by
    rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.add_apply]
    exact add_sq_le
  have hdiff (x y : Vec d) : vecNormSq (x - y) ≤ 2 * (vecNormSq x + vecNormSq y) := by
    have h := hsum x (-y)
    have hn : vecNormSq (-y) = vecNormSq y := by
      rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq]
      simp only [Pi.neg_apply, neg_sq]
    rwa [← sub_eq_add_neg, hn] at h
  have h1 := hsq _ g (ha g)
  have h2 := hsq _ h (transpose_apply_le (by norm_num) ha h)
  have h3 := hsum g h
  have h4 := hdiff (matVecMul a g) (matVecMul aᵀ h)
  have h5 := vecNormSq_nonneg g
  have h6 := vecNormSq_nonneg h
  linarith only [h1, h2, h3, h4, h5, h6]

/-- Off the outer obstacle a field near the identity off the inner one has norm at most `2`. -/
theorem ae_apply_le_two_of_nearIdentity {c : ℝ} (hc : c ≤ 1 / 16) {Q K₁ K₂ : Set (Vec d)}
    (hK : K₁ ⊆ K₂) {a : Vec d → Mat d} (h : IsNearIdentityOff c Q K₁ a) :
    ∀ᵐ x ∂volume.restrict (Q \ K₂), ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (a x) v) ≤ 2 * vecEuclideanNorm v := by
  have h' := ae_mono (Measure.restrict_mono_set volume (sdiff_subset_sdiff_right hK)) h.2.2.2
  filter_upwards [h'] with x hx v
  have hsplit : matVecMul (a x) v = matVecMul (a x - 1) v + v := by
    change a x *ᵥ v = (a x - 1) *ᵥ v + v
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  rw [hsplit]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  have h1 := (hx v).trans (mul_le_mul_of_nonneg_right
    (show 2 * c ≤ 1 by linarith only [hc]) (vecEuclideanNorm_nonneg v))
  linarith only [h1]

/-- The three clauses of (S2) for one coefficient field, from the two face estimates of
`p.faces`(ii) on the pair `K₁ ⊆ K₂`. -/
theorem s2_of_face_estimates {c CE CG M σ : ℝ} (hc : c ≤ 1 / 16) (hσ₁ : 1 / 2 ≤ σ)
    (hσ₂ : σ ≤ 2) (hME : 2 * |CE| ≤ M) (hMG : 8 * |CG| ≤ M)
    {y : Vec d} {R : ℝ} {K₁ K₂ : Set (Vec d)} (hK : K₁ ⊆ K₂) (hK₂ : MeasurableSet K₂)
    {a : Vec d → Mat d} (hCG : IsCGData (cube y R) a)
    (hnear : IsNearIdentityOff c (cube y R) K₁ a)
    (henergy : ∀ (p q : Vec d) (A : Mat2 d), IsCoarseGrainedMatrix (cube y R) a A →
      vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) ≤ CE * (vecNormSq p + vecNormSq q))
    (hgrad : ∀ (p q : Vec d) (A : Mat2 d), IsCoarseGrainedMatrix (cube y R) a A →
      ∀ (φ : H10Function (cube y R)) (g : Vec d → Vec d), IsSolZero (cube y R) g →
      cgEnergy (cube y R) a (fun x => p + φ.grad x) (fun x => q + g x) =
        1 / 2 * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) →
      ∀ u v : H1Function (cube y R),
      (∀ᵐ x ∂volume.restrict (cube y R), p + φ.grad x = u.grad x + v.grad x) →
      (∀ᵐ x ∂volume.restrict (cube y R), q + g x =
        matVecMul (a x) (u.grad x) - matVecMul (a x)ᵀ (v.grad x)) →
      avgLpNorm (4 * d : ℕ) (cube y R) ((cube y R \ K₂).indicator fun x =>
          Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))) ≤
        ENNReal.ofReal (CG * Real.sqrt (vecNormSq p + vecNormSq q))) :
    (∀ A : Mat2 d, IsCoarseGrainedMatrix (cube y R) a A → LoewnerLE A (M • bSigma σ)) ∧
      (∀ᵐ x ∂volume.restrict (cube y R \ K₂), matOpNorm (a x) ≤ 2) ∧
      ∀ (p q : Vec d) (u v : H1Function (cube y R)), IsCGPotentials (cube y R) a p q u v →
        avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube y R) ((cube y R \ K₂).indicator fun x =>
            Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
              vecNormSq (u.grad x + v.grad x) +
              vecNormSq (matVecMul (a x) (u.grad x) - matVecMul (a x)ᵀ (v.grad x)))) ≤
          ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q)) := by
  have htwo := ae_apply_le_two_of_nearIdentity hc hK hnear
  refine ⟨fun A hA => ?_, ?_, fun p q u v hUV => ?_⟩
  · refine loewner_le_bSigma_of_face_energy hσ₁ hσ₂ (abs_nonneg CE) hME fun p q => ?_
    exact (henergy p q A hA).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)))
  · filter_upwards [htwo] with x hx
    exact matOpNorm_le_of_forall (by norm_num) hx
  obtain ⟨A, hA⟩ := exists_isCoarseGrainedMatrix_of_isCGData hCG
  obtain ⟨φ, g, hg, he, hsum, hflux⟩ := exists_face_trial_of_isCGPotentials hA hUV
  have hb := hgrad p q A hA φ g hg he u v hsum hflux
  have hQo : MeasurableSet (cube y R) :=
    (Foundations.isCGData_iff_exists_ellipticOn.mp hCG).1.measurableSet
  have hS : MeasurableSet (cube y R \ K₂) := hQo.diff hK₂
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ cube y R \ K₂ → ∀ v : Vec d,
      vecEuclideanNorm (matVecMul (a x) v) ≤ 2 * vecEuclideanNorm v :=
    (ae_restrict_iff' hS).mp htwo
  have hstep : avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube y R) ((cube y R \ K₂).indicator fun x =>
        Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
          vecNormSq (u.grad x + v.grad x) +
          vecNormSq (matVecMul (a x) (u.grad x) - matVecMul (a x)ᵀ (v.grad x)))) ≤
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube y R) (fun x => 4 * (cube y R \ K₂).indicator
        (fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))) x) := by
    have hac : (volume (cube y R))⁻¹ • volume.restrict (cube y R) ≪
        (volume : Measure (Vec d)) :=
      Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
    have hmeas : AEStronglyMeasurable ((cube y R \ K₂).indicator fun x =>
        Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
          vecNormSq (u.grad x + v.grad x) +
          vecNormSq (matVecMul (a x) (u.grad x) - matVecMul (a x)ᵀ (v.grad x))))
        ((volume (cube y R))⁻¹ • volume.restrict (cube y R)) := by
      refine AEStronglyMeasurable.smul_measure ?_ _
      refine AEStronglyMeasurable.indicator ?_ hS
      have ha : AEStronglyMeasurable a (volume.restrict (cube y R)) := hnear.1
      have hu : AEMeasurable u.grad (volume.restrict (cube y R)) :=
        aemeasurable_pi_iff.mpr fun i => (u.gradMemL2 i).aemeasurable
      have hv : AEMeasurable v.grad (volume.restrict (cube y R)) :=
        aemeasurable_pi_iff.mpr fun i => (v.gradMemL2 i).aemeasurable
      have hentry (i j : Fin d) :
          AEMeasurable (fun x => a x i j) (volume.restrict (cube y R)) := by
        have hc : Continuous (fun A : Mat d => A i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact (hc.comp_aestronglyMeasurable ha).aemeasurable
      have hnsq {w : Vec d → Vec d} (hw : AEMeasurable w (volume.restrict (cube y R))) :
          AEMeasurable (fun x => vecNormSq (w x)) (volume.restrict (cube y R)) := by
        simp only [vecNormSq_eq_sum_sq]
        exact Finset.aemeasurable_fun_sum _ fun i _ =>
          ((measurable_pi_apply i).comp_aemeasurable hw).pow_const 2
      have hflux' : AEMeasurable (fun x => matVecMul (a x) (u.grad x) -
          matVecMul (a x)ᵀ (v.grad x)) (volume.restrict (cube y R)) := by
        refine aemeasurable_pi_iff.mpr fun i => ?_
        simp only [Pi.sub_apply, matVecMul, transpose_apply]
        refine AEMeasurable.sub ?_ ?_
        · exact Finset.aemeasurable_fun_sum _ fun j _ =>
            (hentry i j).mul ((measurable_pi_apply j).comp_aemeasurable hu)
        · exact Finset.aemeasurable_fun_sum _ fun j _ =>
            (hentry j i).mul ((measurable_pi_apply j).comp_aemeasurable hv)
      exact ((((hnsq hu).add (hnsq hv)).add (hnsq (hu.add hv))).add
        (hnsq hflux')).sqrt.aestronglyMeasurable
    refine eLpNorm_mono_ae_real hmeas ?_
    filter_upwards [hac.ae_le hae] with x hx
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _)]
    by_cases hmem : x ∈ cube y R \ K₂
    swap
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
    rw [indicator_of_mem hmem, indicator_of_mem hmem]
    have h4 := four_terms_le (hx hmem) (u.grad x) (v.grad x)
    have h16 : Real.sqrt (16 * (vecNormSq (u.grad x) + vecNormSq (v.grad x))) =
        4 * Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x)) := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt h4).trans_eq h16
  refine hstep.trans ?_
  rw [MainDeduction.avgLpNorm_const_mul]
  refine (mul_le_mul_right hb _).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD := norm_sq_le_two_loadEnergy hσ₁ hσ₂ p q
  have hroot : Real.sqrt (vecNormSq p + vecNormSq q) ≤
      2 * Real.sqrt (loadEnergy σ p q) := by
    have h4 : vecNormSq p + vecNormSq q ≤ 2 ^ 2 * loadEnergy σ p q := by
      have h0 := (add_nonneg (vecNormSq_nonneg p) (vecNormSq_nonneg q)).trans hD
      linarith only [hD, h0]
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1 : CG * Real.sqrt (vecNormSq p + vecNormSq q) ≤
      |CG| * (2 * Real.sqrt (loadEnergy σ p q)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hroot (abs_nonneg _))
  have h2 := mul_le_mul_of_nonneg_right hMG (Real.sqrt_nonneg (loadEnergy σ p q))
  linarith only [h1, h2]

end IsotropicDrift.Construction

end
