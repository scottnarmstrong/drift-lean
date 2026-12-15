/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.FaceGeometry
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.Deficit.FieldResponse
import IsotropicDrift.Foundations.RoughGradient.Algebra
import PDEFoundation.Ambient.EllipticNormalization

/-!
# Floors and bounds of the face-modified coefficient

The quantitative floor on a retained cube survives face modification.
Outside the fill plateaux the face coefficient and its transpose have
dimensional upper and lower bounds
(Section 11).
-/

public section

open Filter Matrix MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)} {U Q : Set (Vec d)}

private theorem scalar_quadratic (σ : ℝ) (v : Vec d) :
    vecDot v (matVecMul (symmPart (σ • (1 : Mat d))) v) = σ * vecNormSq v := by
  rw [symmPart_smul_one]
  change v ⬝ᵥ ((σ • (1 : Mat d)) *ᵥ v) = _
  rw [smul_mulVec, one_mulVec, dotProduct_smul]
  rfl

/-- The bad material lies within the filling plateaux (Section 11). -/
theorem badRegion_subset_fillPlateaux (hH : IsAdmissibleHierarchy p.S N H) :
    ballUnion 1.60 H ⊆ fillBalls H 3.20 := by
  intro x hx
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
  have hr := (hH.1.1 β hβ).1
  have hRad : 1 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have h := mul_le_mul_of_nonneg_right hRad hr.le
  exact mem_iUnion₂.mpr ⟨β, hβ,
    (show vecEuclideanNorm (x - β.center) < 1.60 * β.radius from hxβ).trans_le
      (by linarith only [h, hr])⟩

/-- The modified coefficient has floor `lam/2` everywhere in the retained
cube, and floor `1/2` with entry bound two outside the plateaux, including
after transposition (Section 11). -/
theorem faceModified_transpose_energy (hH : IsAdmissibleHierarchy p.S N H)
    (hQU : Q ⊆ U) {c : Vec d → Mat d} {σ lam : ℝ} (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2)
    (hlam₀ : 0 < lam) (hlam : lam ≤ 1)
    (hfloor : ∀ᵐ x ∂volume.restrict Q, ∀ v : Vec d,
      lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v))
    (hclose : ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 H), OpNormLe (c x - 1) (2 * p.K.cEff)) :
    let B := fun x => (faceModified p.K H Q σ c x).transpose
    (∀ᵐ x ∂volume.restrict Q, ∀ v : Vec d,
      (lam / 2) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (B x)) v)) ∧
    (∀ᵐ x ∂volume.restrict (Q \ fillBalls H 3.20),
      (∀ i j, |B x i j| ≤ 2) ∧ (∀ v : Vec d,
        (1 / 2) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (B x)) v))) := by
  intro B
  classical
  have hchoice (x : Vec d) : B x = (σ • (1 : Mat d)).transpose ∨ B x = (c x).transpose := by
    dsimp only [B, faceModified]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hscalar (v : Vec d) :
      (1 / 2) * vecNormSq v ≤
        vecDot v (matVecMul (symmPart ((σ • (1 : Mat d)).transpose)) v) := by
    rw [symmPart_transpose_eq, scalar_quadratic]
    exact mul_le_mul_of_nonneg_right hσ (vecNormSq_nonneg _)
  constructor
  · filter_upwards [hfloor] with x hx v
    rcases hchoice x with he | he
    · rw [he]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hlam]) (vecNormSq_nonneg _)).trans (hscalar v)
    · rw [he, symmPart_transpose_eq]
      have hlam' : lam / 2 ≤ lam := by linarith only [hlam₀]
      exact (mul_le_mul_of_nonneg_right hlam' (vecNormSq_nonneg _)).trans (hx v)
  have hsub : Q \ fillBalls H 3.20 ⊆ U \ ballUnion 1.60 H := fun _ hx =>
    ⟨hQU hx.1, fun hb => hx.2 (badRegion_subset_fillPlateaux hH hb)⟩
  filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub) hclose] with x hx
  rcases hchoice x with he | he
  · rw [he]
    refine ⟨fun i j => ?_, hscalar⟩
    change |(σ • (1 : Mat d)) j i| ≤ 2
    have hσ₀ : 0 ≤ σ := by linarith only [hσ]
    have hone : |(1 : Mat d) j i| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hσ₀]
    exact (mul_le_mul_of_nonneg_left hone hσ₀).trans (by simpa only [mul_one] using hσ')
  · rw [he]
    refine ⟨fun i j => ?_, fun v => ?_⟩
    · change |c x j i| ≤ 2
      apply abs_apply_le_of_norm_matVecMul_le
      intro v
      refine (vecEuclideanNorm_matVecMul_le_one_add_delta_mul_of_isMatrixPerturbationLE hx v).trans
        (mul_le_mul_of_nonneg_right (by linarith only [p.K.cEff_le]) (vecEuclideanNorm_nonneg _))
    · rw [symmPart_transpose_eq, vecDot_symmPart_matVecMul]
      exact (mul_le_mul_of_nonneg_right (by linarith only [p.K.cEff_le]) (vecNormSq_nonneg _)).trans
        (one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hx v)

end IsotropicDrift.Foundations.ConstitutiveCore
