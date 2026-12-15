/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContractionStep2.Contrast
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar

/-! # The uniform cube energy bound from the faces estimate (Section 10) -/

public section

open PDE Matrix Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem nominalList_rescaled_one {H I : Set (Label d)} (hI : I ⊆ H)
    (hr : ∀ β ∈ H, 0 ≤ β.radius) :
    IsRescaledList H 1 (nominalList I) := by
  constructor
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ h
    exact congrArg (fun δ : Label d => (⟨δ, δ.center, δ.radius⟩ : LBall d)) h
  · rintro _ ⟨β, hβ, rfl⟩
    simp only [one_mul, le_refl, true_and, sub_self]
    refine ⟨hI hβ, ?_⟩
    have hz : vecEuclideanNorm (0 : Vec d) = 0 := vecEuclideanNorm_eq_zero_iff.mpr rfl
    rw [hz]
    exact hr β (hI hβ)

private theorem load_sq_le_twice_bSigma {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2)
    (p q : Vec d) :
    vecNormSq p + vecNormSq q ≤ 2 * (vec2 p q ⬝ᵥ bSigma σ *ᵥ vec2 p q) := by
  change vecNormSq p + vecNormSq q ≤
    2 * (Sum.elim p q ⬝ᵥ Foundations.bSigma σ *ᵥ Sum.elim p q)
  rw [Foundations.dotProduct_bSigma_mulVec, mul_add, ← mul_assoc, ← mul_assoc]
  have hσp : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hσ
  have hi : (1 / 2 : ℝ) ≤ σ⁻¹ := by
    rw [← one_div σ, le_div_iff₀ hσp]
    linarith only [hσ']
  change vecNormSq p + vecNormSq q ≤ (2 * σ) * vecNormSq p + (2 * σ⁻¹) * vecNormSq q
  have hp : (1 : ℝ) ≤ 2 * σ := by linarith only [hσ]
  have hq : (1 : ℝ) ≤ 2 * σ⁻¹ := by linarith only [hi]
  simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right hp (vecNormSq_nonneg p))
    (mul_le_mul_of_nonneg_right hq (vecNormSq_nonneg q))

/-- The uniform upper bound for the stage cube matrix, furnished by
`p.faces(ii)` on the nominal list of interior detectors. -/
theorem stage_cube_energy_bound (hd : 3 ≤ d)
    (hFacesE : ∃ C : ℝ, ForFacePairs d fun _ _ _ Q _ _ _ a => ∀ (p q : Vec d) (A : Mat2 d),
      IsCoarseGrainedMatrix Q a A →
      dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
        C * (vecNormSq p + vecNormSq q)) :
    ∃ B : ℝ, 0 ≤ B ∧ ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ), 1 ≤ Lam → Lam ≤ 1 + K.c0 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d)
        (kit : Kit d) (run : Run d) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace Lam ω → ∀ (x : Vec d) (R : ℝ), 0 < R →
        ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R)
          (cubeCoeff K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n) (cube x R)) A →
        LoewnerLE A (B • bSigma (run.sigma n)) := by
  obtain ⟨C, hC⟩ := hFacesE
  change ForHierarchyScales d _ at hC
  have hsand := fixed_sandwich hd
  change ForHierarchyScales d _ at hsand
  refine ⟨2 * max 0 C, by positivity, ?_⟩
  apply ((hC.and hsand).and (removed_subset_holes hd)).mono
  intro K α S ⟨⟨hfaceE, hfixed⟩, hremoved⟩ E η Lam hLam hL Ω _ P X kit run n p
    hRun hInd ω hω x R hR A hA
  let Q := cube x R
  let st := run.state n ω
  let σ := run.sigma n
  let I := {β ∈ st.labels | eBall β.center (K.rSep * β.radius) ⊆ Q}
  let K₁ := closure (fixedObstacle 2.05 (nominalList I))
  have hH := (hInd.h2 ω hω).1
  have hI : I ⊆ st.labels := fun _ h => h.1
  have hL₁ : IsRescaledList st.labels 1 (nominalList I) :=
    nominalList_rescaled_one hI (fun β hβ => (hH.1.1 β hβ).1.le)
  have hfixed' := (hfixed n st.labels hH 1 le_rfl (by linarith only [one_le_cAttach d])
    (nominalList I) hL₁ 2.05 (by norm_num) (by norm_num)).1
  have hK₁ : ∀ β ∈ I, eBall β.center (1.51 * β.radius) ⊆ K₁ := by
    intro β hβ y hy
    apply subset_closure (hfixed' ?_)
    have hβr := (hH.1.1 β hβ.1).1
    unfold listUnion
    refine mem_iUnion₂.mpr ⟨⟨β, β.center, β.radius⟩, mem_image_of_mem _ hβ, ?_⟩
    exact hy.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hβr.le)
  have hc := cubeCoeff_nearIdentityOff_of_induction hRun hInd hLam hL hω x R K₁
    isClosed_closure (hremoved n st.labels hH).1 fun β hβ hb => hK₁ β ⟨hβ, hb⟩
  have hσ := abs_le.mp hInd.h3_sigma
  have hσ₀ : 1 / 2 ≤ σ := by
    change 1 / 2 ≤ run.sigma n
    linarith only [hσ.1, K.cEff_le]
  have hσ₁ : σ ≤ 2 := by
    change run.sigma n ≤ 2
    linarith only [hσ.2, K.cEff_le]
  have hfaceE' := hfaceE n st.labels hH x R hR I hI (fun _ h => h.2) (fun β => β.radius)
    (fun β hβ => ⟨le_rfl, by
      have hrad := (hH.1.1 β hβ.1).1
      have hc : (1 : ℝ) ≤ cRad d := by
        unfold cRad
        have hp : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
        linarith only [hp]
      exact le_mul_of_one_le_left hrad.le (by linarith only [hc])⟩)
    2.05 2.50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ hc
  intro v
  rw [← Sum.elim_comp_inl_inr v]
  let a := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  change vec2 a b ⬝ᵥ A *ᵥ vec2 a b ≤ vec2 a b ⬝ᵥ ((2 * max 0 C) • bSigma σ) *ᵥ vec2 a b
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm 2 (max 0 C), mul_assoc]
  exact (hfaceE' a b A hA).trans
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (load_sq_le_twice_bSigma hσ₀ hσ₁ a b) (le_max_left _ _)))

end IsotropicDrift.Construction
