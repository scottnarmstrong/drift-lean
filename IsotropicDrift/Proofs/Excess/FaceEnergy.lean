/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.ContrTest
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar

/-! # The energy component of the face estimates in Section 12 -/

public section

open MeasureTheory Set PDE Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- The reference load controls the square of the load for either scalar in Step 3. -/
theorem norm_sq_le_two_loadEnergy {σ : ℝ} (h₁ : 1 / 2 ≤ σ) (h₂ : σ ≤ 2) (p q : Vec d) :
    vecNormSq p + vecNormSq q ≤ 2 * loadEnergy σ p q := by
  have hs : 0 < σ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le h₁
  have hInv : 1 / 2 ≤ σ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hs).mpr
    linarith only [h₂]
  rw [loadEnergy, vec2_eq_sumElim]
  change _ ≤ 2 * (Sum.elim p q ⬝ᵥ (Foundations.bSigma σ *ᵥ Sum.elim p q))
  rw [Foundations.dotProduct_bSigma_mulVec]
  change _ ≤ 2 * (σ * vecNormSq p + σ⁻¹ * vecNormSq q)
  have hp := mul_le_mul_of_nonneg_right h₁ (vecNormSq_nonneg p)
  have hq := mul_le_mul_of_nonneg_right hInv (vecNormSq_nonneg q)
  linarith only [hp, hq]

/-- Passing from the library face-energy inequality to the Loewner part of (S2). -/
theorem loewner_le_bSigma_of_face_energy {σ C M : ℝ} (h₁ : 1 / 2 ≤ σ) (h₂ : σ ≤ 2)
    (hC : 0 ≤ C) (hM : 2 * C ≤ M) {A : Mat2 d}
    (h : ∀ p q : Vec d, vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) ≤ C * (vecNormSq p + vecNormSq q)) :
    LoewnerLE A (M • bSigma σ) := by
  intro v
  rw [← Sum.elim_comp_inl_inr v]
  let p := v ∘ Sum.inl
  let q := v ∘ Sum.inr
  change vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) ≤ vec2 p q ⬝ᵥ ((M • bSigma σ) *ᵥ vec2 p q)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hD : 0 ≤ loadEnergy σ p q := by
    have hh := (add_nonneg (vecNormSq_nonneg p) (vecNormSq_nonneg q)).trans
      (norm_sq_le_two_loadEnergy h₁ h₂ p q)
    linarith only [hh]
  calc
    _ ≤ C * (vecNormSq p + vecNormSq q) := h p q
    _ ≤ C * (2 * loadEnergy σ p q) :=
      mul_le_mul_of_nonneg_left (norm_sq_le_two_loadEnergy h₁ h₂ p q) hC
    _ = (2 * C) * loadEnergy σ p q := by ring
    _ ≤ M * loadEnergy σ p q := mul_le_mul_of_nonneg_right hM hD

/-- A potential pair in the statement of gauge sensitivity comes from a trial
whose energy is the precise minimum used by the face-gradient estimate. -/
theorem exists_face_trial_of_isCGPotentials {Q : Set (Vec d)} {a : Vec d → Mat d} {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix Q a A) {p q : Vec d} {u v : H1Function Q}
    (hUV : IsCGPotentials Q a p q u v) :
    ∃ (φ : H10Function Q) (g : Vec d → Vec d), IsSolZero Q g ∧
      cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
        1 / 2 * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) ∧
      (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) ∧
      (∀ᵐ x ∂volume.restrict Q,
        q + g x = matVecMul (a x) (u.grad x) - matVecMul (a x)ᵀ (v.grad x)) := by
  obtain ⟨φ, g, hg, hmin, hpot⟩ := hUV
  refine ⟨φ, g, hg, ?_, hpot.mono (fun _ hx => hx.1), hpot.mono (fun _ hx => hx.2)⟩
  have h := hA.2 p q
  have hle := h.2 ⟨φ, g, hg, rfl⟩
  obtain ⟨φ', g', hg', he⟩ := h.1
  exact le_antisymm ((hmin φ' g' hg').trans_eq he.symm) hle

end IsotropicDrift.Construction

end
