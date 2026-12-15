/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.Reference
import IsotropicDrift.Foundations.GaugeSens.BlockIdentities
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity

/-!
# The local energy bound of the potential gradients

The paper, Section 12.
-/

public section

open PDE Matrix MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GaugeSens

variable {d : ℕ} {Q D : Set (Vec d)} {a : Vec d → Mat d}

/-- Section 12, in squared form. The two squared gradient norms are
integrated over the unchanged region, with the cube volume on the right. -/
theorem setIntegral_potential_normSq_le (ha : IsCGData Q a) (hDQ : D ⊆ Q)
    {A : Mat2 d} (hA : IsCoarseGrainedMatrix Q a A)
    {M σ lam : ℝ} (hM : Construction.LoewnerLE A (M • Construction.bSigma σ)) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volumeOn D, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ))
    {p q : Vec d} {u v : H1Function Q} (hpot : Construction.IsCGPotentials Q a p q u v) :
    (∫ x in D, vecNormSq (u.grad x) + vecNormSq (v.grad x)) ≤
      (M / lam) * volume.real Q * Construction.loadEnergy σ p q := by
  obtain ⟨_, hQb, _, _, he⟩ := isCGData_iff_exists_ellipticOn.mp ha
  obtain ⟨φ, g, hg, hmin, hpot⟩ := hpot
  let X := fun x => vec2 (p + φ.grad x) (q + g x)
  let f := fun x => X x ⬝ᵥ (cgBlock (a x) *ᵥ X x)
  let s := fun x => vecNormSq (u.grad x) + vecNormSq (v.grad x)
  have hmem := memLp_admissible hQb p q φ hg
  have hfi : IntegrableOn f Q := he.integrable_pairing hmem hmem
  have hquad := (hA.2 p q).2
    (show cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) ∈ _ from ⟨φ, g, hg, rfl⟩)
  obtain ⟨ψ, k, hk, hψ⟩ := (hA.2 p q).1
  have hv := (hmin ψ k hk).trans_eq hψ.symm
  have hv' := le_antisymm hv hquad
  change (⨍ x in Q, (1 / 2 : ℝ) * f x) = _ at hv'
  rw [setAverage_eq, smul_eq_mul, integral_const_mul] at hv'
  have hae : ∀ᵐ x ∂volumeOn Q, f x =
      2 * (u.grad x ⬝ᵥ (symmPart (a x) *ᵥ u.grad x)) +
        2 * (v.grad x ⬝ᵥ (symmPart (a x) *ᵥ v.grad x)) := by
    filter_upwards [he.elliptic, hpot] with x hx hp
    unfold f X
    rw [hp.1, hp.2]
    exact cgBlock_quad_potentials _ (isUnit_det_symmPart he.pos hx) _ _
  have hnonneg : 0 ≤ᵐ[volumeOn Q] f := by
    filter_upwards [he.elliptic, hae] with x hx hEq
    change 0 ≤ f x
    rw [hEq]
    exact add_nonneg (mul_nonneg (by norm_num) ((mul_nonneg he.pos.le (vecNormSq_nonneg _)).trans (hx _)))
      (mul_nonneg (by norm_num) ((mul_nonneg he.pos.le (vecNormSq_nonneg _)).trans (hx _)))
  have hrestrict := Measure.restrict_mono_set volume hDQ
  have hsz {w : H1Function Q} : IntegrableOn (fun x => vecNormSq (w.grad x)) D := by
    simpa only [IntegrableOn, vecEuclideanNorm_sq] using
      (w.gradMemL2.memLp_vecEuclideanNorm.mono_measure hrestrict).integrable_sq
  have hsi : IntegrableOn s D := hsz.add hsz
  have hs0 : 0 ≤ ∫ x in D, s x := integral_nonneg fun _ =>
    add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hbound : (2 * lam) * (∫ x in D, s x) ≤ ∫ x in Q, f x := by
    rw [← integral_const_mul]
    refine (integral_mono_ae (hsi.const_mul _) ((show Integrable f (volumeOn Q) from hfi).mono_measure hrestrict) ?_).trans
      (integral_mono_measure hrestrict hnonneg hfi)
    filter_upwards [ae_mono hrestrict hae, hell] with x hx h
    dsimp only [s]
    rw [hx, mul_assoc, mul_add]
    change (2 : ℝ) * (lam * vecNormSq (u.grad x) + lam * vecNormSq (v.grad x)) ≤
      2 * vecDot (u.grad x) (matVecMul (symmPart (a x)) (u.grad x)) +
        2 * vecDot (v.grad x) (matVecMul (symmPart (a x)) (v.grad x))
    rw [← mul_add (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add (h (u.grad x)) (h (v.grad x)))
      (by norm_num : (0 : ℝ) ≤ 2)
  have hvol := measureReal_nonneg (μ := volume) (s := Q)
  have hload : vec2 p q ⬝ᵥ (A *ᵥ vec2 p q) ≤ M * Construction.loadEnergy σ p q := by
    have h := hM (vec2 p q)
    unfold Construction.loadEnergy
    simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul] using h
  change (∫ x in D, s x) ≤ _
  by_cases hQ : volume.real Q = 0
  · have hQzero : volume Q = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hQ).resolve_right hQb.measure_lt_top.ne
    have hDzero : volume D = 0 := measure_mono_null hDQ hQzero
    rw [Measure.restrict_eq_zero.mpr hDzero, integral_zero_measure, hQ, mul_zero, zero_mul]
  have henergy : (∫ x in Q, f x) = volume.real Q * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) := by
    field_simp [hQ] at hv'
    linarith only [hv']
  have hupper := hbound.trans (henergy ▸ mul_le_mul_of_nonneg_left hload hvol)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div _ _ (Construction.loadEnergy σ p q), le_div_iff₀ hlam]
  calc
    (∫ x in D, s x) * lam ≤ (2 * lam) * (∫ x in D, s x) := by
      rw [mul_comm (∫ x in D, s x)]
      exact mul_le_mul_of_nonneg_right (by linarith only [hlam]) hs0
    _ ≤ volume.real Q * (M * Construction.loadEnergy σ p q) := hupper
    _ = _ := by ring

end IsotropicDrift.Foundations.GaugeSens
