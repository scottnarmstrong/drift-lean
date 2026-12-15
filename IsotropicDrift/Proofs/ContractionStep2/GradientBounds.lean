/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.HarnackFaces
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.GaugeSens.ValueTerm
import IsotropicDrift.Foundations.GaugeSens.BlockIdentities
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.MainDeduction.EquationScale
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Module

/-! # The passage from potential gradients to the gauge estimate (Section 10) -/

public section

open PDE Matrix Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem potential_fields_pointwise_le (c : Mat d) (hc : IsUnit (symmPart c).det)
    (hc₂ : matOpNorm c ≤ 2) (u v : Vec d) :
    Real.sqrt (vecNormSq u + vecNormSq v + vecNormSq (u + v) +
      vecNormSq (c *ᵥ u - cᵀ *ᵥ v)) ≤ 5 * Real.sqrt (vecNormSq u + vecNormSq v) := by
  let S := vecNormSq u + vecNormSq v
  let X := u + v
  let Y := c *ᵥ u - cᵀ *ᵥ v
  have hS : 0 ≤ S := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have h := GaugeSens.cgBlock_mulVec_potentials_norm_le c hc hc₂ u (-v)
  dsimp only at h
  rw [GaugeSens.cgBlock_mulVec_potentials _ hc, mulVec_neg, ← sub_eq_add_neg, sub_neg_eq_add,
    vecEuclideanNorm_neg] at h
  change Real.sqrt ((Sum.elim Y X) ⬝ᵥ Sum.elim Y X) ≤ _ at h
  rw [sumElim_dotProduct_sumElim] at h
  change Real.sqrt (vecNormSq Y + vecNormSq X) ≤ _ at h
  have hroot :
      vecNormSq Y + vecNormSq X ≤ (3 * (vecEuclideanNorm u + vecEuclideanNorm v)) ^ 2 :=
    (Real.sqrt_le_iff.mp h).2
  have hnormSq : (vecEuclideanNorm u + vecEuclideanNorm v) ^ 2 ≤ 2 * S := by
    have hu := vecEuclideanNorm_sq u
    have hv := vecEuclideanNorm_sq v
    dsimp only [S]
    nlinarith only [sq_nonneg (vecEuclideanNorm u - vecEuclideanNorm v), hu, hv]
  change Real.sqrt (S + vecNormSq X + vecNormSq Y) ≤ 5 * Real.sqrt S
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hS]
  rw [mul_pow] at hroot
  linarith only [hroot, hnormSq, hS]

private theorem continuous_potential_fields :
    Continuous (fun t : Mat d × (Vec d × Vec d) =>
      Real.sqrt (vecNormSq t.2.1 + vecNormSq t.2.2 + vecNormSq (t.2.1 + t.2.2) +
        vecNormSq (t.1 *ᵥ t.2.1 - t.1ᵀ *ᵥ t.2.2))) := by
  have hc : Continuous (fun t : Mat d × (Vec d × Vec d) => t.1) := continuous_fst
  have hu : Continuous (fun t : Mat d × (Vec d × Vec d) => t.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun t : Mat d × (Vec d × Vec d) => t.2.2) := continuous_snd.comp continuous_snd
  have hn : Continuous (vecNormSq (d := d)) := by
    rw [show (vecNormSq (d := d)) = fun x => vecEuclideanNorm x ^ 2 from
      funext fun x => (vecEuclideanNorm_sq x).symm]
    exact continuous_vecEuclideanNorm.pow 2
  exact Real.continuous_sqrt.comp (((hn.comp hu).add (hn.comp hv)).add
    (hn.comp (hu.add hv)) |>.add (hn.comp ((hc.matrix_mulVec hu).sub (hc.matrix_transpose.matrix_mulVec hv))))

/-- The higher-integrability bound for the potentials controls all four terms
of the exterior expression in (S2), with the same volume normalization. -/
theorem avgLpNorm_potential_fields_le {Q K : Set (Vec d)}
    {c : Vec d → Mat d} (hc : IsCGData Q c) (hK : IsClosed K)
    (hc₂ : ∀ᵐ x ∂volume.restrict (Q \ K), matOpNorm (c x) ≤ 2)
    (u v : H1Function Q) (p : ℝ≥0∞) :
    avgLpNorm p Q ((Q \ K).indicator fun x =>
      Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
        vecNormSq (u.grad x + v.grad x) +
        vecNormSq (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)))) ≤
      ENNReal.ofReal 5 * avgLpNorm p Q ((Q \ K).indicator fun x =>
        Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))) := by
  let E := Q \ K
  let f := E.indicator fun x =>
    Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x) +
      vecNormSq (u.grad x + v.grad x) +
      vecNormSq (matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)))
  let g := E.indicator fun x => Real.sqrt (vecNormSq (u.grad x) + vecNormSq (v.grad x))
  have hE : MeasurableSet E := hc.1.measurableSet.diff hK.measurableSet
  have hsub : E ⊆ Q := sdiff_subset
  have hu := (memLp_pi_iff.mpr u.gradMemL2).aestronglyMeasurable
  have hv := (memLp_pi_iff.mpr v.gradMemL2).aestronglyMeasurable
  have hm : AEStronglyMeasurable f (volume.restrict Q) :=
    (continuous_potential_fields.comp_aestronglyMeasurable (hc.2.2.1.prodMk (hu.prodMk hv))).indicator hE
  have hE₂ : ∀ᵐ x ∂volume.restrict Q, x ∈ E → matOpNorm (c x) ≤ 2 := by
    rw [← ae_restrict_iff' hE, Measure.restrict_restrict_of_subset hsub]
    exact hc₂
  obtain ⟨μ, hμ, hEll⟩ := hc.2.2.2.2
  have hp : ∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ 5 * g x := by
    filter_upwards [hE₂, hEll] with x h₁ h₂
    by_cases hx : x ∈ E
    · simp only [f, g, indicator_of_mem hx, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact potential_fields_pointwise_le _ (isUnit_det_symmPart hμ h₂) (h₁ hx) _ _
    · simp only [f, g, indicator_of_notMem hx, norm_zero, mul_zero, le_refl]
  have hnorm : avgLpNorm p Q f ≤ avgLpNorm p Q (fun x => 5 * g x) := by
    apply eLpNorm_mono_ae_real (hm.smul_measure ((volume Q)⁻¹))
    exact Measure.ae_smul_measure hp _
  exact hnorm.trans_eq (by rw [MainDeduction.avgLpNorm_const_mul, abs_of_nonneg (by norm_num)])

/-- The variational description of the potentials supplies the attained
minimum and the two identities required by the faces-gradient estimate. -/
theorem IsCGPotentials.exists_minimizing_fields {Q : Set (Vec d)} {c : Vec d → Mat d}
    {p q : Vec d} {u v : H1Function Q} {A : Mat2 d}
    (hpot : IsCGPotentials Q c p q u v) (hA : IsCoarseGrainedMatrix Q c A) :
    ∃ (φ : H10Function Q) (g : Vec d → Vec d), IsSolZero Q g ∧
      cgEnergy Q c (fun x => p + φ.grad x) (fun x => q + g x) =
        1 / 2 * (vec2 p q ⬝ᵥ A *ᵥ vec2 p q) ∧
      (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) ∧
      (∀ᵐ x ∂volume.restrict Q, q + g x =
        matVecMul (c x) (u.grad x) - matVecMul (c x).transpose (v.grad x)) := by
  obtain ⟨φ, g, hg, hmin, hfields⟩ := hpot
  obtain ⟨hAtt, hBound⟩ := hA.2 p q
  obtain ⟨ψ, k, hk, hψ⟩ := hAtt
  have he := le_antisymm ((hmin ψ k hk).trans_eq hψ.symm) (hBound ⟨φ, g, hg, rfl⟩)
  exact ⟨φ, g, hg, he, hfields.mono fun _ h => h.1, hfields.mono fun _ h => h.2⟩

private theorem matOpNorm_le_two_of_norm_sub_one_le {a : Mat d} {c : ℝ} (hc : 2 * c ≤ 1)
    (h : ∀ v : Vec d, vecEuclideanNorm (matVecMul (a - 1) v) ≤ 2 * c * vecEuclideanNorm v) :
    matOpNorm a ≤ 2 := by
  unfold matOpNorm
  have hn : {u : Vec d | vecEuclideanNorm u ≤ 1}.Nonempty :=
    ⟨0, (vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0)).le.trans zero_le_one⟩
  apply csSup_le (hn.image _)
  rintro _ ⟨v, hv, rfl⟩
  have he : a *ᵥ v = (a - 1) *ᵥ v + v := by rw [sub_mulVec, one_mulVec, sub_add_cancel]
  change vecEuclideanNorm (a *ᵥ v) ≤ 2
  rw [he]
  refine (vecEuclideanNorm_add_le _ _).trans ((add_le_add_left (h v) _).trans ?_)
  have hnon := vecEuclideanNorm_nonneg v
  have hmul := mul_le_mul_of_nonneg_right hc hnon
  change vecEuclideanNorm v ≤ 1 at hv
  linarith only [hmul, hv]

/-- The exterior operator norm condition in (S2) follows from the
near-identity condition for the smaller obstacle in the faces estimate. -/
theorem ae_matOpNorm_le_two_of_nearIdentityOff {Q K₁ K₂ : Set (Vec d)}
    {a : Vec d → Mat d} {c : ℝ} (hc : 2 * c ≤ 1) (hsub : K₁ ⊆ K₂)
    (hnear : IsNearIdentityOff c Q K₁ a) :
    ∀ᵐ x ∂volume.restrict (Q \ K₂), matOpNorm (a x) ≤ 2 := by
  have hm : volume.restrict (Q \ K₂) ≤ volume.restrict (Q \ K₁) :=
    Measure.restrict_mono_set _ (sdiff_subset_sdiff_right hsub)
  filter_upwards [ae_mono hm hnear.2.2.2] with _ h
  exact matOpNorm_le_two_of_norm_sub_one_le hc h

end IsotropicDrift.Construction
