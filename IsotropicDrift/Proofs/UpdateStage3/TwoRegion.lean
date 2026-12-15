/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.Algebra

/-!
# `L²` bounds from pointwise bounds on two regions (Section 11)

A field bounded by `a₁` off the strip `Σ` and by `a₂` on it has `∫_S |G|² ≤ a₁² V + a₂² W`, where
`V` bounds the volume of `S ∖ Σ` and `W` that of `S ∩ Σ`.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- **Two-region `L²` bound.** -/
theorem stage3_sq_two_region {S Sg : Set (Vec d)} (hS : MeasurableSet S) (hSg : MeasurableSet Sg)
    {G : Vec d → Vec d} (hG : VecMemLp 2 S G) {a1 a2 V W : ℝ}
    (h1 : ∀ x ∈ S \ Sg, vecEuclideanNorm (G x) ≤ a1) (h2 : ∀ x ∈ S, vecEuclideanNorm (G x) ≤ a2)
    (hSfin : volume S ≠ ⊤) (hV : volume.real (S \ Sg) ≤ V) (hW : volume.real (S ∩ Sg) ≤ W) :
    ∫ x in S, vecNormSq (G x) ≤ a1 ^ 2 * V + a2 ^ 2 * W := by
  have hi := stage3_integrableOn_vecNormSq hG
  have hSD : MeasurableSet (S \ Sg) := hS.diff hSg
  have hSI : MeasurableSet (S ∩ Sg) := hS.inter hSg
  have hfin1 : volume (S \ Sg) ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono sdiff_subset)
  have hfin2 : volume (S ∩ Sg) ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
  have hsq : ∀ x, vecNormSq (G x) = vecEuclideanNorm (G x) ^ 2 := fun x => by
    unfold vecEuclideanNorm; exact (Real.sq_sqrt (vecNormSq_nonneg _)).symm
  have e : ∫ x in S, vecNormSq (G x) =
      (∫ x in S \ Sg, vecNormSq (G x)) + ∫ x in S ∩ Sg, vecNormSq (G x) := by
    rw [add_comm]
    exact (integral_inter_add_sdiff hSg hi).symm
  have b1 : ∫ x in S \ Sg, vecNormSq (G x) ≤ a1 ^ 2 * V := by
    calc ∫ x in S \ Sg, vecNormSq (G x) ≤ ∫ x in S \ Sg, a1 ^ 2 := by
          refine setIntegral_mono_on (hi.mono_set sdiff_subset) (integrableOn_const hfin1) hSD
            fun x hx => ?_
          rw [hsq]
          exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (h1 x hx) 2
      _ = a1 ^ 2 * volume.real (S \ Sg) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ a1 ^ 2 * V := mul_le_mul_of_nonneg_left hV (by positivity)
  have b2 : ∫ x in S ∩ Sg, vecNormSq (G x) ≤ a2 ^ 2 * W := by
    calc ∫ x in S ∩ Sg, vecNormSq (G x) ≤ ∫ x in S ∩ Sg, a2 ^ 2 := by
          refine setIntegral_mono_on (hi.mono_set inter_subset_left) (integrableOn_const hfin2) hSI
            fun x hx => ?_
          rw [hsq]
          exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (h2 x hx.1) 2
      _ = a2 ^ 2 * volume.real (S ∩ Sg) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ a2 ^ 2 * W := mul_le_mul_of_nonneg_left hW (by positivity)
  linarith only [e, b1, b2]

/-- **Two-region `L²` bound, almost everywhere version.** -/
theorem stage3_sq_two_region_ae {S Sg : Set (Vec d)} (hS : MeasurableSet S)
    (hSg : MeasurableSet Sg) {G : Vec d → Vec d} (hG : VecMemLp 2 S G) {a1 a2 V W : ℝ}
    (h1 : ∀ᵐ x ∂volume.restrict S, x ∉ Sg → vecEuclideanNorm (G x) ≤ a1)
    (h2 : ∀ᵐ x ∂volume.restrict S, vecEuclideanNorm (G x) ≤ a2)
    (hSfin : volume S ≠ ⊤) (hV : volume.real (S \ Sg) ≤ V) (hW : volume.real (S ∩ Sg) ≤ W) :
    ∫ x in S, vecNormSq (G x) ≤ a1 ^ 2 * V + a2 ^ 2 * W := by
  have hi := stage3_integrableOn_vecNormSq hG
  have hSD : MeasurableSet (S \ Sg) := hS.diff hSg
  have hSI : MeasurableSet (S ∩ Sg) := hS.inter hSg
  have hfin1 : volume (S \ Sg) ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono sdiff_subset)
  have hfin2 : volume (S ∩ Sg) ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono inter_subset_left)
  have hsq : ∀ x, vecNormSq (G x) = vecEuclideanNorm (G x) ^ 2 := fun x => by
    unfold vecEuclideanNorm; exact (Real.sq_sqrt (vecNormSq_nonneg _)).symm
  have e : ∫ x in S, vecNormSq (G x) =
      (∫ x in S \ Sg, vecNormSq (G x)) + ∫ x in S ∩ Sg, vecNormSq (G x) := by
    rw [add_comm]
    exact (integral_inter_add_sdiff hSg hi).symm
  have h1' : ∀ᵐ x ∂volume.restrict (S \ Sg), vecNormSq (G x) ≤ a1 ^ 2 := by
    have := (ae_restrict_iff' hS).mp h1
    refine (ae_restrict_iff' hSD).mpr (this.mono fun x hx hxm => ?_)
    rw [hsq]
    exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hx hxm.1 hxm.2) 2
  have h2' : ∀ᵐ x ∂volume.restrict (S ∩ Sg), vecNormSq (G x) ≤ a2 ^ 2 := by
    have := (ae_restrict_iff' hS).mp h2
    refine (ae_restrict_iff' hSI).mpr (this.mono fun x hx hxm => ?_)
    rw [hsq]
    exact pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hx hxm.1) 2
  have b1 : ∫ x in S \ Sg, vecNormSq (G x) ≤ a1 ^ 2 * V := by
    calc ∫ x in S \ Sg, vecNormSq (G x) ≤ ∫ x in S \ Sg, a1 ^ 2 :=
          integral_mono_ae (hi.mono_set sdiff_subset) (integrableOn_const hfin1) h1'
      _ = a1 ^ 2 * volume.real (S \ Sg) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ a1 ^ 2 * V := mul_le_mul_of_nonneg_left hV (by positivity)
  have b2 : ∫ x in S ∩ Sg, vecNormSq (G x) ≤ a2 ^ 2 * W := by
    calc ∫ x in S ∩ Sg, vecNormSq (G x) ≤ ∫ x in S ∩ Sg, a2 ^ 2 :=
          integral_mono_ae (hi.mono_set inter_subset_left) (integrableOn_const hfin2) h2'
      _ = a2 ^ 2 * volume.real (S ∩ Sg) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ a2 ^ 2 * W := mul_le_mul_of_nonneg_left hW (by positivity)
  linarith only [e, b1, b2]

/-- `|a + b + c|² ≤ 4 (|a|² + |b|² + |c|²)` for vectors. -/
theorem stage3_normSq_add3_le (a b c : Vec d) :
    vecNormSq (a + b + c) ≤ 4 * (vecNormSq a + vecNormSq b + vecNormSq c) := by
  have h1 := vecNormSq_add_le (a + b) c
  have h2 := vecNormSq_add_le a b
  nlinarith only [h1, h2, vecNormSq_nonneg a, vecNormSq_nonneg b, vecNormSq_nonneg c]

end IsotropicDrift.UpdateStage3
