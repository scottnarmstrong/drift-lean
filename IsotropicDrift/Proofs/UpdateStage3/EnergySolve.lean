/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Poincare
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Foundations.RoughGradient.Embedding

/-!
# Stage 3: closing the energy estimate (Section 11)

* `stage3_vecLpNorm_sq`: `‖G‖_{L²(S)}² = ∫_S |G|²` for `G ∈ L²(S)`;
* `stage3_ellipticity_split`: on `U ∖ K`, where `𝐀 ≥ ½ Id`, `∫_{U∖K} |w|² ≤ 2 ∫_U 𝐀w·w`;
* `stage3_energy_solve`: `X ≤ B ‖∇ṽ‖`, `‖∇ṽ‖ ≤ C_f W^{1/2}`, `W ≤ 2X` give `X^{1/2} ≤ √2 C_f B`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The squared `L²` norm of a vector field as an integral. -/
theorem stage3_vecLpNorm_sq {S : Set (Vec d)} {G : Vec d → Vec d} (hG : VecMemLp 2 S G) :
    (vecLpNorm 2 S G).toReal ^ 2 = ∫ x in S, vecNormSq (G x) := by
  have hm : MemLp (fun x => vecEuclideanNorm (G x)) 2 (volume.restrict S) :=
    IsotropicDrift.Foundations.RoughGradient.memLp_vecEuclideanNorm hG
  unfold vecLpNorm
  rw [stage3_sq_toReal_eLpNorm hm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold vecEuclideanNorm
  exact Real.sq_sqrt (vecNormSq_nonneg _)

/-- On `U ∖ K` the symmetric part of `𝐀` is at least `½`, so the gradient is controlled by the
energy `∫_U 𝐀w·w`. -/
theorem stage3_ellipticity_split {U K : Set (Vec d)} (hUm : MeasurableSet U)
    (hKm : MeasurableSet K) {A : Vec d → Mat d} {w : Vec d → Vec d}
    (hw : VecMemLp 2 U w)
    (hint : IntegrableOn (fun x => vecDot (matVecMul (A x) (w x)) (w x)) U)
    (hcoer : ∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (matVecMul (A x) (w x)) (w x))
    (hell : ∀ᵐ x ∂volume.restrict (U \ K),
      (1 / 2 : ℝ) * vecNormSq (w x) ≤ vecDot (matVecMul (A x) (w x)) (w x)) :
    ∫ x in U \ K, vecNormSq (w x) ≤ 2 * ∫ x in U, vecDot (matVecMul (A x) (w x)) (w x) := by
  have hUK : U \ K ⊆ U := Set.sdiff_subset
  have hUKm : MeasurableSet (U \ K) := hUm.diff hKm
  have hwK : VecMemLp 2 (U \ K) w := fun i =>
    (hw i).mono_measure (Measure.restrict_mono_set volume hUK)
  have h1 := stage3_integrableOn_vecNormSq hwK
  have h2 : IntegrableOn (fun x => vecDot (matVecMul (A x) (w x)) (w x)) (U \ K) :=
    hint.mono_set hUK
  have h3 : ∫ x in U \ K, (1 / 2 : ℝ) * vecNormSq (w x) ≤
      ∫ x in U \ K, vecDot (matVecMul (A x) (w x)) (w x) :=
    integral_mono_ae (h1.const_mul _) h2 hell
  have h4 : ∫ x in U \ K, vecDot (matVecMul (A x) (w x)) (w x) ≤
      ∫ x in U, vecDot (matVecMul (A x) (w x)) (w x) :=
    setIntegral_mono_set hint hcoer (ae_of_all _ hUK)
  rw [integral_const_mul] at h3
  linarith only [h3, h4]

/-- **Closing the estimate**: `X ≤ B S`, `S ≤ C_f W^{1/2}`, `W ≤ 2X` give `X^{1/2} ≤ √2 C_f B`. -/
theorem stage3_energy_solve {X B Sv Cf W : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B) (hCf : 0 ≤ Cf)
    (h1 : X ≤ B * Sv) (h2 : Sv ≤ Cf * Real.sqrt W) (hW : W ≤ 2 * X) :
    Real.sqrt X ≤ Real.sqrt 2 * Cf * B := by
  have hsW : Real.sqrt W ≤ Real.sqrt 2 * Real.sqrt X := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hW
  have h3 : X ≤ B * (Cf * (Real.sqrt 2 * Real.sqrt X)) :=
    h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hsW hCf)) hB)
  have hs := Real.sq_sqrt hX
  have hs0 := Real.sqrt_nonneg X
  set r := Real.sqrt X with hr
  by_cases h0 : r = 0
  · rw [h0]; positivity
  · have hpos : 0 < r := lt_of_le_of_ne hs0 (Ne.symm h0)
    have : r * r ≤ (Real.sqrt 2 * Cf * B) * r := by nlinarith only [h3, hs]
    exact le_of_mul_le_mul_right this hpos

end IsotropicDrift.UpdateStage3
