/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.ScalarCoefficient
public import CZStatements.General
import PDEFoundation.Measure.ForcingScale
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Raw-norm interior Calderón–Zygmund estimate

The general EllipticRegularityLean estimate is applied with scalar coefficients
in a sufficiently short interval, and the fixed unit and half-ball
volume factors are made explicit.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private noncomputable def meanNormFactor {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) : ℝ :=
  ((volume U)⁻¹ ^ (1 / p).toReal).toReal

private theorem meanNormFactor_pos {d : ℕ} {U : Set (Vec d)} (h₀ : volume U ≠ 0)
    (htop : volume U ≠ ⊤) (p : ℝ≥0∞) : 0 < meanNormFactor U p := by
  unfold meanNormFactor
  have H := ENNReal.rpow_pos (p := (1 / p).toReal) (ENNReal.inv_pos.mpr htop) (ENNReal.inv_ne_top.mpr h₀)
  exact ENNReal.toReal_pos H.ne' (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr h₀))

private theorem meanNorm_eq_factor {d : ℕ} {U : Set (Vec d)} (hU : volume U < ⊤) {p : ℝ≥0∞}
    {F : Vec d → Vec d}
    (hF : MemLp (fun x => vecEuclideanNorm (F x)) p (normalizedVolumeOn U)) :
    euclideanFieldLpMeanNormOn U p F hF =
      meanNormFactor U p * (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U)).toReal := by
  rw [euclideanFieldLpMeanNormOn, lpMeanNormOn_eq_toReal,
    eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hU p, ENNReal.toReal_mul]
  rfl

private theorem grad_norm_memLp_two {d : ℕ} {U : Set (Vec d)} (u : H1Function U) :
    MemLp (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U) := by
  have h := gradMemLpOn_iff_memLp_toHilbertVecField.mp u.toW1pFunction.gradMemLp
  have he : (fun x => vecEuclideanNorm (u.grad x)) = fun x => ‖toHilbertVecField u.grad x‖ := by
    funext x
    rw [HilbertVec.norm_eq_vecEuclideanNorm]
    rfl
  rw [he]
  exact h.norm

/-- For each finite (qge2), an interior ball estimate holds for
scalar coefficients in a dimension- and exponent-dependent interval
above one. Both input norms here use raw volume. -/
theorem exists_scalarCZ_unitBall {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 2 ≤ q) :
    let U := euclideanBall (0 : Vec d) 1
    let V := euclideanBall (0 : Vec d) (1 / 2)
    let p := ENNReal.ofReal q
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ (k : Vec d → ℝ), AEMeasurable k (volumeOn U) → (∀ x ∈ U, 1 ≤ k x ∧ k x ≤ 1 + η) →
      ∀ (u : H1Function U) (F : Vec d → Vec d),
        AEMeasurable F (volumeOn U) →
        MemLp (fun x => vecEuclideanNorm (F x)) p (volumeOn U) →
        IsWeakDivergenceFormSolutionOn (fun x => k x • (1 : Mat d)) U u 0 F →
        MemLp (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn V) ∧
        (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn V)).toReal ≤ K *
          ((eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal +
           (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U)).toReal) := by
  let U := euclideanBall (0 : Vec d) 1
  let V := euclideanBall (0 : Vec d) (1 / 2)
  let p := ENNReal.ofReal q
  obtain ⟨C, hC, hcz⟩ := exists_calderonZygmund d hd 2 (by norm_num)
  have hCp : 0 < C * q := mul_pos (by linarith) (by linarith)
  let η := min 1 (1 / (C * q))
  have hη : 0 < η := lt_min one_pos (one_div_pos.mpr hCp)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηC : η ≤ 1 / (C * q) := min_le_right _ _
  have hU₀ := (volume_euclideanBall_pos (0 : Vec d) zero_lt_one).ne'
  have hUtop := volume_euclideanBall_ne_top (0 : Vec d) zero_le_one
  have hV₀ := (volume_euclideanBall_pos (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hVtop := volume_euclideanBall_ne_top (0 : Vec d) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let A := meanNormFactor U 2
  let B := meanNormFactor U p
  let D := meanNormFactor V p
  have hA : 0 < A := meanNormFactor_pos hU₀ hUtop _
  have hB : 0 < B := meanNormFactor_pos hU₀ hUtop _
  have hD : 0 < D := meanNormFactor_pos hV₀ hVtop _
  let K := (C / D) * (A + q * B)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨η, K, hη, hK, ?_⟩
  intro k hm hk u F hFm hF hsol
  let a := fun x => k x • (1 : Mat d)
  have hameas (i j : Fin d) : AEMeasurable (fun x => a x i j) (volumeOn U) :=
    hm.mul aemeasurable_const
  have haEll : ∀ᵐ x ∂volumeOn U, IsEllipticMatrix 1 2 (a x) := by
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) 1)] with x hx
    exact isEllipticMatrix_scalarIdentity (hk x hx).1 ((hk x hx).2.trans (by linarith))
  let : IsFiniteMeasure (volumeOn U) :=
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) zero_lt_one).isFiniteMeasure_volumeOn
  have hki : IntegrableOn k U := by
    apply (MemLp.of_bound (p := (1 : ℝ≥0∞)) hm.aestronglyMeasurable (1 + η) _).integrable le_rfl
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) 1)] with x hx
    rw [Real.norm_of_nonneg (zero_le_one.trans (hk x hx).1)]
    exact (hk x hx).2
  obtain ⟨ha₀, hav₁, hav₂⟩ := average_scalarIdentity_range
    (measurableSet_euclideanBall (0 : Vec d) 1) hU₀.pos hUtop hki hk
  have hapert : ∀ᵐ x ∂volumeOn U, IsMatrixPerturbationLE (1 / (C * q)) (a x)
      (fun i j => integralAverage U (fun y => a y i j)) := by
    rw [ha₀]
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) 1)] with x hx
    apply isMatrixPerturbationLE_scalarIdentity
    have H : |k x - integralAverage U k| ≤ η := abs_le.mpr ⟨by linarith [(hk x hx).1], by linarith [(hk x hx).2]⟩
    exact H.trans hηC
  obtain ⟨_, hgrad, H⟩ := hcz q hq a hameas haEll hapert u F
    (fun i => (hFm.eval i).aestronglyMeasurable) hF hsol
  have hm₂ := memLp_normalizedVolumeOn_of_memLpOn (grad_norm_memLp_two u) hU₀.pos
  rw [sqrt_integralAverage_vecNormSq_eq_euclideanFieldLpMeanNormOn_two hm₂,
    meanNorm_eq_factor hVtop.lt_top, meanNorm_eq_factor hUtop.lt_top, meanNorm_eq_factor hUtop.lt_top] at H
  let X := (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal
  let Y := (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U)).toReal
  change D * _ ≤ C * (A * X + q * (B * Y)) at H
  refine ⟨hgrad, ?_⟩
  have hx : 0 ≤ X := ENNReal.toReal_nonneg
  have hy : 0 ≤ Y := ENNReal.toReal_nonneg
  have hxB : A * X + q * (B * Y) ≤ (A + q * B) * (X + Y) := by
    have h := mul_nonneg hA.le hy
    have h' := mul_nonneg (mul_nonneg (by linarith : 0 ≤ q) hB.le) hx
    nlinarith
  apply (le_of_mul_le_mul_left ?_ hD)
  calc
    _ ≤ C * (A * X + q * (B * Y)) := H
    _ ≤ C * ((A + q * B) * (X + Y)) := mul_le_mul_of_nonneg_left hxB (by linarith)
    _ = _ := by
      change C * ((A + q * B) * (X + Y)) = D * (K * (X + Y))
      dsimp only [K]
      field_simp

end IsotropicDrift.Foundations.Bogovskii
