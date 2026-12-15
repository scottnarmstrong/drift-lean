/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FieldStep
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The product estimate for a field update

The potential is read only on the annulus where the cutoff varies.
The size of the correction is its scalar norm times the cutoff
gradient bound.
-/

public section

open Set Filter MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U A : Set (Vec d)}

/-- The elementary field update is bounded by the field norm plus the
annular potential norm times the Lipschitz bound of the cutoff. -/
theorem fillFieldStep_norm {t : ℝ≥0∞} (ht : 1 ≤ t)
    {ξ P : Vec d → ℝ} {Y : Vec d → Vec d} {L : ℝ}
    (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hξ : Measurable ξ) (hRange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hL : 0 ≤ L) (hGrad : ∀ x, vecEuclideanNorm (classicalGradient ξ x) ≤ L)
    (hOff : ∀ x ∉ A, classicalGradient ξ x = 0)
    (hP : MemLp P t (volumeOn A)) (hY : VecMemLp t U Y) :
    VecMemLp t U (fillFieldStep ξ P Y) ∧
      vecLpNorm t U (fillFieldStep ξ P Y) ≤
        vecLpNorm t U Y + ENNReal.ofReal L * eLpNorm P t (volumeOn A) := by
  let μ := volumeOn U
  let Q := A.indicator P
  let F := fillFieldStep ξ Q Y
  have hQ : MemLp Q t μ := by
    apply (memLp_indicator_iff_restrict hA).mpr
    rw [show μ.restrict A = volumeOn A from Measure.restrict_restrict_of_subset hAU]
    exact hP
  have hQnorm : eLpNorm Q t μ = eLpNorm P t (volumeOn A) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA, show μ.restrict A = volumeOn A from
      Measure.restrict_restrict_of_subset hAU]
  have he : F = fillFieldStep ξ P Y := by
    funext x
    by_cases hx : x ∈ A
    · change fillFieldStep ξ (A.indicator P) Y x = _
      simp only [fillFieldStep, indicator_of_mem hx]
    · simp only [F, fillFieldStep, hOff x hx, smul_zero]
  have hYnorm : MemLp (fun x => vecEuclideanNorm (Y x)) t μ :=
    (show GradMemLpOn U t Y from hY).memLp_vecEuclideanNorm
  have hg (i : Fin d) : Measurable (fun x => classicalGradient ξ x i) :=
    measurable_fderiv_apply_const ℝ ξ (basisVec i)
  have hFm : AEMeasurable F μ := by
    apply AEMeasurable.of_eval
    intro i
    change AEMeasurable (fun x => (1 - ξ x) * Y x i + Q x * classicalGradient ξ x i) μ
    exact ((measurable_const.sub hξ).aemeasurable.mul (hY i).aemeasurable).add
      (hQ.aemeasurable.mul (hg i).aemeasurable)
  have hFn : AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) μ :=
    (continuous_vecEuclideanNorm.measurable.comp_aemeasurable hFm).aestronglyMeasurable
  have hpt (x : Vec d) : vecEuclideanNorm (F x) ≤ vecEuclideanNorm (Y x) + L * |Q x| := by
    have hξ₀ := (hRange x).1
    have hξ₁ := (hRange x).2
    calc
      vecEuclideanNorm (F x) ≤
          vecEuclideanNorm ((1 - ξ x) • Y x) + vecEuclideanNorm (Q x • classicalGradient ξ x) :=
        vecEuclideanNorm_add_le _ _
      _ = (1 - ξ x) * vecEuclideanNorm (Y x) + |Q x| * vecEuclideanNorm (classicalGradient ξ x) := by
        rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr hξ₁)]
      _ ≤ 1 * vecEuclideanNorm (Y x) + |Q x| * L :=
        add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ hξ₀) (vecEuclideanNorm_nonneg _))
          (mul_le_mul_of_nonneg_left (hGrad x) (abs_nonneg _))
      _ = _ := by rw [one_mul, mul_comm |Q x|]
  let G := fun x => vecEuclideanNorm (Y x) + L * |Q x|
  have hG : MemLp G t μ := hYnorm.add (hQ.norm.const_mul L)
  have hFmem : MemLp (fun x => vecEuclideanNorm (F x)) t μ := hG.mono' hFn
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]; exact hpt x)
  have hFn' : VecMemLp t U F := by
    intro i
    refine hFmem.mono' ((AEMeasurable.eval hFm i).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      exact (norm_le_pi_norm (F x) i).trans (norm_le_vecEuclideanNorm (F x))
  rw [← he]
  refine ⟨hFn', ?_⟩
  have ht₀ : ∀ x, 0 ≤ G x := fun x =>
    add_nonneg (vecEuclideanNorm_nonneg _) (mul_nonneg hL (abs_nonneg _))
  have hle : vecLpNorm t U F ≤ eLpNorm G t μ := by
    apply eLpNorm_mono_ae hFn
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (ht₀ x)]
      exact hpt x
  refine hle.trans ((eLpNorm_add_le ht).trans ?_)
  apply add_le_add_right
  rw [← hQnorm]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hQ.norm.const_mul L).aestronglyMeasurable ?_ _
  exact Eventually.of_forall fun x => by
    change ‖L * ‖Q x‖‖ ≤ L * ‖Q x‖
    rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]

end IsotropicDrift.Construction

end
