/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.Pullback
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare

/-!
# Transport of subcritical Sobolev bounds through a chart

This is the exponent-varying analogue of the squared transport used for
The distortion uses Euclidean energy and the product-measure
Jacobian bounds for the chart.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ} {A B : Set (Vec d)} {f g : Vec d → Vec d}

/-- A model Sobolev estimate transfers through a smooth chart,
with the two Lipschitz volume distortions and the derivative bound. -/
theorem sobolev_poincare_of_chart {K L : ℝ≥0} {M s : ℝ} {C p : ℝ≥0∞}
    (hs : 1 ≤ s) (hA : IsOpen A) (hB : IsOpen B)
    (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f) (hgm : Measurable g)
    (hAB : MapsTo f A B) (hBA : MapsTo g B A)
    (hgf : LeftInvOn g f A) (hfg : LeftInvOn f g B)
    (hLf : LipschitzOnWith K f A) (hLg : LipschitzOnWith L g B)
    (hM : 0 ≤ M)
    (hDer : ∀ x ∈ A, (∑ i : Fin d, vecNormSq (fderiv ℝ f x (basisVec i))) ≤ M)
    (hP : ∀ v : W1pFunction A (ENNReal.ofReal s),
      ∃ c : ℝ, eLpNormOn A p (fun x => v x - c) ≤
        C * euclideanFieldELpNormOn A (ENNReal.ofReal s) v.grad)
    (u : W1pFunction B (ENNReal.ofReal s)) :
    ∃ c : ℝ, eLpNormOn B p (fun x => u x - c) ≤
      (((K : ℝ≥0∞) ^ d) ^ (1 / p.toReal) * C * ENNReal.ofReal (Real.sqrt M) *
        ((L : ℝ≥0∞) ^ d) ^ (1 / s)) * euclideanFieldELpNormOn B (ENNReal.ofReal s) u.grad := by
  have hcoord (x : Vec d) (hx : x ∈ A) (i j : Fin d) :
      |(fderiv ℝ f x (basisVec i)) j| ≤ Real.sqrt M := by
    apply Real.abs_le_sqrt
    refine (sq_apply_le_vecNormSq _ _).trans ?_
    exact (Finset.single_le_sum
      (f := fun i => vecNormSq (fderiv ℝ f x (basisVec i)))
      (fun _ _ => vecNormSq_nonneg _) (Finset.mem_univ i)).trans (hDer x hx)
  let v := pullbackW1p hs hA hB hf hfm hAB hgf hLg (Real.sqrt_nonneg M) hcoord u
  obtain ⟨c, hc⟩ := hP v
  let U₀ := fun x => u x - c
  let V₀ := fun x => v x - c
  let B₀ := fun x => vecEuclideanNorm (u.grad x)
  let A₀ := fun x => vecEuclideanNorm (v.grad x)
  have hEqu : U₀ =ᵐ[volumeOn B] V₀ ∘ g := by
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    change u x - c = u (f (g x)) - c
    rw [hfg hx]
  have hB₀ : MemLpOn B (ENNReal.ofReal s) B₀ := u.gradMemLp.memLp_vecEuclideanNorm
  have ha : AEStronglyMeasurable A₀ (volumeOn A) :=
    v.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable
  have hbA : AEStronglyMeasurable (B₀ ∘ f) (volumeOn A) :=
    (comp_memLpOn hfm hAB hgf hLg hB₀).aestronglyMeasurable
  have hpt (x : Vec d) (hx : x ∈ A) : A₀ x ≤ Real.sqrt M * (B₀ ∘ f) x := by
    have hsq : A₀ x ^ 2 ≤ M * (B₀ (f x)) ^ 2 := by
      dsimp only [A₀, B₀, pullbackW1p]
      rw [vecEuclideanNorm_sq, vecEuclideanNorm_sq, mul_comm M]
      exact (vecNormSq_pullbackGradient_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (hDer x hx) (vecNormSq_nonneg _))
    apply (sq_le_sq₀ (vecEuclideanNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (vecEuclideanNorm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hM]
    exact hsq
  have hA₀ : eLpNorm A₀ (ENNReal.ofReal s) (volumeOn A) ≤
      ENNReal.ofReal (Real.sqrt M) * (((L : ℝ≥0∞)^d) ^ (1 / s) *
        eLpNorm B₀ (ENNReal.ofReal s) (volumeOn B)) := by
    calc
      _ ≤ eLpNorm (Real.sqrt M • (B₀ ∘ f)) (ENNReal.ofReal s) (volumeOn A) := by
        apply eLpNorm_mono_ae_real ha
        filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact hpt x hx
      _ = ENNReal.ofReal (Real.sqrt M) * eLpNorm (B₀ ∘ f) (ENNReal.ofReal s) (volumeOn A) := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg M)]
      _ ≤ _ := by
        apply mul_le_mul_right
        simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hs)] using
          eLpNorm_comp_le_of_inverse (p := ENNReal.ofReal s) hfm hAB hgf hLg hB₀.aestronglyMeasurable
  refine ⟨c, ?_⟩
  change eLpNorm U₀ p (volumeOn B) ≤ _
  rw [eLpNorm_congr_ae hEqu]
  calc
    _ ≤ (((K : ℝ≥0∞)^d) ^ (1 / p.toReal)) * eLpNorm V₀ p (volumeOn A) :=
      eLpNorm_comp_le_of_inverse hgm hBA hfg hLf
        (v.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const)
    _ ≤ (((K : ℝ≥0∞)^d) ^ (1 / p.toReal)) *
        (C * eLpNorm A₀ (ENNReal.ofReal s) (volumeOn A)) :=
      mul_le_mul_right hc _
    _ ≤ (((K : ℝ≥0∞)^d) ^ (1 / p.toReal)) *
        (C * (ENNReal.ofReal (Real.sqrt M) * (((L : ℝ≥0∞)^d) ^ (1 / s) *
          eLpNorm B₀ (ENNReal.ofReal s) (volumeOn B)))) :=
      mul_le_mul_right (mul_le_mul_right hA₀ _) _
    _ = _ := by dsimp only [B₀, euclideanFieldELpNormOn, eLpNormOn]; ac_rfl

end IsotropicDrift.Foundations.Poincare
