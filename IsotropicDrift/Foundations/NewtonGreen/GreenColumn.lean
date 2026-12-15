/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.FundamentalMass
public import IsotropicDrift.Foundations.NewtonGreen.LocalBounds
public import PDEFoundation.Analysis.CompactSupportLocalIBP

/-! # Weak Green columns on a ball

Section 9 of an earlier version. The Newton singularity has
the expected weak first derivative, while the image is smooth through the ball.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set

noncomputable section

variable {d : ℕ}

/-- Joint measurability of the regular image. -/
theorem measurable_ballGreenImage (c : Vec d) (R : ℝ) :
    Measurable (fun z : Vec d × Vec d => ballGreenImage c R z.1 z.2) := by
  have hm (f : Vec d × Vec d → Vec d) (hf : Measurable f) :
      Measurable (fun z => vecNormSq (f z)) := continuous_vecNormSq.measurable.comp hf
  have h₁ : Measurable (fun z : Vec d × Vec d => z.1 - c) := measurable_fst.sub measurable_const
  have h₂ : Measurable (fun z : Vec d × Vec d => z.2 - c) := measurable_snd.sub measurable_const
  have hd : Measurable (fun z : Vec d × Vec d => vecDot (z.1 - c) (z.2 - c)) :=
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_fst.sub continuous_const)).mul
        ((continuous_apply i).comp (continuous_snd.sub continuous_const))).measurable
  have hk : Measurable (fun z : Vec d × Vec d => kelvinDenominator R (z.1 - c) (z.2 - c)) :=
    (measurable_const.sub (measurable_const.mul hd)).add (((hm _ h₁).mul (hm _ h₂)).div_const _)
  exact measurable_const.mul (hk.pow_const _)

/-- Joint measurability of the explicit Green kernel. -/
theorem measurable_ballGreen (c : Vec d) (R : ℝ) :
    Measurable (fun z : Vec d × Vec d => ballGreen c R z.1 z.2) :=
  (measurable_fundamental.comp (measurable_fst.sub measurable_snd)).sub
    (measurable_ballGreenImage c R)

/-- Joint measurability of the evaluation derivative of the Green kernel. -/
theorem measurable_ballGreenDeriv (c : Vec d) (R : ℝ) (i : Fin d) :
    Measurable (fun z : Vec d × Vec d => ballGreenDeriv c R i z.1 z.2) :=
  (((measurable_pi_apply i).comp measurable_newtonKernel).comp
    (measurable_fst.sub measurable_snd)).neg.sub
      (measurable_fderiv_apply_const ℝ _ (basisVec i, 0))

/-- The coordinate gradient of a Green column, in the distributional sense
on the solve ball. -/
theorem hasWeakGradientOn_ballGreen (hd : 3 ≤ d) {c p : Vec d} {R : ℝ}
    (hR : 0 < R) (hp : p ∈ euclideanBall c R) :
    HasWeakGradientOn (euclideanBall c R) (fun x => ballGreen c R x p)
      (fun x i => ballGreenDeriv c R i x p) := by
  let B := euclideanBall c R
  let F : Vec d → ℝ := fun x => fundamental (x - p)
  let I : Vec d → ℝ := fun x => ballGreenImage c R x p
  let K (i : Fin d) : Vec d → ℝ := fun x => newtonKernel (x - p) i
  let J (i : Fin d) : Vec d → ℝ := fun x => ballGreenImageDeriv c R i x p
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hi (x : Vec d) (hx : x ∈ B) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec d × Vec d => ballGreenImage c R z.1 z.2) (x, p) :=
    contDiffAt_ballGreenImage_of_mem hR (euclideanBall_subset_euclideanClosedBall _ _ hx) hp
  have hi₁ : ContDiffOn ℝ 1 I B := by
    intro x hx
    have hc : ContDiffAt ℝ 1 (fun z : Vec d × Vec d => ballGreenImage c R z.1 z.2) (x, p) :=
      (hi x hx).of_le (by exact_mod_cast le_top)
    exact (hc.comp x (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  intro i f hf hfc hfs
  let φ : WeakTestFunction B := ⟨f, hf, hfc, hfs⟩
  let D := euclideanCoordDeriv i f
  have hD := contDiff_euclideanCoordDeriv hf i
  have hDc := hasCompactSupport_euclideanCoordDeriv hfc i
  have hDs : tsupport D ⊆ B := (tsupport_euclideanCoordDeriv_subset_tsupport i f).trans hfs
  have hFi : Integrable (fun x => F x * D x) := by
    have heq (x : Vec d) : fundamental (x - p) = fundamental (p - x) := by
      rw [← neg_sub p x, fundamental_neg]
    simpa only [F, heq] using integrable_fundamentalPotential_integrand hd hD.continuous hDc p
  have hKi : Integrable (fun x => K i x * f x) := by
    have hneg (x : Vec d) : newtonKernel (x - p) i = -newtonKernel (p - x) i := by
      rw [← neg_sub p x, newtonKernel_eq, newtonKernel_eq, vecEuclideanNorm_neg]
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have h := (PDE.NewtonRepresentation.integrable_newtonKernel_apply_mul (by omega : 0 < d)
      hf.continuous hfc i p).neg
    change Integrable (fun x => -(newtonKernel (p - x) i * f x)) at h
    simpa only [K, hneg, neg_mul] using h
  have hIBP := integral_mul_weakTestFunction_partialDeriv_eq_neg_integral_fderiv_mul hB hi₁ φ i
  change (∫ x in B, I x * D x) = -∫ x in B, euclideanCoordDeriv i I x * f x at hIBP
  have hI : ContinuousOn I (euclideanClosedBall c R) := by
    intro x hx
    have hpair : ContinuousAt (fun y : Vec d => (y, p)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ((contDiffAt_ballGreenImage_of_mem hR hx hp).continuousAt.comp (f := fun y : Vec d => (y, p)) hpair).continuousWithinAt
  have hJ : ContinuousOn (J i) (euclideanClosedBall c R) := by
    intro x hx
    have hpair : ContinuousAt (fun y : Vec d => (y, p)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ((((contDiffAt_ballGreenImage_of_mem hR hx hp).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).comp (f := fun y : Vec d => (y, p)) hpair).continuousWithinAt
  have hcompact := isCompact_euclideanClosedBall c hR.le
  have hsub : B ⊆ euclideanClosedBall c R := euclideanBall_subset_euclideanClosedBall _ _
  have hIi : IntegrableOn (fun x => I x * D x) B :=
    ((hI.mul hD.continuous.continuousOn).integrableOn_compact hcompact).mono_set hsub
  have hJi : IntegrableOn (fun x => J i x * f x) B :=
    ((hJ.mul hf.continuous.continuousOn).integrableOn_compact hcompact).mono_set hsub
  rw [setIntegral_congr_fun hB.measurableSet (g := fun x => J i x * f x)
    (fun x hx => congrArg (· * f x)
      (euclideanCoordDeriv_ballGreenImage hR (hsub hx) hp i))] at hIBP
  have hNewton : (∫ x in B, F x * D x) = ∫ x in B, K i x * f x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hDs h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h)), mul_zero])]
    exact integral_fundamental_coordDeriv hd hf hfc p i
  change (∫ x in B, (F x - I x) * D x) = -∫ x in B, (-K i x - J i x) * f x
  simp_rw [sub_mul, neg_mul]
  have hKi' : IntegrableOn (fun x => -(K i x * f x)) B := hKi.neg.integrableOn
  rw [integral_sub hFi.integrableOn hIi, integral_sub hKi' hJi, integral_neg,
    hIBP, hNewton]
  ring

end

end IsotropicDrift.Foundations.NewtonGreen
