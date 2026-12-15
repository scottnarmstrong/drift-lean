/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Sobolev.WeakDerivative
import IsotropicDrift.Foundations.NewtonForms.BallRepresentation
import IsotropicDrift.Foundations.NewtonForms.FarKernel
import IsotropicDrift.Foundations.NewtonForms.KelvinReflection
import IsotropicDrift.Foundations.NewtonForms.NewtonHessian
import IsotropicDrift.Foundations.CZ.TruncatedNewton
import IsotropicDrift.Foundations.NewtonGreen.GreenLoad

/-! # The `W^{2,p}` estimate for sources near the boundary of a ball

For a source on an annular set `A ⊂ B_{θR}(c) \ B_{R/2}(c)` the gradient of the
Dirichlet solution is the derivative of a whole-space Newtonian potential, of the
source minus its Kelvin reflection. The resulting `W^{2,p}` bound does not depend
on `θ < 1`, which is what allows the source to reach the sphere.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

private theorem ae_integrable_newtonKernel_mul (hd : 3 ≤ d) (i : Fin d) {F : Vec d → ℝ}
    (hF : Integrable F volume) :
    ∀ᵐ x ∂volume, Integrable (fun y => newtonKernel (x - y) i * F y) volume := by
  have : NeZero d := ⟨by omega⟩
  let P := fundamentalPotential (radialMollifier (d := d) 1)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    contDiff_fundamentalPotential hd (contDiff_radialMollifier d 1)
      (hasCompactSupport_radialMollifier d one_pos)
  obtain ⟨B, hB, hfar⟩ := exists_coordDeriv_fundamentalPotential_radialMollifier_le d hd
  have hex : ∀ᵐ x ∂volume, Integrable (fun y =>
      euclideanCoordDeriv i (truncatedFundamental (radialMollifier 1)) (x - y) * F y)
      volume := by
    have h := (hF.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (CZ.integrable_truncated_newton_gradient hd one_pos i)).prod_right_ae
    filter_upwards [h] with x hx
    refine hx.congr (Eventually.of_forall fun y => ?_)
    exact mul_comm _ _
  filter_upwards [hex] with x hx
  have hQ : Integrable (fun y => euclideanCoordDeriv i P (x - y) * F y) volume := by
    have hm : AEStronglyMeasurable (fun y => euclideanCoordDeriv i P (x - y)) volume :=
      ((contDiff_euclideanCoordDeriv hP i).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    refine hF.bdd_mul (c := B * (1 : ℝ) ^ (1 - (d : ℝ))) hm
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (hfar one_pos i i (x - y)).1
  have h : Integrable (fun y =>
      -(euclideanCoordDeriv i (truncatedFundamental (radialMollifier 1)) (x - y) * F y) -
        euclideanCoordDeriv i P (x - y) * F y) volume := hx.neg.sub hQ
  refine h.congr ?_
  filter_upwards [(countable_singleton x).ae_notMem volume] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h => hy h.symm
  have hder : euclideanCoordDeriv i (truncatedFundamental (radialMollifier 1)) (x - y) =
      -newtonKernel (x - y) i - euclideanCoordDeriv i P (x - y) := by
    change fderiv ℝ (fundamental - P) (x - y) (basisVec i) = _
    rw [fderiv_sub (hasFDerivAt_fundamental hd hxy).differentiableAt
      (hP.differentiable (by simp) _), sub_apply]
    change classicalGradient fundamental (x - y) i - _ = _
    rw [classicalGradient_fundamental hd hxy, Pi.neg_apply]
    rfl
  rw [hder]
  ring

private theorem hasWeakPartialDerivOn_congr_ae {U : Set (Vec d)} {j : Fin d}
    {u v g : Vec d → ℝ} (h : u =ᵐ[volume.restrict U] v)
    (hv : HasWeakPartialDerivOn U j v g) : HasWeakPartialDerivOn U j u g := by
  intro ψ hψ hψc hψs
  rw [← hv ψ hψ hψc hψs]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The estimate for a source on an annular set away from the centre and strictly
inside the ball, with a constant independent of the distance to the sphere. -/
theorem exists_ball_annulus_secondDeriv_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R p θ : ℝ}, 0 < R → 2 ≤ p → 0 < θ → θ < 1 →
      ∀ {A : Set (Vec d)}, MeasurableSet A → A ⊆ euclideanBall c (θ * R) →
      (∀ v ∈ A, R / 2 ≤ vecEuclideanNorm (v - c)) → ∀ {g : Vec d → ℝ}, Measurable g →
      MemLp g (ENNReal.ofReal p) (volume.restrict A) →
      ∀ w : H10Function (euclideanBall c R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
        w.toH1Function (A.indicator g) 0 →
      ∃ H : Vec d → Mat d,
        (∀ i j, HasWeakPartialDerivOn (euclideanBall c R) j
          (fun x => w.toH1Function.grad x i) (fun x => H x i j)) ∧
        (∀ i j, MemLp (fun x => H x i j) (ENNReal.ofReal p)
          (volumeOn (euclideanBall c R))) ∧
        ∀ i, eLpNorm (fun x => vecEuclideanNorm (H x i)) (ENNReal.ofReal p)
            (volumeOn (euclideanBall c R)) ≤
          ENNReal.ofReal (C * p) *
            eLpNorm g (ENNReal.ofReal p) (volume.restrict A) := by
  obtain ⟨CN, hCN, hN⟩ := exists_newtonPotentialDeriv_weakGradient_bound d hd
  refine ⟨2 * CN, by linarith, fun c {R p θ} hR hp hθ hθ' {A} hA hAθ hAR {g} hgm hg w hw =>
    ?_⟩
  have : NeZero d := ⟨by omega⟩
  let B := euclideanBall c R
  let T := euclideanBall c (θ * R)
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have hq2 : 2 ≤ q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm]
    exact ENNReal.ofReal_le_ofReal hp
  have hT : MeasurableSet T := measurableSet_euclideanBall _ _
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hθR : 0 < θ * R := mul_pos hθ hR
  have hTB : T ⊆ B := fun x hx => euclideanClosedBall_source_subset hR hθ hθ' (by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hθR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hθR).mp hx).le)
  have hAB : A ⊆ B := hAθ.trans hTB
  have hAc : ∀ v ∈ A, v ≠ c := by
    intro v hv h
    have h' := hAR v hv
    rw [h, sub_self] at h'
    have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by
      simp [vecEuclideanNorm, vecNormSq, vecDot]
    linarith only [h', h0, hR]
  have hAnorm : ∀ v ∈ A, vecEuclideanNorm (v - c) ≤ R := fun v hv =>
    ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (hAB hv)).le
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hAB).trans_lt (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  let g₁ : Vec d → ℝ := A.indicator g
  have hg₁ : MemLp g₁ q volume := (memLp_indicator_iff_restrict hA).mpr hg
  have hgi : IntegrableOn g A := hg.integrable hq1
  have hg₁i : Integrable g₁ volume := (integrable_indicator_iff hA).mpr hgi
  let G : Vec d → ℝ := kelvinSource c R A g
  have hGn : eLpNorm G q volume ≤ eLpNorm g q (volume.restrict A) :=
    eLpNorm_kelvinSource_le hR hp hA hAc hAnorm hgm
  have hG : MemLp G q volume := hGn.trans_lt hg.eLpNorm_lt_top
  have hGs : ∀ x ∉ euclideanClosedBall c (2 * R), G x = 0 := fun x hx =>
    kelvinSource_eq_zero hR hAR g hx
  have hGc : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_euclideanClosedBall c (by positivity : (0 : ℝ) ≤ 2 * R)) fun x hx => by
        by_contra h
        exact hx (hGs x h)
  have hg₁c : HasCompactSupport g₁ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_euclideanClosedBall c hθR.le) fun y hy => ?_
    have hyA : y ∈ A := mem_of_indicator_ne_zero hy
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hθR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hθR).mp (hAθ hyA)).le
  have hGi : Integrable G volume := by
    have h := (hG.locallyIntegrable hq1).integrableOn_isCompact hGc.isCompact
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport G)).mp h
  let F : Vec d → ℝ := g₁ - G
  have hF : MemLp F q volume := hg₁.sub hG
  have hFc : HasCompactSupport F := hg₁c.sub hGc
  have hFn : eLpNorm F q volume ≤ 2 * eLpNorm g q (volume.restrict A) := by
    refine (eLpNorm_sub_le hq1).trans ?_
    rw [two_mul, eLpNorm_indicator_eq_eLpNorm_restrict hA]
    exact add_le_add le_rfl hGn
  have hsrc : T.indicator g₁ = g₁ := by
    funext y
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      exact (indicator_of_notMem (fun h => hy (hAθ h)) g).symm
  have hg₁2 : MemLp g₁ 2 (volume.restrict T) := by
    have : IsFiniteMeasure (volume.restrict T) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (volume_euclideanBall_ne_top c hθR.le).lt_top⟩
    exact (hg₁.restrict T).mono_exponent hq2
  have hrep := ball_dirichlet_grad_ae_eq_greenGradient hd hR hθ hθ' hg₁2 w
    (by rw [hsrc]; exact hw)
  obtain ⟨C1, -, h1⟩ := abs_ballGreenImageDeriv_le d hθ.le hθ'
  have hsplit (i : Fin d) : (fun x => w.toH1Function.grad x i) =ᵐ[volume.restrict B]
      newtonPotentialDeriv i F := by
    filter_upwards [hrep,
      (integrable_ballGreenDeriv_mul hd hR hθ hθ' i
        (hg₁i.integrableOn (s := T))).prod_right_ae,
      ae_restrict_of_ae (ae_integrable_newtonKernel_mul hd i hg₁i),
      ae_restrict_of_ae (ae_integrable_newtonKernel_mul hd i hGi),
      ae_restrict_mem hBm] with x h₁ h₂ h₃ h₄ hx
    have hxc : x ∈ euclideanClosedBall c R := by
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
      exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx).le
    rw [h₁]
    have himg : Integrable (fun y => ballGreenImageDeriv c R i x y * g y)
        (volume.restrict A) := by
      refine hgi.bdd_mul (c := C1 * R ^ (1 - (d : ℝ)))
        (measurable_ballGreenImageDeriv c x R i).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hA] with y hy
      rw [Real.norm_eq_abs]
      refine h1 c x y hR hxc ?_ i
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hθR.le]
      exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hθR).mp (hAθ hy)).le
    have hNA : Integrable (fun y => newtonKernel (x - y) i * g y) (volume.restrict A) := by
      refine (h₃.restrict (s := A)).congr ?_
      filter_upwards [ae_restrict_mem hA] with y hy
      rw [show g₁ y = g y from indicator_of_mem hy g]
    have hNg : (∫ y, newtonKernel (x - y) i * g₁ y) =
        ∫ y in A, newtonKernel (x - y) i * g y := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact (indicator_mul_right A (fun y => newtonKernel (x - y) i) g).symm
    have hgreen : (∫ y in T, ballGreenDeriv c R i x y * g₁ y) =
        ∫ y in A, ballGreenDeriv c R i x y * g y := by
      have hfun : (fun y => ballGreenDeriv c R i x y * g₁ y) =
          A.indicator fun y => ballGreenDeriv c R i x y * g y :=
        funext fun y => (indicator_mul_right A (ballGreenDeriv c R i x) g).symm
      rw [hfun, setIntegral_indicator hA, inter_eq_right.mpr hAθ]
    have hnewton : newtonPotentialDeriv i F x =
        -(∫ y, newtonKernel (x - y) i * g₁ y) + ∫ y, newtonKernel (x - y) i * G y := by
      change -(∫ y, newtonKernel (x - y) i * (g₁ y - G y)) = _
      simp_rw [mul_sub]
      rw [integral_sub h₃ h₄]
      ring
    have himage := integral_ballGreenImageDeriv_mul_eq_newton hd hR hxc hA hAc hAB i g
    change (∫ y in T, ballGreenDeriv c R i x y * g₁ y) = newtonPotentialDeriv i F x
    have hNn : Integrable (fun y => -(newtonKernel (x - y) i * g y)) (volume.restrict A) :=
      hNA.neg
    have hsum : (∫ y in A, ballGreenDeriv c R i x y * g y) =
        -(∫ y in A, newtonKernel (x - y) i * g y) -
          ∫ y in A, ballGreenImageDeriv c R i x y * g y := by
      rw [← integral_neg, ← integral_sub hNn himg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change (-newtonKernel (x - y) i - ballGreenImageDeriv c R i x y) * g y = _
      ring
    rw [hgreen, hnewton, hsum, himage, hNg]
    change _ - -(∫ q, newtonKernel (x - q) i * G q) = _
    ring
  have hNw (i : Fin d) := hN hp i hF hFc
  choose _ H hHw hHm hHn using hNw
  have hHB (i j : Fin d) : MemLp (fun x => H i x j) q (volume.restrict B) := by
    have h : MemLp (fun x => H i x j) q volume := by
      simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hHm i j
    exact h.restrict B
  refine ⟨fun x i j => H i x j, fun i j => ?_, hHB, fun i => ?_⟩
  · exact hasWeakPartialDerivOn_congr_ae (hsplit i)
      ((hHw i).restrict hB (subset_univ B) j)
  refine (eLpNorm_restrict_le _ _ _ _).trans ((hHn i).trans
    ((mul_le_mul_right hFn _).trans_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hCN) hp0.le)]
  congr 2
  ring

end IsotropicDrift.Foundations.NewtonForms
