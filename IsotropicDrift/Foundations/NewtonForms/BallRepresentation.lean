/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient
public import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Foundations.NewtonGreen.GreenSolve
import IsotropicDrift.Foundations.NewtonGreen.GreenColumn
import IsotropicDrift.Foundations.NewtonGreen.LocalBounds
import IsotropicDrift.Foundations.NewtonGreen.PoissonEnergy
import IsotropicDrift.Foundations.RoughDrift.Graph
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Representation of the ball Dirichlet gradient for `L²` interior sources

For `-Δ w = f` on the ball `B_R(c)` with `w ∈ H¹₀` and `f` supported in the
interior ball `B_{θR}(c)`, the gradient of `w` is the integral of the
derivative of the Green function against `f`, for every `f ∈ L²`. The
`L^{2d}` case is in `NewtonGreen.GreenSolve`; the general case follows by
density from the energy estimate and the `L¹` bound for the Green derivative.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen RoughDrift

variable {d : ℕ}

/-- The Green derivative pairing is jointly integrable on the product of the solve
ball and the source ball. -/
theorem integrable_ballGreenDeriv_mul (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) (hθ' : θ < 1) (i : Fin d) {f : Vec d → ℝ}
    (hf : IntegrableOn f (euclideanBall c (θ * R))) :
    Integrable (fun q : Vec d × Vec d => ballGreenDeriv c R i q.1 q.2 * f q.2)
      ((volume.restrict (euclideanBall c R)).prod
        (volume.restrict (euclideanBall c (θ * R)))) := by
  obtain ⟨C, hC, h⟩ := integral_abs_ballGreenDeriv_le (d := d) (by omega) hθ.le hθ'
  have hm : AEStronglyMeasurable
      (fun q : Vec d × Vec d => ballGreenDeriv c R i q.1 q.2 * f q.2)
      ((volume.restrict (euclideanBall c R)).prod
        (volume.restrict (euclideanBall c (θ * R)))) :=
    (measurable_ballGreenDeriv c R i).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hmem : ∀ᵐ p ∂volume.restrict (euclideanBall c (θ * R)),
      p ∈ euclideanClosedBall c (θ * R) := by
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c (θ * R))] with p hp
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ.le hR.le)]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).mp hp).le
  refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
  · filter_upwards [hmem] with p hp
    exact (h c p hR hp i).1.mul_const _
  · refine (hf.norm.const_mul (C * R)).mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hmem] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    simp_rw [norm_mul]
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [Real.norm_eq_abs] using (h c p hR hp i).2

/-- The Green gradient potential of an integrable interior source is integrable on
the solve ball, with norm at most `C R` times the `L¹` norm of the source. -/
theorem integrable_ballGreenGradientPotential (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ (i : Fin d) {f : Vec d → ℝ},
      IntegrableOn f (euclideanBall c (θ * R)) →
        IntegrableOn (ballGreenGradientPotential c R θ f i) (euclideanBall c R) ∧
          (∫ x in euclideanBall c R, |ballGreenGradientPotential c R θ f i x|) ≤
            C * R * ∫ p in euclideanBall c (θ * R), |f p| := by
  obtain ⟨C, hC, h⟩ := integral_abs_ballGreenDeriv_le (d := d) (by omega) hθ.le hθ'
  refine ⟨C, hC, fun c {R} hR i {f} hf => ?_⟩
  have hI := integrable_ballGreenDeriv_mul hd hR hθ hθ' i hf
  have hleft : IntegrableOn (ballGreenGradientPotential c R θ f i) (euclideanBall c R) :=
    hI.integral_prod_left
  refine ⟨hleft, ?_⟩
  have hmem : ∀ᵐ p ∂volume.restrict (euclideanBall c (θ * R)),
      p ∈ euclideanClosedBall c (θ * R) := by
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c (θ * R))] with p hp
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ.le hR.le)]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).mp hp).le
  have habs : Integrable (fun q : Vec d × Vec d => |ballGreenDeriv c R i q.1 q.2 * f q.2|)
      ((volume.restrict (euclideanBall c R)).prod
        (volume.restrict (euclideanBall c (θ * R)))) := hI.abs
  calc (∫ x in euclideanBall c R, |ballGreenGradientPotential c R θ f i x|)
      ≤ ∫ x in euclideanBall c R, ∫ p in euclideanBall c (θ * R),
          |ballGreenDeriv c R i x p * f p| := by
        refine integral_mono hleft.abs habs.integral_prod_left fun x => ?_
        exact abs_integral_le_integral_abs
    _ = ∫ p in euclideanBall c (θ * R), ∫ x in euclideanBall c R,
          |ballGreenDeriv c R i x p * f p| := integral_integral_swap habs
    _ ≤ ∫ p in euclideanBall c (θ * R), C * R * |f p| := by
        refine integral_mono_ae habs.integral_prod_right (hf.abs.const_mul _) ?_
        filter_upwards [hmem] with p hp
        change (∫ x in euclideanBall c R, |ballGreenDeriv c R i x p * f p|) ≤ C * R * |f p|
        simp_rw [abs_mul]
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (h c p hR hp i).2 (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- For every `L²` source supported in the interior ball, the weak gradient of the
`H¹₀` solution of `-Δ w = f` is the Green derivative potential of `f`. -/
theorem ball_dirichlet_grad_ae_eq_greenGradient (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (euclideanBall c (θ * R))))
    (w : H10Function (euclideanBall c R))
    (hw : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
      w.toH1Function ((euclideanBall c (θ * R)).indicator f) 0) :
    w.toH1Function.grad =ᵐ[volumeOn (euclideanBall c R)]
      fun x i => ballGreenGradientPotential c R θ f i x := by
  have : NeZero d := ⟨by omega⟩
  let B := euclideanBall c R
  let A := euclideanBall c (θ * R)
  let μ := volume.restrict A
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hA : MeasurableSet A := measurableSet_euclideanBall _ _
  have hAB : A ⊆ B := fun x hx => euclideanClosedBall_source_subset hR hθ hθ' (by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ.le hR.le)]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).mp hx).le)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (volume_euclideanBall_ne_top c (mul_nonneg hθ.le hR.le)).lt_top⟩
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  have happ (n : ℕ) : ∃ g : Vec d → ℝ, HasCompactSupport g ∧
      eLpNorm (f - g) 2 μ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧ Continuous g ∧
        MemLp g 2 μ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose g hgc hgf hgcont hg2 using happ
  have hg (n : ℕ) : MemLp (g n) (ENNReal.ofReal (2 * (d : ℝ))) μ :=
    ((hgcont n).memLp_of_hasCompactSupport (hgc n)).mono_measure Measure.restrict_le_self
  have hsol (n : ℕ) := exists_ballGreen_h10_solution hd hR hθ hθ' (hg n)
  choose u _ hugrad husol using hsol
  let s : ℝ := (2 * (d : ℝ)) / ((d : ℝ) + 2)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : 1 ≤ ENNReal.ofReal s := by
    refine ENNReal.one_le_ofReal.mpr ?_
    change 1 ≤ (2 * (d : ℝ)) / ((d : ℝ) + 2)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs2 : ENNReal.ofReal s ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    change (2 * (d : ℝ)) / ((d : ℝ) + 2) ≤ 2
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨CE, hCE, henergy⟩ := eLpNorm_poisson_grad_le_sobolev_dual (d := d) hd
  obtain ⟨CG, hCG, hgreen⟩ := integrable_ballGreenGradientPotential hd hθ hθ'
  have hfi : IntegrableOn f A := hf.integrable one_le_two
  have hgi (n : ℕ) : IntegrableOn (g n) A := (hg2 n).integrable one_le_two
  have hco (i : Fin d) : (fun x => w.toH1Function.grad x i) =ᵐ[volume.restrict B]
      fun x => ballGreenGradientPotential c R θ f i x := by
    let K₁ : ℝ := (μ univ ^ (1 / (ENNReal.ofReal s).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal
    let K₂ : ℝ := (μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal
    let K₃ : ℝ := ((volume.restrict B) univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal
    let e : ℕ → ℝ := fun n =>
      CE * (1 / ((n : ℝ) + 1) * K₁) * K₃ + CG * R * (1 / ((n : ℝ) + 1) * K₂)
    have hfin {r : ℝ} (hr : 0 ≤ r) (ν : Measure (Vec d)) [IsFiniteMeasure ν] :
        ν univ ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top _ _)
    have hr₁ : (0 : ℝ) ≤ 1 / (ENNReal.ofReal s).toReal - 1 / (2 : ℝ≥0∞).toReal := by
      have hs0 : 0 < s := by
        change 0 < (2 * (d : ℝ)) / ((d : ℝ) + 2)
        positivity
      rw [ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofNat, sub_nonneg]
      refine one_div_le_one_div_of_le hs0 ?_
      have h := ENNReal.toReal_mono ENNReal.ofNat_ne_top hs2
      rwa [ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofNat] at h
    have hr₂ : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by norm_num
    have hLr (n : ℕ) {r : ℝ≥0∞} (hr2 : r ≤ 2)
        (hr0 : (0 : ℝ) ≤ 1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal) :
        eLpNorm (f - g n) r μ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1) *
          (μ univ ^ (1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal) := by
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr2
        (hf.sub (hg2 n)).aestronglyMeasurable).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hfin hr0 μ)]
      exact mul_le_mul_left (hgf n) _
    have hbound (n : ℕ) : (∫ x in B, |w.toH1Function.grad x i -
        ballGreenGradientPotential c R θ f i x|) ≤ e n := by
      let hU := hB
      obtain ⟨v, hv⟩ := exists_toH10HilbertGraph hU
        (toH10HilbertGraph hU w - toH10HilbertGraph hU (u n))
      have hvgrad : ∀ᵐ x ∂volume.restrict B, v.toH1Function.grad x =
          w.toH1Function.grad x - (u n).toH1Function.grad x := by
        have h := congrArg (h10Gradient hU) hv
        rw [map_sub, h10Gradient_toH10HilbertGraph, h10Gradient_toH10HilbertGraph,
          h10Gradient_toH10HilbertGraph] at h
        filter_upwards [v.gradMemL2.coeFn_toHilbertVectorLp,
          w.gradMemL2.coeFn_toHilbertVectorLp, (u n).gradMemL2.coeFn_toHilbertVectorLp,
          Lp.coeFn_sub w.gradMemL2.toHilbertVectorLp (u n).gradMemL2.toHilbertVectorLp]
          with x h₁ h₂ h₃ h₄
        rw [h, h₄, Pi.sub_apply, h₂, h₃] at h₁
        exact (congrArg HilbertVec.toVec h₁).symm
      have hind : MemL2On B (A.indicator f) :=
        ((memLp_indicator_iff_restrict hA).2 hf).mono_measure Measure.restrict_le_self
      have hindg : MemL2On B (A.indicator (g n)) :=
        ((memLp_indicator_iff_restrict hA).2 (hg2 n)).mono_measure Measure.restrict_le_self
      have hvsol : IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) B
          v.toH1Function (A.indicator (f - g n)) 0 := by
        intro φ
        have hdiff : A.indicator (f - g n) = fun x => A.indicator f x - A.indicator (g n) x :=
          indicator_sub' A f (g n)
        have h₁ := (hw φ).2
        have h₂ := (husol n φ).2
        have hflux (z : H10Function B) : IntegrableOn
            (fun x => vecDot (matVecMul (1 : Mat d) (z.toH1Function.grad x))
              (φ.toH1Function.grad x)) B := by
          have h1 : (fun x => vecDot (matVecMul (1 : Mat d) (z.toH1Function.grad x))
              (φ.toH1Function.grad x)) = fun x =>
              vecDot (z.toH1Function.grad x) (φ.toH1Function.grad x) := by
            funext x
            have h2 (y : Vec d) : matVecMul (1 : Mat d) y = y := Matrix.one_mulVec y
            rw [h2]
          rw [h1]
          exact integrableOn_vecDot_of_memVectorL2On z.toH1Function.gradMemL2
            φ.toH1Function.gradMemL2
        have hsrc {r : Vec d → ℝ} (hr : MemL2On B r) :
            IntegrableOn (fun x => r x * φ.toH1Function x) B :=
          integrableOn_mul_of_memL2On hr φ.toH1Function.memL2
        have hsrcd : IntegrableOn
            (fun x => A.indicator (f - g n) x * φ.toH1Function x) B := by
          rw [hdiff]
          exact hsrc (hind.sub hindg)
        refine ⟨⟨hflux v, hsrcd, by simp [vecDot]⟩, ?_⟩
        have hl : (∫ x in B, vecDot (matVecMul (1 : Mat d) (v.toH1Function.grad x))
              (φ.toH1Function.grad x)) =
            (∫ x in B, vecDot (matVecMul (1 : Mat d) (w.toH1Function.grad x))
              (φ.toH1Function.grad x)) -
            ∫ x in B, vecDot (matVecMul (1 : Mat d) ((u n).toH1Function.grad x))
              (φ.toH1Function.grad x) := by
          rw [← integral_sub (hflux w) (hflux (u n))]
          refine integral_congr_ae ?_
          filter_upwards [hvgrad] with x hx
          rw [hx]
          simp only [matVecMul, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
            sub_mul]
        have hr : (∫ x in B, A.indicator (f - g n) x * φ.toH1Function x) =
            (∫ x in B, A.indicator f x * φ.toH1Function x) -
              ∫ x in B, A.indicator (g n) x * φ.toH1Function x := by
          rw [← integral_sub (hsrc hind) (hsrc hindg)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change A.indicator (f - g n) x * _ = _
          rw [hdiff]
          exact sub_mul _ _ _
        have hz : (∫ x in B, vecDot ((0 : Vec d → Vec d) x) (φ.toH1Function.grad x)) = 0 := by
          simp [vecDot]
        rw [hl, hr, h₁, h₂, hz]
        ring
      have hsrcn : eLpNorm (A.indicator (f - g n)) (ENNReal.ofReal s) (volumeOn B) =
          eLpNorm (f - g n) (ENNReal.ofReal s) μ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hA, volumeOn,
          Measure.restrict_restrict_of_subset hAB]
      have hsrcm : MemLp (A.indicator (f - g n)) (ENNReal.ofReal s) (volumeOn B) :=
        hsrcn.trans_lt ((hLr n hs2 hr₁).trans_lt ENNReal.ofReal_lt_top)
      have hE := henergy c hR hsrcm v hvsol
      have hsrcb : (eLpNorm (A.indicator (f - g n)) (ENNReal.ofReal s)
          (volumeOn B)).toReal ≤ 1 / ((n : ℝ) + 1) * K₁ := by
        rw [hsrcn]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        exact hLr n hs2 hr₁
      have hgradm : MemLp (fun x => vecEuclideanNorm (v.toH1Function.grad x)) 2
          (volume.restrict B) := by
        have h := (gradMemLpOn_iff_memLp_toHilbertVecField.mp v.gradMemL2).norm
        refine h.congr_norm (h.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_))
          (Eventually.of_forall fun x => ?_)
        · exact norm_toHilbertVecField_apply _ x
        · rw [norm_toHilbertVecField_apply]
      have hL1 : (∫ x in B, |v.toH1Function.grad x i|) ≤
          CE * (1 / ((n : ℝ) + 1) * K₁) * K₃ := by
        have hvi : MemLp (fun x => v.toH1Function.grad x i) 2 (volume.restrict B) :=
          v.gradMemL2 i
        have h1 : eLpNorm (fun x => v.toH1Function.grad x i) 1 (volume.restrict B) ≤
            ENNReal.ofReal (CE * (1 / ((n : ℝ) + 1) * K₁) * K₃) := by
          refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
            hvi.aestronglyMeasurable).trans ?_
          have h2 : eLpNorm (fun x => v.toH1Function.grad x i) 2 (volume.restrict B) ≤
              ENNReal.ofReal (CE * (1 / ((n : ℝ) + 1) * K₁)) := by
            refine (eLpNorm_mono_real hvi.aestronglyMeasurable fun x => ?_).trans
              ((ENNReal.ofReal_toReal hgradm.eLpNorm_ne_top).symm.le.trans
                (ENNReal.ofReal_le_ofReal
                  (hE.trans (mul_le_mul_of_nonneg_left hsrcb hCE))))
            rw [Real.norm_eq_abs]
            exact abs_apply_le_vecEuclideanNorm _ i
          rw [ENNReal.ofReal_mul (mul_nonneg hCE (mul_nonneg (by positivity)
            ENNReal.toReal_nonneg)), ENNReal.ofReal_toReal (hfin hr₂ (volume.restrict B))]
          exact mul_le_mul_left h2 _
        have hint : Integrable (fun x => v.toH1Function.grad x i) (volume.restrict B) :=
          hvi.integrable one_le_two
        rw [eLpNorm_one_eq_lintegral_enorm hvi.aestronglyMeasurable] at h1
        simp_rw [Real.enorm_eq_ofReal_abs] at h1
        rw [← ofReal_integral_eq_lintegral_ofReal hint.abs
          (Eventually.of_forall fun _ => abs_nonneg _)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hCE (mul_nonneg
          (by positivity) ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg)).mp h1
      have hdiffG : ∀ᵐ x ∂volume.restrict B,
          ballGreenGradientPotential c R θ (g n) i x -
              ballGreenGradientPotential c R θ f i x =
            -ballGreenGradientPotential c R θ (f - g n) i x := by
        filter_upwards [(integrable_ballGreenDeriv_mul hd hR hθ hθ' i hfi).prod_right_ae,
          (integrable_ballGreenDeriv_mul hd hR hθ hθ' i (hgi n)).prod_right_ae] with x h₁ h₂
        have h : ballGreenGradientPotential c R θ (f - g n) i x =
            ballGreenGradientPotential c R θ f i x -
              ballGreenGradientPotential c R θ (g n) i x := by
          change (∫ y in A, ballGreenDeriv c R i x y * (f y - g n y)) = _
          simp_rw [mul_sub]
          exact integral_sub h₁ h₂
        rw [h]
        ring
      have hG := hgreen c hR i (f := f - g n) (hfi.sub (hgi n))
      have hL1f : (∫ p in A, |(f - g n) p|) ≤ 1 / ((n : ℝ) + 1) * K₂ := by
        have h1 := hLr n (r := 1) one_le_two hr₂
        have hint : Integrable (f - g n) μ := hfi.sub (hgi n)
        rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable] at h1
        simp_rw [Real.enorm_eq_ofReal_abs] at h1
        rw [← ofReal_integral_eq_lintegral_ofReal hint.abs
          (Eventually.of_forall fun _ => abs_nonneg _)] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
          ENNReal.toReal_nonneg)).mp h1
      have hvint : Integrable (fun x => |v.toH1Function.grad x i|) (volume.restrict B) :=
        (MemLp.integrable one_le_two (v.gradMemL2 i)).abs
      have hsum : Integrable (fun x => |v.toH1Function.grad x i| +
          |ballGreenGradientPotential c R θ (f - g n) i x|) (volume.restrict B) :=
        hvint.add hG.1.abs
      have hdom : (∫ x in B, |w.toH1Function.grad x i -
            ballGreenGradientPotential c R θ f i x|) ≤
          ∫ x in B, (|v.toH1Function.grad x i| +
            |ballGreenGradientPotential c R θ (f - g n) i x|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hsum ?_
        filter_upwards [hvgrad, hdiffG] with x h₁ h₂
        have h₃ : w.toH1Function.grad x i - ballGreenGradientPotential c R θ f i x =
            v.toH1Function.grad x i - ballGreenGradientPotential c R θ (f - g n) i x := by
          have hu : (u n).toH1Function.grad x i =
              ballGreenGradientPotential c R θ (g n) i x := by rw [hugrad n]
          rw [h₁, Pi.sub_apply, hu]
          linarith only [h₂]
        change |w.toH1Function.grad x i - ballGreenGradientPotential c R θ f i x| ≤ _
        rw [h₃]
        exact abs_sub _ _
      rw [integral_add hvint hG.1.abs] at hdom
      exact hdom.trans (add_le_add hL1
        (hG.2.trans (mul_le_mul_of_nonneg_left hL1f (mul_nonneg hCG hR.le))))
    have hlim : Tendsto e atTop (𝓝 0) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h := (((h0.mul_const K₁).const_mul CE).mul_const K₃).add
        ((h0.mul_const K₂).const_mul (CG * R))
      simpa only [zero_mul, mul_zero, add_zero] using h
    have hint : Integrable (fun x => w.toH1Function.grad x i -
        ballGreenGradientPotential c R θ f i x) (volume.restrict B) :=
      (MemLp.integrable one_le_two (w.gradMemL2 i)).sub (hgreen c hR i hfi).1
    have h0 : (∫ x in B, |w.toH1Function.grad x i -
        ballGreenGradientPotential c R θ f i x|) = 0 :=
      le_antisymm (ge_of_tendsto' hlim hbound) (integral_nonneg fun _ => abs_nonneg _)
    have h := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hint.abs).mp h0
    filter_upwards [h] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  filter_upwards [ae_all_iff.mpr hco] with x hx
  exact funext hx

end IsotropicDrift.Foundations.NewtonForms
