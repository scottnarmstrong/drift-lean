/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Basic
public import PDEFoundation.Geometry.ConvexDomain
import PDEFoundation.Sobolev.Inequalities.ConvexRiesz
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Local boundedness of the Sobolev coefficient

The local multiplication uses the `L∞` consequence of
`W^{1,2d}` on balls. The convex-domain Riesz potential estimate in
EllipticRegularityLean gives this directly by Hölder.
-/

public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open PDE MeasureTheory Filter Set
open scoped ENNReal

private theorem rieszPower_lintegral_le {d : ℕ} {V : Set (Vec d)}
    {D : ℝ} (hD : 0 < D + 1) (hVD : HasEuclideanDiameterLE V D)
    {q : ℝ} (hq : 0 ≤ q) (x : Vec d) (hx : x ∈ V) :
    (∫⁻ y in V, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) ^ q) ≤
      ∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
        ENNReal.ofReal (vecEuclideanNorm z ^ (((1 : ℝ) - d) * q)) := by
  have he (y : Vec d) :
      ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) ^ q =
        ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (((1 : ℝ) - d) * q)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) hq,
      ← Real.rpow_mul (vecEuclideanNorm_nonneg _)]
  simp_rw [he]
  rw [← lintegral_riesz_kernel_ball x hD]
  apply lintegral_mono_set
  intro y hy
  exact (hVD hx hy).trans_lt (lt_add_one D)

/-- An essentially bounded representative on a bounded convex domain in
dimension at least one, for the coefficient exponent `2d`. -/
theorem memLp_top_of_w1p_twoMul {d : ℕ} (hd : 0 < d) {V : Set (Vec d)} (D : ℝ)
    (hV : IsOpenBoundedConvexDomain V) (hVD : HasEuclideanDiameterLE V D)
    (hvol : 0 < volume V) (a : W1pFunction V (ENNReal.ofReal (2 * d))) :
    MemLpOn V ∞ a.toFun := by
  let p : ℝ := 2 * d
  let q : ℝ := p / (p - 1)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 < p := by dsimp [p]; linarith
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    change p⁻¹ + (p / (p - 1))⁻¹ = 1
    rw [inv_div]
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    field_simp
    ring
  have hs : -(d : ℝ) < (1 - d) * q := by
    dsimp [q, p]
    have hdpos : (0 : ℝ) < d := by positivity
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < 2 * (d : ℝ) - 1)]
    nlinarith
  let μ := volumeOn V
  let : IsFiniteMeasure μ := hV.isFiniteMeasure_volumeOn
  have h₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  let a₁ : W1pFunction V 1 :=
    ⟨a.toFun, a.grad, a.memLp.mono_exponent h₁,
      fun i => (a.gradMemLp i).mono_exponent h₁, a.hasWeakGradient⟩
  let G (x : Vec d) := vecEuclideanNorm (a.grad x)
  have hG : MemLp G (ENNReal.ofReal p) μ := a.gradMemLp.memLp_vecEuclideanNorm
  let GG (x : Vec d) := ENNReal.ofReal (G x)
  have hGG : AEMeasurable GG μ := ENNReal.measurable_ofReal.comp_aemeasurable
    hG.aemeasurable
  let B := ∫⁻ y, GG y ^ p ∂μ
  have hB : B < ⊤ := by
    change (∫⁻ y, ENNReal.ofReal (G y) ^ p ∂μ) < ⊤
    have hp0 := zero_lt_one.trans hp
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hG.eLpNorm_lt_top
    have he (y : Vec d) : ‖G y‖ₑ = ENNReal.ofReal (G y) :=
      Real.enorm_eq_ofReal (vecEuclideanNorm_nonneg _)
    simpa only [ENNReal.toReal_ofReal hp0.le, he] using ht
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hvol.ne'
  have hD : 0 < D + 1 := by linarith [(vecEuclideanNorm_nonneg _).trans (hVD hx₀ hx₀)]
  let E := ∫⁻ z in euclideanBall (0 : Vec d) (D + 1),
    ENNReal.ofReal (vecEuclideanNorm z ^ (((1 : ℝ) - d) * q))
  have hE : E < ⊤ :=
    ((integrableOn_vecEuclideanNorm_rpow_euclideanBall_iff hd hD).mpr hs).lintegral_lt_top
  have hR : ∀ x ∈ V, lintegralRieszOn V GG x ≤ E ^ (1 / q) * B ^ (1 / p) := by
    intro x hx
    unfold lintegralRieszOn
    have hk : AEMeasurable (fun y : Vec d =>
        ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d))) μ :=
      ((measurable_rieszKernelPair d).comp (measurable_const.prodMk measurable_id)).aemeasurable
    apply (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm hk hGG).trans
    gcongr
    exact rieszPower_lintegral_le hD hVD hpq.symm.nonneg x hx
  let C := ENNReal.ofReal (D ^ d / (d * (volume V).toReal)) * (E ^ (1 / q) * B ^ (1 / p))
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hE.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne))
  refine memLp_top_of_bound a.memLp.aestronglyMeasurable
    (C.toReal + |integralAverage V a.toFun|) ?_
  have hmain := ofReal_abs_sub_integralAverage_ae_le_lintegralRieszOn hd hV hVD
    a₁ hV.measurableSet Subset.rfl hvol
  filter_upwards [hmain, ae_restrict_mem hV.measurableSet] with x hmain hx
  have hb : ENNReal.ofReal |a.toFun x - integralAverage V a.toFun| ≤ C :=
    hmain.trans (by dsimp only [C]; gcongr; exact hR x hx)
  have hre := ENNReal.toReal_mono hC.ne hb
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hre
  rw [Real.norm_eq_abs]
  calc
    |a.toFun x| = |(a.toFun x - integralAverage V a.toFun) + integralAverage V a.toFun| := by
      rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left hre _)

end IsotropicDrift.Foundations.SobolevAdapt
