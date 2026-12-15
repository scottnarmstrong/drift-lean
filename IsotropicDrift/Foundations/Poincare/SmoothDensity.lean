/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Smooth
public import PDEFoundation.Sobolev.Mean
public import PDEFoundation.Sobolev.ClassicalGradient
public import PDEFoundation.Measure.NormalizedLp
public import PDEFoundation.Geometry.C1Boundary
import PDEFoundation.PDE.HarmonicEnergy
import PDEFoundation.Sobolev.Trace.Density.Atlas
import PDEFoundation.Sobolev.Trace.Chart.AtlasPartition
import PDEFoundation.Measure.NormalizedLpTendsto

/-!
# Smooth-data reduction on perforated domains

For the annular Poincaré estimates use the EllipticRegularityLean trace atlas to pass a geometry-uniform squared Poincaré
inequality from smooth data to the full Sobolev class. The density argument
adapts the private smooth reduction in the sibling Neumann annulus proof.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Poincare

variable {d : ℕ} {U : Set (Vec d)}

/-- Strong L² convergence is preserved by subtracting the mean. -/
theorem tendsto_centered_eLpNorm_two
    (hUpos : 0 < volume U) (hUtop : volume U < ∞)
    {f : Vec d → ℝ} {F : ℕ → Vec d → ℝ}
    (hf : MemL2On U f) (hF : ∀ n, MemL2On U (F n))
    (h : Tendsto (fun n => eLpNorm (F n - f) 2 (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      ((fun x => F n x - integralAverage U (F n)) - (fun x => f x - integralAverage U f))
      2 (volumeOn U)) atTop (𝓝 0) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUtop.ne
  let : IsProbabilityMeasure (normalizedVolumeOn U) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hUpos hUtop
  have hnorm := tendsto_eLpMeanNormOn_sub_zero_of_tendsto_eLpNormOn_sub_zero hUpos hUtop h
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) (normalizedVolumeOn U) :=
    (hF n).aestronglyMeasurable.smul_measure _
  have hfi : Integrable f (normalizedVolumeOn U) :=
    (hf.integrable (by norm_num)).smul_measure (ENNReal.inv_ne_top.mpr hUpos.ne')
  have hc := tendsto_eLpNorm_centered_sub_zero (p := 2) (by norm_num) (by norm_num) hFm hfi hnorm
  have hc' :
      Tendsto (fun n => eLpMeanNormOn U 2
        ((fun x => F n x - integralAverage U (F n)) - (fun x => f x - integralAverage U f)))
        atTop (𝓝 0) := by
    simpa only [integral_normalizedVolumeOn_eq_integralAverage, eLpMeanNormOn, Pi.sub_def] using hc
  exact tendsto_eLpNormOn_sub_zero_of_tendsto_eLpMeanNormOn_sub_zero hUpos hUtop hc'

/-- Simultaneous strong approximation of a representative and its weak gradient
by ambient smooth functions on a bounded C¹ domain. -/
theorem exists_h1_smooth_approximation {n : ℕ} {U : Set (Vec (n + 1))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUbd : HasC1Boundary U)
    (u : H1Function U) :
    ∃ F : ℕ → Vec (n + 1) → ℝ, (∀ k, ContDiff ℝ (⊤ : ℕ∞) (F k)) ∧
      Tendsto (fun k => eLpNorm (F k - u.toFun) 2 (volumeOn U)) atTop (𝓝 0) ∧
      Tendsto (fun k => euclideanFieldELpNormOn U 2 (classicalGradient (F k) - u.grad))
        atTop (𝓝 0) := by
  obtain ⟨A⟩ := TraceLane.exists_traceAtlas hUo hUb hUbd
  let u' : W1pFunction U (ENNReal.ofReal 2) := {
    toFun := u.toFun
    grad := u.grad
    memLp := by simpa only [ENNReal.ofReal_ofNat] using u.memL2
    gradMemLp := by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2
    hasWeakGradient := u.hasWeakGradient }
  have happrox := TraceLane.exists_approxW1p hUo hUb A (p := 2) (by norm_num) u'
  choose F hF hdist using fun k : ℕ => happrox ((k : ℝ≥0∞)⁻¹)
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  have htt :
      Tendsto (fun k => w1pPairNorm U 2 (F k - u.toFun)
        (classicalGradient (F k) - u.grad)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) (fun k => ?_)
    exact (hdist k).le
  have htF : Tendsto (fun k => eLpNorm (F k - u.toFun) 2 (volumeOn U)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htt (fun _ => bot_le)
    intro k
    unfold w1pPairNorm
    rw [ENNReal.ofReal_ofNat]
    exact le_add_right le_rfl
  refine ⟨F, hF, htF, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htt (fun _ => bot_le)
  intro k
  unfold w1pPairNorm euclideanFieldELpNormOn eLpNormOn
  rw [ENNReal.ofReal_ofNat]
  exact le_add_left le_rfl

/-- Transfer a squared Poincaré estimate for smooth functions to all H¹
representatives on a bounded C¹ domain. -/
theorem poincare_sq_of_smooth {n : ℕ} {U : Set (Vec (n+1))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    (hUbd : HasC1Boundary U) {C : ℝ}
    (hS : ∀ u : Vec (n+1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
      ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
        C * ∫ x in U, vecNormSq (classicalGradient u x))
    (u : H1Function U) :
    ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
      C * ∫ x in U, vecNormSq (u.grad x) := by
  obtain ⟨F, hF, htF, htGrad⟩ := exists_h1_smooth_approximation hUo hUb hUbd u
  let v (k : ℕ) := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨hUo.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hUb⟩
    ((hF k).of_le (by simp) : ContDiff ℝ 1 (F k))
  have htG (i : Fin (n + 1)) : Tendsto (fun k => eLpNorm
      (fun x => classicalGradient (F k) x i - u.grad x i) 2 (volumeOn U)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htGrad (fun _ => bot_le)
    intro k
    have hc := eLpNorm_mono_real (p := (2 : ℝ≥0∞))
      (((v k).gradMemL2 i).aestronglyMeasurable.sub (u.gradMemL2 i).aestronglyMeasurable)
      (fun x => abs_apply_le_vecEuclideanNorm (classicalGradient (F k) x - u.grad x) i)
    exact hc
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hcent := tendsto_centered_eLpNorm_two (hUo.measure_pos volume hUn) hUb.measure_lt_top
    u.memL2 (fun k => (v k).memL2) htF
  exact le_of_tendsto_of_tendsto'
    (tendsto_setIntegral_sq_of_tendsto_eLpNorm
      (fun k => (v k).memL2.sub (memLp_const _)) (u.memL2.sub (memLp_const _)) hcent)
    ((tendsto_setIntegral_vecNormSq_of_tendsto_eLpNorm
      (fun k => (v k).gradMemL2) u.gradMemL2 htG).const_mul C)
    (fun k => hS (F k) (hF k))

end IsotropicDrift.Foundations.Poincare
