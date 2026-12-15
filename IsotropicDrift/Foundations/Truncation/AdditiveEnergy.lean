/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.PositivePart
public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import PDEFoundation.PDE.WeakDivergenceForm
public import Mathlib.Analysis.Matrix.MeasurableSpace
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.ScalarEnergy

/-!
# Testing with the additive truncation

The energy estimate for the test (u-k)₊ in part (i) of Lemma l.truncation.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Truncation

variable {d : ℕ} {U Z : Set (Vec d)} {a : Vec d → Mat d} {F : Vec d → Vec d}
  {c B : ℝ} {u : H1Function U}

private theorem vecDot_zero_right (v : Vec d) : vecDot v 0 = 0 := by
  simp [vecDot]

private theorem vecDot_zero_left (v : Vec d) : vecDot 0 v = 0 :=
  (vecDot_comm _ _).trans (vecDot_zero_right v)

/-- The weighted L² energy of an admissible additive truncation is controlled
by the weighted source norm and the volume of its active levels in Z. -/
theorem positivePart_energy_le (hd : 3 ≤ d) (hU : IsOpen U) (hfin : volume U ≠ ∞)
    (hZ : MeasurableSet Z) (hZU : Z ⊆ U) (hc : 0 < c) (hB : 0 ≤ B)
    (ha : AEMeasurable a (volume.restrict U))
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ v,
      c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v))
    (hbound : ∀ᵐ x ∂volume.restrict U, ∀ v,
      vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v)
    (hF : MemLp (fun x => fluxMagnitude (a x) (F x)) (ENNReal.ofReal (2 * (d : ℝ)))
      (volume.restrict Z))
    (hFzero : ∀ᵐ x ∂volume.restrict (U \ Z), F x = 0)
    (hsol : IsWeakDivergenceFormH10SolutionOn a U u 0 F)
    {f : Vec d → ℝ} (huf : u.toFun =ᵐ[volume.restrict U] f)
    (k : ℝ) (hk : MemH10 U (positivePart hU hfin u k).toFun) :
    (eLpNorm (fun x => formMagnitude (symmPart (a x)) ((positivePart hU hfin u k).grad x))
      2 (volume.restrict U)).toReal ≤
        (eLpNorm (fun x => fluxMagnitude (a x) (F x)) (ENNReal.ofReal (2 * (d : ℝ)))
          (volume.restrict Z)).toReal *
        ((volume.restrict Z) {x | k < f x}).toReal ^ (((d : ℝ) - 1) / (2 * d)) := by
  let μ := volume.restrict U
  let ν := volume.restrict Z
  let g := (positivePart hU hfin u k).grad
  let W := fun x => formMagnitude (symmPart (a x)) (g x)
  let J := fun x => -(vecDot (F x) (g x))
  let S : Set (Vec d) := {x | k < f x}
  let φ := ofMemH10 hU (positivePart hU hfin u k) hk
  have hν : ν ≤ μ := Measure.restrict_mono_set _ hZU
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  have hsub : ν.restrict S ≤ μ := Measure.restrict_le_self.trans hν
  have hgLp : MemVectorL2On U g := (positivePart hU hfin u k).gradMemL2
  have hgmeas : AEStronglyMeasurable g μ :=
    (aemeasurable_pi_iff.2 fun i => (hgLp i).aemeasurable).aestronglyMeasurable
  have hW : MemLp W 2 μ := memLp_formMagnitude hB ha hgmeas hgLp.memLp_vecEuclideanNorm
    (hbound.mono fun x hx => hx (g x))
  have ht := hsol φ
  have hJ : Integrable J μ := ht.1.forcing_integrable.neg
  have hdom : ∀ᵐ x ∂ν.restrict S, J x ≤ fluxMagnitude (a x) (F x) * W x := by
    filter_upwards [ae_mono hsub hell] with x hx
    exact (neg_le_abs _).trans (abs_vecDot_le_formMagnitude (symmPart_posDef hc hx) _ _)
  have hgrad (x : Vec d) : g x = {y | k < u.toFun y}.indicator u.grad x := rfl
  have hidentity : (∫ x, W x ^ 2 ∂μ) = ∫ x, J x ∂μ := by
    calc
      _ = ∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (g x) := by
        apply integral_congr_ae
        filter_upwards [hell] with x hx
        change formMagnitude (symmPart (a x)) (g x) ^ 2 = _
        rw [formMagnitude, Real.sq_sqrt ((mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hx _)),
          vecDot_matVecMul_symmPart]
        by_cases hkx : k < u x
        · rw [hgrad, indicator_of_mem (show x ∈ {y | k < u.toFun y} from hkx), vecDot_comm]
        · rw [hgrad, indicator_of_notMem (show x ∉ {y | k < u.toFun y} from hkx),
            vecDot_zero_left, vecDot_zero_right]
      _ = _ := by
        have he := ht.2
        change (∫ x in U, vecDot (matVecMul (a x) (u.grad x)) (g x)) =
          (∫ x in U, (0 : ℝ) * φ.toFun x) - ∫ x in U, vecDot (F x) (g x) at he
        simpa only [zero_mul, integral_zero, zero_sub, integral_neg, J, μ] using he
  have hJS : ∫ x, J x ∂μ = ∫ x in S, J x ∂ν := by
    have hFzero' : ∀ᵐ x ∂μ, x ∉ Z → F x = 0 := by
      apply (ae_restrict_iff' hZ.compl).1
      simpa only [μ, Measure.restrict_restrict hZ.compl, inter_comm, Set.sdiff_eq] using hFzero
    have h1 : ∫ x in Z, J x ∂μ = ∫ x, J x ∂μ :=
      setIntegral_eq_integral_of_ae_compl_eq_zero (hFzero'.mono fun x hx hxZ => by
        simp only [J, hx hxZ, vecDot_zero_left, neg_zero])
    have h2 : ∫ x in S, J x ∂ν = ∫ x, J x ∂ν := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [ae_mono hν huf] with x hx hxS
      have hkx : x ∉ {y | k < u.toFun y} := by
        change ¬ k < u.toFun x
        rw [hx]
        exact hxS
      simp only [J, hgrad, indicator_of_notMem hkx, vecDot_zero_right, neg_zero]
    rw [h2]
    change _ = ∫ x, J x ∂volume.restrict Z
    rw [← Measure.restrict_restrict_of_subset hZU, h1]
  exact energy_seminorm_le hd hsub hW hF (hJ.mono_measure hsub)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hdom (hidentity.trans hJS)

end IsotropicDrift.Foundations.Truncation
