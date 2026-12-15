/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Ambient.Matrix
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import IsotropicDrift.Foundations.Gauge.SkewProduct
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import PDEFoundation.Measure.FiniteVectorConvergence

/-! # Skew cancellation for zero-trace tests -/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ} {V : Set (Vec d)}

/-- The exponent for pairing a zero-trace test with a derivative in
(L^{2d}) and a gradient in (L^2). -/
@[expose] noncomputable def gaugeTestExponent (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * d / ((d : ℝ) - 1))

/-- The (H^1_0) test has the integrability required by a gauge drift. -/
theorem gaugeTestExponent_le (hd : 3 ≤ d) :
    gaugeTestExponent d ≤ ENNReal.ofReal (sobolevConjugate d 2) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  apply ENNReal.ofReal_le_ofReal
  unfold sobolevConjugate
  rw [mul_comm (2 : ℝ) (d : ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

private theorem gaugeTestExponent_ne_zero (hd : 3 ≤ d) : gaugeTestExponent d ≠ 0 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact (ENNReal.ofReal_pos.mpr (div_pos (by positivity) (by linarith))).ne'

private theorem test_approx_tendsto (hd : 3 ≤ d) (hV : IsOpen V) (hfin : volume V ≠ ⊤)
    (φ : H10Function V) :
    Tendsto (fun n => eLpNorm (fun x => φ.approx n x - φ.toH1Function.toFun x)
      (gaugeTestExponent d) (volumeOn V)) atTop (𝓝 0) := by
  let v (n : ℕ) := H10Function.ofContDiff hV (φ.approx_smooth n)
    (φ.approx_hasCompactSupport n) (φ.approx_support_subset n)
  let s := ENNReal.ofReal (sobolevConjugate d 2)
  let q := gaugeTestExponent d
  let : IsFiniteMeasure (volumeOn V) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  have hgrad := tendsto_eLpNorm_vecEuclideanNorm_sub_zero_of_coordinate
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (F := fun n => (v n).toH1Function.grad) (G := φ.toH1Function.grad)
    (fun n i => ((v n).toH1Function.gradMemL2 i).aestronglyMeasurable.sub
      (φ.toH1Function.gradMemL2 i).aestronglyMeasurable)
    φ.tendsto_approx_grad
  have hs : Tendsto (fun n => eLpNorm (fun x => φ.approx n x - φ.toH1Function.toFun x)
      s (volumeOn V)) atTop (𝓝 0) := by
    have hb := ENNReal.Tendsto.const_mul (a := (zeroBoundarySobolevConstantTwo d : ℝ≥0∞))
      hgrad (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) (fun n =>
        eLpNormOn_sobolevConjugate_two_le_euclideanFieldELpNormOn hd (Ch4Infra.h10Sub (v n) φ))
  have hq : q ≤ s := gaugeTestExponent_le hd
  have hpow : (volumeOn V) Set.univ ^ (1 / q.toReal - 1 / s.toReal) ≠ ⊤ := by
    have hsTop : s ≠ ⊤ := ENNReal.ofReal_ne_top
    have hqPos : 0 < q.toReal :=
      ENNReal.toReal_pos (gaugeTestExponent_ne_zero hd) (ne_top_of_le_ne_top hsTop hq)
    have hle := ENNReal.toReal_mono hsTop hq
    exact (ENNReal.rpow_lt_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hqPos hle)) (measure_ne_top _ _)).ne
  have hb := ENNReal.Tendsto.mul_const hs (Or.inr hpow)
  rw [zero_mul] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq
      (((v n).toH1Function.memL2.aestronglyMeasurable).sub φ.toH1Function.memL2.aestronglyMeasurable))

/-- The skew contribution in the gauge identity for (H^1_0) tests. -/
theorem integral_skew_gradient_mul_h10 (hd : 3 ≤ d) (hV : IsOpen V)
    (hfin : volume V ≠ ⊤) {H : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hb : ∀ i j, MemLpOn V ⊤ (fun x => H x i j))
    (hw : ∀ i j, HasWeakGradientOn V (fun x => H x i j) (Dh i j))
    (hDh : ∀ i j, MemLpOn V (ENNReal.ofReal (2 * d)) (fun x => Dh i j x i))
    (hs : ∀ x ∈ V, ∀ i j, H x i j = -H x j i)
    (u : H1Function V) (φ : H10Function V) :
    (∫ x in V, vecDot (matVecMul (H x) (u.grad x)) (φ.toH1Function.grad x)) =
      -(∫ x in V, vecDot (fun j => φ.toH1Function.toFun x * ∑ i, Dh i j x i) (u.grad x)) := by
  let q := gaugeTestExponent d
  let p := ENNReal.ofReal (2 * (d : ℝ))
  let : ENNReal.HolderTriple p q 2 := SobolevAdapt.holderTriple_two_mul_dim d hd
  let : IsFiniteMeasure (volumeOn V) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  let ψ (n : ℕ) : WeakTestFunction V :=
    ⟨φ.approx n, φ.approx_smooth n, φ.approx_hasCompactSupport n, φ.approx_support_subset n⟩
  let F (x : Vec d) := matVecMul (H x) (u.grad x)
  let J (x : Vec d) (j : Fin d) := ∑ i, Dh i j x i
  have hF : MemVectorL2On V F := fun i =>
    memLp_finsetSum _ fun j _ => (hb i j).fun_mul (u.gradMemL2 j)
  have hJ (j : Fin d) : MemLpOn V p (fun x => J x j) :=
    memLp_finsetSum _ fun i _ => hDh i j
  have hφ : MemLpOn V q φ.toH1Function.toFun :=
    (SobolevAdapt.memLp_sobolevConjugate_two_of_h10 hd φ).mono_exponent (gaugeTestExponent_le hd)
  have hL := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm
    hF (fun n => (ψ n).grad_memVectorL2On) φ.toH1Function.gradMemL2 φ.tendsto_approx_grad
  have hR := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm u.gradMemL2
    (G := fun n x j => J x j * (ψ n).toFun x)
    (Glim := fun x j => J x j * φ.toH1Function.toFun x)
    (fun n j => (hJ j).fun_mul ((ψ n).memLp_toFun q)) (fun j => (hJ j).fun_mul hφ)
    (fun j => (SobolevAdapt.tendsto_eLpNorm_mul_zero (r := 2) (by norm_num)
      (hJ j) (test_approx_tendsto hd hV hfin φ)).congr fun n => by
        congr 1
        funext x
        exact mul_sub _ _ _)
  have hp : (2 : ℝ≥0∞) ≤ p := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have he (n : ℕ) : (∫ x in V, vecDot (F x) ((ψ n).grad x)) =
      -(∫ x in V, vecDot (u.grad x) (fun j => J x j * (ψ n).toFun x)) := by
    have hh := integral_skew_gradient_mul_test hV hb hw
      (fun i j => (hDh i j).mono_exponent hp) hs u (ψ n)
    have h₁ (x : Vec d) : vecDot (F x) ((ψ n).grad x) =
        ∑ j, ∑ i, H x i j * (ψ n).partialDeriv i x * u.grad x j := by
      simp only [F, vecDot, matVecMul_apply, WeakTestFunction.grad_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h₂ (x : Vec d) : vecDot (u.grad x) (fun j => J x j * (ψ n).toFun x) =
        ∑ j, ∑ i, Dh i j x i * (ψ n).toFun x * u.grad x j := by
      simp only [J, vecDot, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simpa only [h₁, h₂] using hh
  have hh := tendsto_nhds_unique hL (hR.neg.congr fun n => (he n).symm)
  have hswap (x : Vec d) :
      vecDot (u.grad x) (fun j => J x j * φ.toH1Function.toFun x) =
        vecDot (fun j => φ.toH1Function.toFun x * J x j) (u.grad x) := by
    unfold vecDot
    exact Finset.sum_congr rfl fun j _ => by ring
  simpa only [hswap] using hh

end IsotropicDrift.Foundations
