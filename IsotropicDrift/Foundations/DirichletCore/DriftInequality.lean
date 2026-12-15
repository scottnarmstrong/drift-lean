/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.DriftCutoffEnergy
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Foundations.RoughDrift.Exponents
import IsotropicDrift.Foundations.DirichletCore.DriftTest
import IsotropicDrift.Foundations.DirichletCore.WeightedDrift
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Measure.LpPower

/-!
# The exceptional-cutoff energy inequality for the difference equation

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Foundations.Truncation IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem vecDot_smul_gradient (b v : Vec d) (t : ℝ) :
    vecDot b (t • v) = t * vecDot b v := by
  change b ⬝ᵥ (t • v) = _
  rw [dotProduct_smul]
  rfl

/-- The two drift integrals use the same subcritical test ψz.
Their sum in absolute value is bounded by the off-cover drift norm
times the sum of the energies of ψ∇z and ∇V, times the norm of ψz. -/
theorem cutoff_drift_test_energy_le (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {c : Vec d → Mat d} {b : Vec d → Vec d} {κ B : ℝ}
    (hc : IsBoundedCoercive c U κ B) (hκ : 0 < κ) (hb : MemDriftLpOn U b)
    {Z : Set (Vec d)} (hZm : MeasurableSet Z)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U))
    (z : H10Function U) (V : H1Function U)
    (hz : IsWeakSolution U c b (fun x => F x - vecDot (b x) (V.grad x)) z.toH1Function)
    {ψ : Vec d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hψ : EucLip L ψ)
    (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hzero : ∀ x ∈ Z, ψ x = 0)
    (hOff : ∀ᵐ x ∂volume.restrict U, classicalGradient ψ x ≠ 0 →
      (∀ v : Vec d, vecEuclideanNorm (matVecMul (c x) v) ≤ 3 * formMagnitude (symmPart (c x)) v) ∧
        ∀ v : Vec d, vecEuclideanNorm (matVecMul (symmPart (c x)) v) ≤ 2 * vecEuclideanNorm v) :
    let w := mulLipOfH10 hU z hψ hL (M := 1)
      (fun x => (abs_of_nonneg (hRange x).1).trans_le (hRange x).2)
    let A := (eLpNorm (fun x => ψ x * formMagnitude (symmPart (c x)) (z.grad x)) 2
      (volume.restrict U)).toReal
    let Y := (eLpNorm (fun x => |z.toFun x| * vecEuclideanNorm (classicalGradient ψ x)) 2
      (volume.restrict U)).toReal
    let T := (eLpNorm ((U \ Z).indicator (fun x => fluxMagnitude (c x) (b x)))
      (driftExponent d) (volume.restrict U)).toReal
    let Vₑ := Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x)))
    A ^ 2 ≤ 6 * A * Y + T * (A + Vₑ) *
      (eLpNorm w.toFun (testExponent d) (volume.restrict U)).toReal +
      |∫ x in U, F x * (ψ x ^ 2 * z.toFun x)| := by
  classical
  intro w A Y T Vₑ
  let W := (eLpNorm w.toFun (testExponent d) (volume.restrict U)).toReal
  let G := fun x => ψ x • z.grad x
  let VG := fun x => ψ x • V.grad x
  let a := fun x => ψ x * formMagnitude (symmPart (c x)) (z.grad x)
  let aV := fun x => formMagnitude (symmPart (c x)) (V.grad x)
  let b₀ := (U \ Z).indicator b
  let B₀ := fun x => fluxMagnitude (c x) (b₀ x)
  have hB₀ : B₀ = (U \ Z).indicator (fun x => fluxMagnitude (c x) (b x)) := by
    funext x
    by_cases h : x ∈ U \ Z
    · simp [B₀, b₀, h]
    · simp [B₀, b₀, h, fluxMagnitude, formMagnitude, vecDot]
  have hM : MeasurableSet (U \ Z) := hU.measurableSet.diff hZm
  have hb₀ : MemDriftLpOn U b₀ := by
    refine ⟨hb.1.indicator hM, (hb.2.indicator hM).ae_eq ?_⟩
    exact .of_forall fun x => by
      by_cases h : x ∈ U \ Z
      · simp [b₀, h]
      · simp [b₀, h, vecEuclideanNorm, vecNormSq, vecDot]
  have hco : ∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
      κ * vecNormSq v ≤ vecDot v (matVecMul (symmPart (c x)) v) :=
    hc.coercive.mono fun _ hx v => (hx v).trans_eq (vecDot_symmPart_matVecMul _ _).symm
  have hca : AEMeasurable c (volume.restrict U) :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (hc.meas i j).aemeasurable
  have hPos := hco.mono fun _ hx => symmPart_posDef hκ hx
  have hB : MemLp B₀ (driftExponent d) (volume.restrict U) :=
    memLp_fluxMagnitude hκ hca hb₀.1 hb₀.2 hco
  obtain ⟨ha, _, _, hcross⟩ := drift_cutoff_energy_bounds hU hc hκ z hL hψ hRange hOff
  have hw := memLp_h10_testExponent hd hU hUb w
  have hψL : MemLp ψ ⊤ (volume.restrict U) :=
    memLp_top_of_bound (hψ.continuous hL).aestronglyMeasurable 1 (.of_forall fun x =>
      (Real.norm_of_nonneg (hRange x).1).trans_le (hRange x).2)
  obtain ⟨haV, haVe⟩ := memLp_formMagnitude_energy hc hκ.le V.gradMemL2
  have hGval : (fun x => formMagnitude (symmPart (c x)) (G x)) = a := by
    funext x
    dsimp only [G, a]
    rw [formMagnitude_smul, abs_of_nonneg (hRange x).1]
  have hVGval : (fun x => formMagnitude (symmPart (c x)) (VG x)) = fun x => ψ x * aV x := by
    funext x
    dsimp only [VG, aV]
    rw [formMagnitude_smul, abs_of_nonneg (hRange x).1]
  have hVnorm : (eLpNorm (fun x => formMagnitude (symmPart (c x)) (VG x)) 2
      (volume.restrict U)).toReal ≤ Vₑ := by
    change (eLpNorm aV 2 (volume.restrict U)).toReal = Vₑ at haVe
    rw [hVGval, ← haVe]
    refine ENNReal.toReal_mono haV.eLpNorm_ne_top (eLpNorm_mono
      (hψL.aestronglyMeasurable.mul haV.aestronglyMeasurable) fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hRange x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hRange x).2
  have hDrift {v : Vec d → Vec d} (hv : MemVectorL2On U v) :
      |∫ x in U, vecDot (b x) (v x) * (ψ x ^ 2 * z.toFun x)| ≤
        T * (eLpNorm (fun x => formMagnitude (symmPart (c x)) (ψ x • v x)) 2
          (volume.restrict U)).toReal * W := by
    have hvψ : MemVectorL2On U (fun x => ψ x • v x) := fun i => hψL.fun_mul (hv i)
    have hI := integrableOn_drift_mul hd hb₀ hvψ hw
    have h := abs_integral_weighted_drift_le hd hPos hB
      (memLp_formMagnitude_energy hc hκ.le hvψ).1 hw hI
    change _ ≤ (eLpNorm B₀ (driftExponent d) (volume.restrict U)).toReal * _ * _ at h
    rw [hB₀] at h
    convert h using 2
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    by_cases hz : x ∈ Z
    · have hψz := hzero x hz
      have hxb : x ∉ U \ Z := fun h => h.2 hz
      change _ = vecDot (b₀ x) (ψ x • v x) * (ψ x * z.toFun x)
      simp [b₀, hxb, hψz]
    · change _ = vecDot (b₀ x) (ψ x • v x) * (ψ x * z.toFun x)
      rw [show b₀ x = b x from indicator_of_mem (show x ∈ U \ Z from ⟨hx, hz⟩) _, vecDot_smul_gradient]
      ring
  have hDz := hDrift z.gradMemL2
  change _ ≤ T * (eLpNorm (fun x => formMagnitude (symmPart (c x)) (G x)) 2 _).toReal * W at hDz
  rw [hGval] at hDz
  have hDV := (hDrift V.gradMemL2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hVnorm ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  let t := mulLipOfH10 hU w hψ hL (M := 1)
    (fun x => (abs_of_nonneg (hRange x).1).trans_le (hRange x).2)
  have ht : t.toFun = fun x => ψ x ^ 2 * z.toFun x := by
    funext x
    change ψ x * (ψ x * z.toFun x) = _
    rw [pow_two, mul_assoc]
  have heq := cutoff_squared_energy_identity hU hc z hz hL hψ hRange
  have hsplit : (∫ x in U, (F x - vecDot (b x) (V.grad x)) * (ψ x ^ 2 * z.toFun x)) =
      (∫ x in U, F x * (ψ x ^ 2 * z.toFun x)) -
        ∫ x in U, vecDot (b x) (V.grad x) * (ψ x ^ 2 * z.toFun x) := by
    have hI₀ := integrableOn_mul_of_memL2On hF t.toH1Function.memL2
    have hI₁ := integrableOn_drift_mul hd hb V.gradMemL2 (memLp_h10_testExponent hd hU hUb t)
    rw [ht] at hI₀ hI₁
    simp_rw [sub_mul]
    exact integral_sub hI₀ hI₁
  rw [hsplit] at heq
  have heA : A ^ 2 = ∫ x in U, ψ x ^ 2 *
      vecDot (z.grad x) (matVecMul (symmPart (c x)) (z.grad x)) := by
    refine (toReal_eLpNorm_two_sq_eq_integral_sq ha).trans (integral_congr_ae ?_)
    filter_upwards [hco] with x hx
    change (ψ x * Real.sqrt (vecDot (z.grad x) (matVecMul (symmPart (c x)) (z.grad x)))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt ((mul_nonneg hκ.le (vecNormSq_nonneg _)).trans (hx _))]
  rw [heA, heq]
  have hFabs := le_abs_self (∫ x in U, F x * (ψ x ^ 2 * z.toFun x))
  have hZabs := (neg_le_abs _).trans hDz
  have hVabs := (neg_le_abs _).trans hDV
  have hXabs := (neg_le_abs _).trans hcross
  change _ ≤ 6 * A * Y + T * (A + Vₑ) * W + _
  linarith only [hFabs, hZabs, hVabs, hXabs]

end IsotropicDrift.Foundations.DirichletCore
