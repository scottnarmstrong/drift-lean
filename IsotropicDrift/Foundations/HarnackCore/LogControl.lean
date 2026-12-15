/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.LogMoment
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Ambient.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import PDEFoundation.Measure.NormalizedLp
import IsotropicDrift.Foundations.Poincare.PerforatedSobolev
import IsotropicDrift.Foundations.Truncation.Coercivity
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Analysis.Inequalities.PoincareAdjustMean.Basic
import PDEFoundation.Measure.LpPower

/-!
# The logarithmic moment from the exterior Poincaré inequality

The two comparisons with constants in Section 9.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open Truncation

/-- The logarithmic energy and the exterior Poincaré assumption
`e.harnack.poincare` give `e.harnack.log` in Section 9. -/
theorem exists_log_moment_from_energy {d : ℕ} (hd : 3 ≤ d) {CP K : ℝ}
    (hCP : 0 ≤ CP) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
    let B := euclideanBall (0 : Vec d) 1
    let G := euclideanBall (0 : Vec d) 1.25
    let c := (volume.real (euclideanBall (0 : Vec d) (1 / 2))) / 2
    ∀ {U E F : Set (Vec d)}, G ⊆ U → MeasurableSet E →
      c ≤ volume.real (B ∩ E) →
      (∀ v : H1Function G, ∃ m : ℝ,
        (∫ x in B ∩ E, |v.toFun x - m|) ≤ CP *
          (euclideanFieldELpNormOn (G ∩ F) 2 v.grad).toReal) →
    ∀ (l : H1Function U) (A : Vec d → Mat d),
      AEMeasurable A (volume.restrict U) →
    ∀ {lam M Θ : ℝ}, 0 < lam → lam ≤ 1 → 0 ≤ M → 0 ≤ Θ →
      (∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) →
      (∀ᵐ x ∂volume.restrict (G ∩ F), ∀ v : Vec d,
        1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) →
      (∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        vecEuclideanNorm (matVecMul (A x) v) ≤ M * vecEuclideanNorm v) →
      (∫ x in G, vecDot (l.grad x) (matVecMul (symmPart (A x)) (l.grad x))) ≤ (K * Θ) ^ 2 →
    ∃ m : ℝ, (∫ x in B, |l.toFun x - m| ∂weightedMeasure U E lam) ≤ C * Θ := by
  obtain ⟨Csp, hCsp, hSP⟩ := Poincare.exists_critical_sobolev_poincare_on_euclideanBall hd
  let B := euclideanBall (0 : Vec d) 1
  let G := euclideanBall (0 : Vec d) 1.25
  let c := (volume.real (euclideanBall (0 : Vec d) (1 / 2))) / 2
  let q := sobolevConjugate d 2
  let CE := CP * ((Real.sqrt (1 / 2))⁻¹ * K)
  let CG := (volume B).toReal ^ (1 - 1 / q) * (Csp.toReal * K)
  have hCE : 0 ≤ CE := by dsimp only [CE]; positivity
  have hCG : 0 ≤ CG := by dsimp only [CG]; positivity
  have hc : 0 < c := div_pos (volume_euclideanBall_toReal_pos _ (by norm_num)) (by norm_num)
  let C := CE + CG + (CE + CG) / c * volume.real B
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro _B _G _c U E F hGU hE hmass hP l A hA lam M Θ hlam hlam₁ hM hΘ hEll hExt hbound hEnergy
  have hBG : B ⊆ G := euclideanBall_mono (by norm_num) (by norm_num)
  have hBU := hBG.trans hGU
  have hBOpen : IsOpen B := isOpen_euclideanBall _ _
  have hGOpen : IsOpen G := isOpen_euclideanBall _ _
  have hBFin : volume B ≠ ⊤ := volume_euclideanBall_ne_top _ zero_le_one
  have hGμ := Measure.restrict_mono_set volume hGU
  let lG := l.restrict hGOpen hGU
  let lB := l.restrict hBOpen hBU
  have hlgm : AEStronglyMeasurable l.grad (volume.restrict U) :=
    (memLp_pi_iff.mpr l.gradMemL2).aestronglyMeasurable
  have hW := (memLp_formMagnitude hM hA hlgm l.gradMemL2.memLp_vecEuclideanNorm
    (hbound.mono fun x hx => hx (l.grad x))).mono_measure hGμ
  have hWx : (eLpNorm (fun x => formMagnitude (symmPart (A x)) (l.grad x)) 2
      (volume.restrict G)).toReal ^ 2 ≤ (K * Θ) ^ 2 := by
    refine (PDE.toReal_eLpNorm_two_sq_eq_integral_sq hW).le.trans ?_
    refine (integral_congr_ae ?_).le.trans hEnergy
    filter_upwards [ae_mono hGμ hEll] with x hx
    exact Real.sq_sqrt ((mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx (l.grad x)))
  have hWb : (eLpNorm (fun x => formMagnitude (symmPart (A x)) (l.grad x)) 2
      (volume.restrict G)).toReal ≤ K * Θ :=
    (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (mul_nonneg hK hΘ) (by norm_num : 2 ≠ 0)).mp hWx
  have hgrad {S : Set (Vec d)} (hSG : S ⊆ G) {r : ℝ} (hr : 0 < r)
      (hell : ∀ᵐ x ∂volume.restrict S, ∀ v : Vec d,
        r * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) :
      (euclideanFieldELpNormOn S 2 l.grad).toReal ≤ (Real.sqrt r)⁻¹ * (K * Θ) := by
    have hS := Measure.restrict_mono_set volume hSG
    exact (toReal_grad_norm_le_of_coercive hS hr
      (l.gradMemL2.memLp_vecEuclideanNorm.mono_measure (hS.trans hGμ)) hW hell).trans
      (mul_le_mul_of_nonneg_left hWb (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  obtain ⟨m, hm⟩ := hP lG
  have hEbound : (∫ x in B ∩ E, |l.toFun x - m|) ≤ CE * Θ := by
    exact hm.trans ((mul_le_mul_of_nonneg_left
      (hgrad inter_subset_left (by norm_num : (0 : ℝ) < 1 / 2) hExt) hCP).trans_eq (by dsimp only [CE]; ring))
  let a := integralAverage B lB.toFun
  let f := fun x => lB.toFun x - a
  have hS := hSP (0 : Vec d) 1 zero_lt_one lB
  have hg := lB.gradMemL2.memLp_vecEuclideanNorm
  have hf : MemLp f (ENNReal.ofReal q) (volume.restrict B) :=
    hS.trans_lt (ENNReal.mul_lt_top hCsp.lt_top hg.eLpNorm_lt_top)
  have hq : 1 ≤ q := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    unfold q sobolevConjugate
    apply (le_div_iff₀ (by linarith only [hd'] : 0 < (d : ℝ) - 2)).mpr
    linarith only [hd']
  have hfn := ENNReal.toReal_mono (ENNReal.mul_ne_top hCsp hg.eLpNorm_ne_top) hS
  rw [ENNReal.toReal_mul] at hfn
  have hgradB := hgrad hBG hlam (ae_mono (Measure.restrict_mono_set _ hBU) hEll)
  have hBbound : (∫ x in B, |l.toFun x - a|) ≤ CG * lam ^ (-(1 / 2 : ℝ)) * Θ := by
    calc
      _ ≤ (volume B).toReal ^ (1 - 1 / q) * (eLpNorm f (ENNReal.ofReal q) (volume.restrict B)).toReal :=
        PoincareAdjustMean.setIntegral_abs_le hBOpen.measurableSet Subset.rfl hBFin hq hf
      _ ≤ (volume B).toReal ^ (1 - 1 / q) * (Csp.toReal * ((Real.sqrt lam)⁻¹ * (K * Θ))) := by
        gcongr
        exact hfn.trans (mul_le_mul_of_nonneg_left hgradB ENNReal.toReal_nonneg)
      _ = _ := by
        rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow]
        dsimp only [CG]
        ring
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBFin
  refine ⟨m, weighted_log_moment_le hd hBU hBOpen.measurableSet hE hBFin hc hmass le_rfl
    hlam hlam₁ (lB.memL2.integrable (by norm_num)) hΘ hCE hCG hEbound hBbound⟩

end IsotropicDrift.Foundations.HarnackCore

end
