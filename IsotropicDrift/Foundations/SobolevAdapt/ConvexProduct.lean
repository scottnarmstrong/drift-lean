/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import SobolevStatements.ConvexSobolevPoincare

/-! # Products on the manuscript's bounded convex domains

The `H¹` multiplication on cubes and balls used in the product rules follows from
the centered Sobolev–Poincaré inequality and the finite volume of the domain.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open PDE MeasureTheory
open scoped ENNReal

/-- Critical integrability of the full `H¹` value on a bounded convex domain. -/
theorem memLp_sobolevConjugate_two_of_convex {d : ℕ} (hd : 3 ≤ d)
    {U : Set (Vec d)} {D : ℝ} (hU : IsOpenBoundedConvexDomain U)
    (hUD : HasEuclideanDiameterLE U D) (hvol : 0 < volume U) (u : H1Function U) :
    MemLpOn U (ENNReal.ofReal (sobolevConjugate d 2)) u.toFun := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hUtop := hU.volume_lt_top
  let : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  obtain ⟨C, _, hSP⟩ := exists_convexSobolevPoincare_constant d (by omega)
  have hTwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  let w : W1pFunction U (ENNReal.ofReal 2) :=
    ⟨u.toFun, u.grad, by rw [hTwo]; exact u.memL2,
      fun i => by rw [hTwo]; exact u.gradMemL2 i, u.hasWeakGradient⟩
  have hs := hSP 2 (by norm_num) hd' U D hU (nonempty_of_measure_ne_zero hvol.ne') hUD w
  have hbound : eLpMeanNormOn U (ENNReal.ofReal (sobolevConjugate d 2))
      (fun x => u.toFun x - integralAverage U u.toFun) ≤
        ENNReal.ofReal (C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * D) *
          euclideanFieldELpMeanNormOn U 2 u.grad := by
    simpa only [w, hTwo] using hs
  have hg := memLp_normalizedVolumeOn_of_memLpOn u.gradMemL2.memLp_vecEuclideanNorm hvol
  let p := ENNReal.ofReal (sobolevConjugate d 2)
  let f (x : Vec d) := u.toFun x - integralAverage U u.toFun
  have hfin : eLpMeanNormOn U p f < ⊤ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)
  have hf : MemLpOn U p f := by
    change eLpNormOn U p f < ⊤
    rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hvol hUtop p f]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hUtop.ne) hfin
  have heq : f + (fun _ => integralAverage U u.toFun) = u.toFun :=
    funext fun _ => sub_add_cancel _ _
  rw [← heq]
  exact hf.add (memLp_const _)

/-- Global multiplication of an `H¹` function by a bounded `W^{1,2d}`
coefficient on a bounded convex domain, such as a cube or a round ball. -/
noncomputable def mulH1OnConvex {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)} {D : ℝ}
    (hU : IsOpenBoundedConvexDomain U) (hUD : HasEuclideanDiameterLE U D) (hvol : 0 < volume U)
    (a : W1pFunction U (ENNReal.ofReal (2 * d))) (ha : MemLpOn U ∞ a.toFun)
    (u : H1Function U) : H1Function U := by
  let : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  let q := ENNReal.ofReal (2 * d / ((d : ℝ) - 1))
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * d)) q 2 := holderTriple_two_mul_dim d hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq : q ≤ ENNReal.ofReal (sobolevConjugate d 2) := by
    apply ENNReal.ofReal_le_ofReal
    unfold sobolevConjugate
    rw [mul_comm (2 : ℝ) (d : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  exact mulH1 hU.isOpen hU.volume_lt_top.ne hp a ha u
    (MemLp.mono_exponent (memLp_sobolevConjugate_two_of_convex hd hU hUD hvol u) hq)

end IsotropicDrift.Foundations.SobolevAdapt
