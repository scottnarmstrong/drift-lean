/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import PDEFoundation.Sobolev.H1.ZeroExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Restricting the compact-test Sobolev estimate

A test on the smaller equation ball extends by zero to the ball of
Section 9.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

/-- The exterior Sobolev estimate on compact tests passes to a smaller open domain
by zero extension of the test and its gradient. -/
theorem compact_sobolev_restrict {d : ℕ} {U₀ U E F : Set (Vec d)}
    (hU₀ : IsOpen U₀) (hU : IsOpen U) (hsub : U ⊆ U₀) {CS : ℝ}
    (hSob : ∀ f : H1Function U₀, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U₀ →
      eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict E) ≤
        ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 f.grad)
    (f : H10Function U) (hc : HasCompactSupport f.toFun) (hfs : tsupport f.toFun ⊆ U) :
    eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict (U ∩ E)) ≤
      ENNReal.ofReal CS * euclideanFieldELpNormOn (U ∩ F) 2 f.grad := by
  let w := f.zeroExtend hU₀ hU hsub
  have hw : w.toH1Function.toFun = U.indicator f.toFun := rfl
  have hg : w.grad = U.indicator f.grad := rfl
  have hws : tsupport w.toH1Function.toFun ⊆ tsupport f.toFun := by
    rw [hw]
    apply closure_mono
    intro x hx hz
    by_cases hu : x ∈ U
    · exact hx (indicator_of_mem hu f.toFun ▸ hz)
    · exact hx (indicator_of_notMem hu _)
  have hww := hSob w.toH1Function (hc.of_isClosed_subset isClosed_closure hws)
    (hws.trans (hfs.trans hsub))
  have he : (fun x => vecEuclideanNorm (w.grad x)) =
      U.indicator (fun x => vecEuclideanNorm (f.grad x)) := by
    rw [hg]
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  rw [hw, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
    Measure.restrict_restrict hU.measurableSet] at hww
  change _ ≤ ENNReal.ofReal CS * eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict F) at hww
  rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
    Measure.restrict_restrict hU.measurableSet] at hww
  exact hww

end IsotropicDrift.Foundations.HarnackCore

end
