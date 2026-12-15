/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Algebra

/-!
# Addition of the supported representatives

The zero-boundary condition is preserved by adding the smooth
approximating sequences term by term.
-/

public section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Adding two supported smooth approximations preserves the boundary condition. -/
noncomputable def addSupportedSmoothApproximation {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u v : W1pFunction U p}
    (hu : u.SupportedSmoothApproximation) (hv : v.SupportedSmoothApproximation) :
    (u + v).SupportedSmoothApproximation where
  approx := fun n => hu.approx n + hv.approx n
  approx_smooth := fun n => (hu.approx_smooth n).add (hv.approx_smooth n)
  approx_hasCompactSupport := fun n => (hu.approx_hasCompactSupport n).add (hv.approx_hasCompactSupport n)
  approx_tsupport_subset := fun n =>
    (tsupport_add _ _).trans (union_subset (hu.approx_tsupport_subset n) (hv.approx_tsupport_subset n))
  tendsto_value := by
    have hs := hu.tendsto_value.add hv.tendsto_value
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le) fun n => ?_
    have he : hu.approx n + hv.approx n - (u + v).toFun =
        (hu.approx n - u.toFun) + (hv.approx n - v.toFun) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, W1pFunction.add_toFun]
      ring
    rw [he]
    exact eLpNorm_add_le Fact.out
  tendsto_grad := fun i => by
    have hs := (hu.tendsto_grad i).add (hv.tendsto_grad i)
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le) fun n => ?_
    have he : (fun x => fderiv ℝ (hu.approx n + hv.approx n) x (basisVec i) -
        (u + v).grad x i) =
        (fun x => fderiv ℝ (hu.approx n) x (basisVec i) - u.grad x i) +
          (fun x => fderiv ℝ (hv.approx n) x (basisVec i) - v.grad x i) := by
      funext x
      rw [fderiv_add ((hu.approx_smooth n).differentiable (by simp) x)
        ((hv.approx_smooth n).differentiable (by simp) x)]
      simp only [W1pFunction.add_grad, add_apply, Pi.add_apply]
      ring
    rw [he]
    exact eLpNorm_add_le Fact.out

/-- The sum of two representative-level zero-boundary (H^1) functions. -/
@[expose] noncomputable def addH10 {d : ℕ} {U : Set (Vec d)}
    (u v : H10Function U) : H10Function U :=
  (u.toH1Function + v.toH1Function).toH10Function
    (addSupportedSmoothApproximation u.supportedSmoothApproximation v.supportedSmoothApproximation)

/-- The weak gradient of the sum is the sum of the weak gradients. -/
@[simp]
theorem addH10_grad {d : ℕ} {U : Set (Vec d)} (u v : H10Function U) (x : Vec d) (i : Fin d) :
    (addH10 u v).grad x i = u.grad x i + v.grad x i := rfl

end IsotropicDrift.Foundations.Bogovskii
