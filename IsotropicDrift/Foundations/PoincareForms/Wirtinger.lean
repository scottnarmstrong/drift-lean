/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.Sobolev.Inequalities.ConvexPoincare
import PDEFoundation.Sobolev.W1p.Mean
import PDEFoundation.Geometry.EuclideanBall

/-! # Poincaré–Wirtinger on convex sets, balls and cubes

`‖u - (u)_U‖_{L^p(U)} ≤ 2^d D ‖∇u‖_{L^p(U)}` for `1 ≤ p < ∞` and `U` bounded open
convex of Euclidean diameter at most `D`, in plain and underlined norms
(Section 6, Section 9, Section 11, Section 15).

All statements wrap `PDE.meanZeroPoincare_on_boundedConvexDomain_unnormalized`,
applied to `u - (u)_U`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {U : Set (Vec d)}

/-- Poincaré–Wirtinger on a bounded open convex set. -/
theorem poincareWirtinger_convex {p : ℝ} (hp : 1 ≤ p) (hU : IsOpenBoundedConvexDomain U)
    (hne : U.Nonempty) {D : ℝ} (hD : 0 ≤ D) (hdiam : HasEuclideanDiameterLE U D)
    (u : W1pFunction U (ENNReal.ofReal p)) :
    eLpNorm (fun x => u.toFun x - integralAverage U u.toFun) (ENNReal.ofReal p)
        (volume.restrict U) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * D) *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
          (volume.restrict U) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  have hpos : 0 < volume U := hU.isOpen.measure_pos _ hne
  have htop : volume U < ∞ := by
    have h := measure_lt_top (volumeOn U) univ
    rwa [volumeOn, Measure.restrict_apply_univ] at h
  have h := meanZeroPoincare_on_boundedConvexDomain_unnormalized hp hU hdiam hD hpos htop
    u.subAverage (u.meanZeroOn_subAverage hpos htop)
  have hv : u.subAverage.toFun = fun x => u.toFun x - integralAverage U u.toFun := by
    funext x
    exact W1pFunction.subAverage_apply u x
  have hg : u.subAverage.grad = u.grad := by
    funext x
    exact W1pFunction.subAverage_grad u x
  unfold eLpNormOn euclideanFieldELpNormOn eLpNormOn volumeOn at h
  rwa [hv, hg] at h

/-- Poincaré–Wirtinger on a bounded open convex set, underlined norms. -/
theorem poincareWirtinger_convex_avg {p : ℝ} (hp : 1 ≤ p) (hU : IsOpenBoundedConvexDomain U)
    (hne : U.Nonempty) {D : ℝ} (hD : 0 ≤ D) (hdiam : HasEuclideanDiameterLE U D)
    (u : W1pFunction U (ENNReal.ofReal p)) :
    avgLpNorm (ENNReal.ofReal p) U (fun x => u.toFun x - integralAverage U u.toFun) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * D) *
        avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (u.grad x)) := by
  have : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  have htop : volume U < ∞ := by
    have h := measure_lt_top (volumeOn U) univ
    rwa [volumeOn, Measure.restrict_apply_univ] at h
  exact avgLpNorm_le_mul_of_eLpNorm_le htop.ne
    (poincareWirtinger_convex hp hU hne hD hdiam u)

/-- Poincaré–Wirtinger on a Euclidean ball. -/
theorem poincareWirtinger_ball {p : ℝ} (hp : 1 ≤ p) (x : Vec d) {R : ℝ} (hR : 0 < R)
    (u : W1pFunction (euclideanBall x R) (ENNReal.ofReal p)) :
    eLpNorm (fun y => u.toFun y - integralAverage (euclideanBall x R) u.toFun)
        (ENNReal.ofReal p) (volume.restrict (euclideanBall x R)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (2 * R)) *
        eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal p)
          (volume.restrict (euclideanBall x R)) :=
  poincareWirtinger_convex hp (isOpenBoundedConvexDomain_euclideanBall x hR)
    ⟨x, center_mem_euclideanBall x hR⟩ (by positivity)
    (hasEuclideanDiameterLE_euclideanBall x hR) u

/-- Poincaré–Wirtinger on a Euclidean ball, underlined norms. -/
theorem poincareWirtinger_ball_avg {p : ℝ} (hp : 1 ≤ p) (x : Vec d) {R : ℝ} (hR : 0 < R)
    (u : W1pFunction (euclideanBall x R) (ENNReal.ofReal p)) :
    avgLpNorm (ENNReal.ofReal p) (euclideanBall x R)
        (fun y => u.toFun y - integralAverage (euclideanBall x R) u.toFun) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (2 * R)) *
        avgLpNorm (ENNReal.ofReal p) (euclideanBall x R)
          (fun y => vecEuclideanNorm (u.grad y)) :=
  poincareWirtinger_convex_avg hp (isOpenBoundedConvexDomain_euclideanBall x hR)
    ⟨x, center_mem_euclideanBall x hR⟩ (by positivity)
    (hasEuclideanDiameterLE_euclideanBall x hR) u

/-- Poincaré–Wirtinger on a cube of side `R`. -/
theorem poincareWirtinger_cube {p : ℝ} (hp : 1 ≤ p) (x : Vec d) {R : ℝ} (hR : 0 < R)
    (u : W1pFunction (cube x R) (ENNReal.ofReal p)) :
    eLpNorm (fun y => u.toFun y - integralAverage (cube x R) u.toFun)
        (ENNReal.ofReal p) (volume.restrict (cube x R)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * R)) *
        eLpNorm (fun y => vecEuclideanNorm (u.grad y)) (ENNReal.ofReal p)
          (volume.restrict (cube x R)) :=
  poincareWirtinger_convex hp (isOpenBoundedConvexDomain_cube x R)
    ⟨x, center_mem_cube x hR⟩ (by positivity) (hasEuclideanDiameterLE_cube x hR) u

/-- Poincaré–Wirtinger on a cube of side `R`, underlined norms. -/
theorem poincareWirtinger_cube_avg {p : ℝ} (hp : 1 ≤ p) (x : Vec d) {R : ℝ} (hR : 0 < R)
    (u : W1pFunction (cube x R) (ENNReal.ofReal p)) :
    avgLpNorm (ENNReal.ofReal p) (cube x R)
        (fun y => u.toFun y - integralAverage (cube x R) u.toFun) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * R)) *
        avgLpNorm (ENNReal.ofReal p) (cube x R)
          (fun y => vecEuclideanNorm (u.grad y)) :=
  poincareWirtinger_convex_avg hp (isOpenBoundedConvexDomain_cube x R)
    ⟨x, center_mem_cube x hR⟩ (by positivity) (hasEuclideanDiameterLE_cube x hR) u

/-- The `L¹`–`L²` form on a convex set for `H¹` functions, underlined norms. -/
theorem poincareWirtinger_convex_one_two (hU : IsOpenBoundedConvexDomain U)
    (hne : U.Nonempty) {D : ℝ} (hD : 0 ≤ D) (hdiam : HasEuclideanDiameterLE U D)
    (u : H1Function U) :
    avgLpNorm 1 U (fun x => u.toFun x - integralAverage U u.toFun) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * D) *
        avgLpNorm 2 U (fun x => vecEuclideanNorm (u.grad x)) := by
  have : IsFiniteMeasure (volumeOn U) := hU.isFiniteMeasure_volumeOn
  have hpos : 0 < volume U := hU.isOpen.measure_pos _ hne
  have htop : volume U < ∞ := by
    have h := measure_lt_top (volumeOn U) univ
    rwa [volumeOn, Measure.restrict_apply_univ] at h
  have h12 : ENNReal.ofReal 1 ≤ (2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_one]
    exact one_le_two
  let v : W1pFunction U (ENNReal.ofReal 1) :=
    { toFun := u.toFun
      grad := u.grad
      memLp := u.memL2.mono_exponent h12
      gradMemLp := fun i => (u.gradMemL2 i).mono_exponent h12
      hasWeakGradient := u.hasWeakGradient }
  have h := poincareWirtinger_convex_avg le_rfl hU hne hD hdiam v
  have h' : avgLpNorm 1 U (fun x => u.toFun x - integralAverage U u.toFun) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * D) *
        avgLpNorm 1 U (fun x => vecEuclideanNorm (u.grad x)) := by
    simpa only [ENNReal.ofReal_one] using! h
  exact h'.trans (mul_le_mul_right
    (avgLpNorm_mono_exponent one_le_two hpos htop _) _)

/-- `‖u - (u)_B‖_{L̲¹(B)} ≤ 2^d (2R) ‖∇u‖_{L̲²(B)}` on a ball. -/
theorem poincareWirtinger_ball_one_two (x : Vec d) {R : ℝ} (hR : 0 < R)
    (u : H1Function (euclideanBall x R)) :
    avgLpNorm 1 (euclideanBall x R)
        (fun y => u.toFun y - integralAverage (euclideanBall x R) u.toFun) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (2 * R)) *
        avgLpNorm 2 (euclideanBall x R) (fun y => vecEuclideanNorm (u.grad y)) :=
  poincareWirtinger_convex_one_two (isOpenBoundedConvexDomain_euclideanBall x hR)
    ⟨x, center_mem_euclideanBall x hR⟩ (by positivity)
    (hasEuclideanDiameterLE_euclideanBall x hR) u

/-- The `L¹`–`L²` form on a cube. -/
theorem poincareWirtinger_cube_one_two (x : Vec d) {R : ℝ} (hR : 0 < R)
    (u : H1Function (cube x R)) :
    avgLpNorm 1 (cube x R) (fun y => u.toFun y - integralAverage (cube x R) u.toFun) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * R)) *
        avgLpNorm 2 (cube x R) (fun y => vecEuclideanNorm (u.grad y)) :=
  poincareWirtinger_convex_one_two (isOpenBoundedConvexDomain_cube x R)
    ⟨x, center_mem_cube x hR⟩ (by positivity) (hasEuclideanDiameterLE_cube x hR) u

end IsotropicDrift.Foundations.PoincareForms

end
