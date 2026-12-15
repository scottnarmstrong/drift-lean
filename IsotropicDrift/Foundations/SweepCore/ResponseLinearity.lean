/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.NeumannResponse
import PDEFoundation.PDE.DGNM.ScalingMeasure

/-!
# Linearity and locality of the scalar Neumann response

The zero-extended Neumann gradient in Section 8 is linear as a field
class and depends only on the source class on the solve ball.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.SweepCore

open PDE

variable {d : ℕ}

private theorem ae_pullback {c : Vec d} {R : ℝ} (hR : 0 < R)
    {g h : Vec d → ℝ} (he : g =ᵐ[volumeOn (euclideanBall c R)] h) :
    (fun x => R * g (R • x + c)) =ᵐ[volumeOn (euclideanBall (0 : Vec d) 1)]
      (fun x => R * h (R • x + c)) := by
  have hh : ∀ᵐ x ∂volumeOn (translateSet c (R • euclideanBall (0 : Vec d) 1)), g x = h x := by
    rwa [← euclideanBall_eq_translateSet_smul_unit_of_pos c hR]
  exact ((DGNM.ae_comp_affineScale_iff c hR).mpr hh).mono
    (fun _ hx => congrArg (R * ·) hx)

/-- Equal scalar sources on the solve ball give the same chosen
Neumann gradient representative. -/
theorem sweepNeumannResponse_congr {c : Vec d} {R : ℝ} (hR : 0 < R)
    {g h : Vec d → ℝ} (he : g =ᵐ[volumeOn (euclideanBall c R)] h) :
    sweepNeumannResponse c R g = sweepNeumannResponse c R h := by
  classical
  have he' := ae_pullback hR he
  unfold sweepNeumannResponse
  rw [ite_eq_left hR, ite_eq_left hR]
  by_cases hg : MemLp (fun x => R * g (R • x + c)) 2 (volumeOn (euclideanBall (0 : Vec d) 1))
  · have hh := (memLp_congr_ae he').mp hg
    rw [dite_eq_left hg, dite_eq_left hh]
    have hLp : hg.toLp _ = hh.toLp _ := Lp.ext
      ((hg.coeFn_toLp.trans he').trans hh.coeFn_toLp.symm)
    rw [hLp]
  · have hh := fun hmem => hg ((memLp_congr_ae he').mpr hmem)
    rw [dite_eq_right hg, dite_eq_right hh]

/-- On the scalar `L²` domain, the physical Neumann gradient is additive
and homogeneous a.e. after zero extension. -/
theorem sweepNeumannResponse_add_smul {c : Vec d} {R : ℝ} (hR : 0 < R)
    {g h : Vec d → ℝ} (hg : MemLp g 2 (volumeOn (euclideanBall c R)))
    (hh : MemLp h 2 (volumeOn (euclideanBall c R))) (a : ℝ) :
    sweepNeumannResponse c R (g + a • h) =ᵐ[volume]
      (fun x => sweepNeumannResponse c R g x + a • sweepNeumannResponse c R h x) := by
  classical
  let U := euclideanBall c R
  let B := euclideanBall (0 : Vec d) 1
  let F (f : Vec d → ℝ) := fun x => R * f (R • x + c)
  have he : F (g + a • h) = F g + a • F h := by
    funext x
    change R * (g (R • x + c) + a * h (R • x + c)) =
      R * g (R • x + c) + a * (R * h (R • x + c))
    ring
  have hg' : MemLp (F g) 2 (volumeOn B) := memLp_sweepPullback hR hg
  have hh' : MemLp (F h) 2 (volumeOn B) := memLp_sweepPullback hR hh
  have hgh' : MemLp (F (g + a • h)) 2 (volumeOn B) := by
    rw [he]
    exact hg'.add (hh'.const_smul a)
  have hLp : hgh'.toLp (F (g + a • h)) = hg'.toLp (F g) + a • hh'.toLp (F h) := by
    rw [← MemLp.toLp_const_smul a hh', ← MemLp.toLp_add hg' (hh'.const_smul a)]
    apply Lp.ext
    filter_upwards [hgh'.coeFn_toLp, (hg'.add (hh'.const_smul a)).coeFn_toLp] with x hx hy
    rw [hx, hy, he]
  let P := sweepUnitResponse d
  let G := P (hg'.toLp (F g))
  let H := P (hh'.toLp (F h))
  have hsum : ∀ᵐ x ∂volumeOn B, (G + a • H) x = G x + a • H x := by
    filter_upwards [Lp.coeFn_add G (a • H), Lp.coeFn_smul a H] with x hx hy
    rw [hx]
    exact congrArg (G x + ·) hy
  have hrec (x : Vec d) : R⁻¹ • (R • x + c - c) = x := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hsum' : ∀ᵐ x ∂volumeOn U,
      (G + a • H) (R⁻¹ • (x - c)) = G (R⁻¹ • (x - c)) + a • H (R⁻¹ • (x - c)) := by
    have h := (DGNM.ae_comp_affineScale_iff (V := B) c hR
      (P := fun x => (G + a • H) (R⁻¹ • (x - c)) =
        G (R⁻¹ • (x - c)) + a • H (R⁻¹ • (x - c)))).mp
      (by simpa only [hrec] using hsum)
    rwa [← euclideanBall_eq_translateSet_smul_unit_of_pos c hR] at h
  have hgh : P (hgh'.toLp (F (g + a • h))) = G + a • H := by
    rw [hLp, map_add, map_smul]
  unfold sweepNeumannResponse
  rw [ite_eq_left hR, ite_eq_left hR, ite_eq_left hR]
  rw [dite_eq_left hgh', dite_eq_left hg', dite_eq_left hh']
  change U.indicator (fun x => ((P (hgh'.toLp _)) (R⁻¹ • (x - c))).toVec) =ᵐ[volume] _
  rw [hgh]
  filter_upwards [(ae_restrict_iff' (measurableSet_euclideanBall c R)).mp hsum'] with x hx
  by_cases hxU : x ∈ U
  · let y := R⁻¹ • (x - c)
    have heq : ((G + a • H) y).toVec = (G y).toVec + a • (H y).toVec :=
      congrArg (fun v : HilbertVec d => v.toVec) (hx hxU)
    change U.indicator (fun x => ((G + a • H) (R⁻¹ • (x - c))).toVec) x =
      U.indicator (fun x => (G (R⁻¹ • (x - c))).toVec) x +
        a • U.indicator (fun x => (H (R⁻¹ • (x - c))).toVec) x
    simpa only [indicator_of_mem hxU] using heq
  · change U.indicator _ x = U.indicator _ x + a • U.indicator _ x
    simp only [indicator_of_notMem hxU, smul_zero, add_zero]

end IsotropicDrift.Foundations.SweepCore
