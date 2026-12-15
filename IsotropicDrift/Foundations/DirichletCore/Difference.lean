/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Foundations.RoughDrift.Defs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Sobolev.Ch4.H10Algebra
import IsotropicDrift.Foundations.RoughDrift.Uniqueness

/-!
# Difference equation for the lifted Dirichlet solutions
-/

public section

open PDE PDE.Ch4Infra MeasureTheory

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

/-- Subtract the drift-free equation from the gauged equation with the same lift.
The paper, Section 15. -/
theorem weakSolution_sub_driftFree (hd : 3 ≤ d) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {c : Vec d → Mat d} {b : Vec d → Vec d}
    (hb : RoughDrift.MemDriftLpOn U b) {ρ f : Vec d → ℝ} {ρbar : ℝ}
    {uG V G : H1Function U} (huGtrace : SameTrace uG G) (hVtrace : SameTrace V G)
    (huG : IsWeakSolution U c b (fun x => ρ x * f x) uG)
    (hV : IsWeakSolution U c 0 (fun x => ρbar * f x) V) :
    (∃ z : H10Function U, z.toFun =ᵐ[volume.restrict U] (uG - V).toFun ∧
      z.grad =ᵐ[volume.restrict U] (uG - V).grad) ∧
    IsWeakSolution U c b (fun x => (ρ x - ρbar) * f x - vecDot (b x) (V.grad x)) (uG - V) := by
  constructor
  · obtain ⟨u₀, huu, huD⟩ := huGtrace
    obtain ⟨v₀, hvv, hvD⟩ := hVtrace
    refine ⟨h10Sub u₀ v₀, ?_, ?_⟩
    · filter_upwards [huu, hvv] with x hu hv
      change u₀.toFun x - v₀.toFun x = uG.toFun x - V.toFun x
      rw [← hu, ← hv, sub_sub_sub_cancel_right]
    · filter_upwards [huD, hvD] with x hu hv
      change u₀.grad x - v₀.grad x = uG.grad x - V.grad x
      rw [← hu, ← hv, sub_sub_sub_cancel_right]
  · intro φ
    obtain ⟨huC, hub, huF, hueq⟩ := huG φ
    obtain ⟨hVC, _, hVF, hVeq⟩ := hV φ
    have hVb := RoughDrift.integrableOn_drift_test hd hU hUb hb V φ
    have hzero (v : Vec d) : vecDot (0 : Vec d) v = 0 := by
      simp [vecDot]
    simp only [Pi.zero_apply, hzero, zero_mul, integral_zero, add_zero] at hVeq
    have hC : (fun x => vecDot (matVecMul (c x) ((uG - V).grad x)) (φ.grad x)) =
        (fun x => vecDot (matVecMul (c x) (uG.grad x)) (φ.grad x)) -
        (fun x => vecDot (matVecMul (c x) (V.grad x)) (φ.grad x)) := by
      funext x
      change vecDot ((c x).mulVec (uG.grad x - V.grad x)) _ = _
      rw [Matrix.mulVec_sub]
      simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rfl
    have hB : (fun x => vecDot (b x) ((uG - V).grad x) * φ.toFun x) =
        (fun x => vecDot (b x) (uG.grad x) * φ.toFun x) -
        (fun x => vecDot (b x) (V.grad x) * φ.toFun x) := by
      funext x
      change vecDot (b x) (uG.grad x - V.grad x) * _ = _
      rw [Pi.sub_apply, ← sub_mul]
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hF : (fun x => ((ρ x - ρbar) * f x - vecDot (b x) (V.grad x)) * φ.toFun x) =
        (fun x => ρ x * f x * φ.toFun x) -
        (fun x => ρbar * f x * φ.toFun x) -
        (fun x => vecDot (b x) (V.grad x) * φ.toFun x) := by
      funext x
      simp only [Pi.sub_apply, sub_mul]
    rw [hC, hB, hF]
    refine ⟨huC.sub hVC, hub.sub hVb, (huF.sub hVF).sub hVb, ?_⟩
    change (∫ x in U, vecDot (matVecMul (c x) (uG.grad x)) (φ.grad x) -
        vecDot (matVecMul (c x) (V.grad x)) (φ.grad x)) +
      (∫ x in U, vecDot (b x) (uG.grad x) * φ.toFun x -
        vecDot (b x) (V.grad x) * φ.toFun x) =
      ∫ x in U, ρ x * f x * φ.toFun x - ρbar * f x * φ.toFun x -
        vecDot (b x) (V.grad x) * φ.toFun x
    have hFsub : IntegrableOn (fun x => ρ x * f x * φ.toFun x - ρbar * f x * φ.toFun x) U :=
      huF.sub hVF
    rw [integral_sub huC hVC, integral_sub hub hVb, integral_sub hFsub hVb,
      integral_sub huF hVF]
    linarith only [hueq, hVeq]

end IsotropicDrift.Foundations.DirichletCore
