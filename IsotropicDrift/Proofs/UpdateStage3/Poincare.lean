/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Wirtinger
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateBounds.EnergyBound

/-!
# Poincaré's inequality on a cube in squared form

`∫_{Q} |u - (u)_Q|² ≤ (2^d √d R)² ∫_{Q} |∇u|²` for `u ∈ H¹(Q)` and a cube `Q` of side `R`
(Section 6), from `poincareWirtinger_cube` with `p = 2`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Foundations.PoincareForms IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The squared `L²` norm of an `L²` function as an integral. -/
theorem stage3_sq_toReal_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hI : (∫ x, ‖f x‖ ^ ((2 : ℝ≥0∞).toReal) ∂μ) = ∫ x, f x ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have h0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [h, ENNReal.toReal_ofReal (by rw [hI]; positivity), hI]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- **Poincaré on a cube, squared form.** -/
theorem stage3_poincare_cube_sq (x : Vec d) {R : ℝ} (hR : 0 < R)
    (u : H1Function (cube x R)) :
    ∫ y in cube x R, (u.toFun y - integralAverage (cube x R) u.toFun) ^ 2 ≤
      ((2 : ℝ) ^ d * (Real.sqrt d * R)) ^ 2 * ∫ y in cube x R, vecNormSq (u.grad y) := by
  let uW : W1pFunction (cube x R) (ENNReal.ofReal 2) :=
    { toFun := u.toFun
      grad := u.grad
      memLp := by simpa only [ENNReal.ofReal_ofNat] using u.memL2
      gradMemLp := fun i => by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2 i
      hasWeakGradient := u.hasWeakGradient }
  have h := poincareWirtinger_cube (p := 2) (by norm_num) x hR uW
  simp only [ENNReal.ofReal_ofNat] at h
  have h' : eLpNorm (fun y => u.toFun y - integralAverage (cube x R) u.toFun) 2
      (volume.restrict (cube x R)) ≤ ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * R)) *
        vecLpNorm 2 (cube x R) u.grad := h
  clear h
  set C : ℝ := (2 : ℝ) ^ d * (Real.sqrt d * R) with hC
  have hC0 : 0 ≤ C := by positivity
  have : IsFiniteMeasure (volume.restrict (cube x R)) :=
    (isOpenBoundedConvexDomain_cube x R).isFiniteMeasure_volumeOn
  have hmem : MemLp (fun y => u.toFun y - integralAverage (cube x R) u.toFun) 2
      (volume.restrict (cube x R)) := u.memL2.sub (memLp_const _)
  have hgrad : VecMemLp 2 (cube x R) u.grad := u.gradMemL2
  have hsq := stage3_sq_toReal_eLpNorm hmem
  have hfin : eLpNorm (fun y => u.toFun y - integralAverage (cube x R) u.toFun) 2
      (volume.restrict (cube x R)) ≠ ⊤ := hmem.eLpNorm_ne_top
  have hb := vecLpNorm_two_sq hgrad
  have h2 := pow_le_pow_left' h' 2
  rw [mul_pow, hb, ← ENNReal.ofReal_pow hC0, ← ENNReal.ofReal_mul (by positivity)] at h2
  have h3 : ENNReal.ofReal (∫ y in cube x R, (u.toFun y - integralAverage (cube x R) u.toFun) ^ 2) ≤
      ENNReal.ofReal (C ^ 2 * ∫ y in cube x R, vecNormSq (u.grad y)) := by
    refine le_trans (le_of_eq ?_) h2
    rw [← hsq, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have : 0 ≤ ∫ y in cube x R, vecNormSq (u.grad y) :=
      integral_nonneg fun y => vecNormSq_nonneg _
    positivity)).mp h3

end IsotropicDrift.UpdateStage3
