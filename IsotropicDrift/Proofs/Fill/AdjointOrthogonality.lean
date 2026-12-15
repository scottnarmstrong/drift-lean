/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.HilbertAdjoint
public import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import PDEFoundation.PDE.H10GradientMean
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Preservation of gradient orthogonality by the adjoint fill

The only boundary input is that the scalar fill changes a test by an
element of the supported zero-boundary Sobolev class.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

private theorem fill_dot_sub_left (a b c : Vec d) :
    vecDot (a - b) c = vecDot a c - vecDot b c := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem fill_const_dot_h10_eq_zero (hfin : volume U ≠ ∞)
    (q : Vec d) (u : H10Function U) :
    (∫ x in U, vecDot q (u.toH1Function.grad x)) = 0 := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  simp only [vecDot]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, u.setIntegral_grad_eq_zero hfin.lt_top, mul_zero]
  · intro i _
    exact ((u.toH1Function.gradMemL2 i).integrable (by norm_num)).const_mul _

/-- Testing against a gradient commutes with the adjoint after transferring
the test by the scalar fill. The constant part is preserved by zero trace. -/
theorem fillAdjointL2_shiftedPairing (hfin : volume U ≠ ∞)
    {L : (Vec d → Vec d) → Vec d → Vec d} {T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2}
    (hT : ∀ Y : Vec d → Vec d, ∀ hY : GradMemLpOn U 2 Y,
      ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (L Y))
    {Y : Vec d → Vec d} (hY : GradMemLpOn U 2 Y) (q : Vec d)
    (w v : H1Function U) (u : H10Function U)
    (hv : v.grad =ᵐ[volumeOn U] L w.grad)
    (hu : u.toH1Function.grad =ᵐ[volumeOn U] fun x => v.grad x - w.grad x) :
    (∫ x in U, vecDot (fillAdjointL2 T Y x - q) (w.grad x)) =
      ∫ x in U, vecDot (Y x - q) (v.grad x) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let W := fillAdjointL2 T Y
  have hW : GradMemLpOn U 2 W := (fillAdjointL2_norm T le_rfl hY).1
  have hq : GradMemLpOn U 2 (fun _ => q) := fun i => memLp_const (q i)
  have hi {A B : Vec d → Vec d} (hA : GradMemLpOn U 2 A) (hB : GradMemLpOn U 2 B) :
      Integrable (fun x => vecDot (A x) (B x)) (volumeOn U) :=
    integrableOn_vecDot_of_memVectorL2On hA hB
  have hconst : (∫ x in U, vecDot q (v.grad x)) = ∫ x in U, vecDot q (w.grad x) := by
    have he : ∀ᵐ x ∂volumeOn U, vecDot q (v.grad x) =
        vecDot q (u.toH1Function.grad x) + vecDot q (w.grad x) := by
      filter_upwards [hu] with x hx
      rw [hx, ← PDE.DGNM.vecDot_add_right, sub_add_cancel]
    rw [integral_congr_ae he, integral_add (hi hq u.toH1Function.gradMemL2) (hi hq w.gradMemL2),
      fill_const_dot_h10_eq_zero hfin q u, zero_add]
  have hpair : (∫ x in U, vecDot (W x) (w.grad x)) =
      ∫ x in U, vecDot (Y x) (v.grad x) := by
    calc
      _ = ∫ x in U, vecDot (w.grad x) (W x) :=
        integral_congr_ae (Eventually.of_forall fun x => vecDot_comm _ _)
      _ = ∫ x in U, vecDot (L w.grad x) (Y x) :=
        (fillAdjointL2_pairing hT w.gradMemL2 hY).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hv] with x hx
        rw [hx, vecDot_comm]
  simp only [fill_dot_sub_left]
  rw [integral_sub (hi hW w.gradMemL2) (hi hq w.gradMemL2),
    integral_sub (hi hY v.gradMemL2) (hi hq v.gradMemL2), hpair, hconst]

end IsotropicDrift.Construction

end
