/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.HilbertAdjoint
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Support of the adjoint fill

The pairing transfers vanishing on the holes to annihilation of
fields supported there, and conversely.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U E : Set (Vec d)}

private theorem fillIndicator_gradMemLp (hE : MeasurableSet E) {Y : Vec d → Vec d}
    (hY : GradMemLpOn U 2 Y) : GradMemLpOn U 2 (E.indicator Y) := by
  intro i
  convert (hY i).indicator hE using 1
  funext x
  by_cases hx : x ∈ E <;> simp [hx]

private theorem fill_ae_zero_of_energy_eq_zero {Y : Vec d → Vec d}
    (hY : GradMemLpOn U 2 Y) (h : (∫ x in U, vecDot (Y x) (Y x)) = 0) :
    Y =ᵐ[volumeOn U] 0 := by
  change (∫ x in U, vecNormSq (Y x)) = 0 at h
  rw [setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp hY, pow_eq_zero_iff (by decide)] at h
  have he : hY.toHilbertVectorLp = 0 := norm_eq_zero.mp h
  filter_upwards [hY.coeFn_toHilbertVectorLp, Lp.coeFn_zero (E := HilbertVec d) (p := 2) (μ := volumeOn U)]
    with x hx h0
  rw [he, h0] at hx
  exact (HilbertVec.toVec_toHilbertVec (Y x)).symm.trans
    (congrArg HilbertVec.toVec hx.symm)

/-- The two support properties of the adjoint follow from the two forward
support properties and testing the pairing with square-integrable fields. -/
theorem fillAdjointL2_support (hE : MeasurableSet E)
    {L : (Vec d → Vec d) → Vec d → Vec d} {T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2}
    (hT : ∀ Y : Vec d → Vec d, ∀ hY : GradMemLpOn U 2 Y,
      ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (L Y))
    (hPlateau : ∀ Y, GradMemLpOn U 2 Y → ∀ᵐ x ∂volumeOn U, x ∈ E → L Y x = 0)
    (hKill : ∀ Y, GradMemLpOn U 2 Y →
      (∀ᵐ x ∂volumeOn U, x ∉ E → Y x = 0) → L Y =ᵐ[volumeOn U] 0)
    {Z : Vec d → Vec d} (hZ : GradMemLpOn U 2 Z) :
    (∀ᵐ x ∂volumeOn U, x ∈ E → fillAdjointL2 T Z x = 0) ∧
    ((∀ᵐ x ∂volumeOn U, x ∉ E → Z x = 0) → fillAdjointL2 T Z =ᵐ[volumeOn U] 0) := by
  let W := fillAdjointL2 T Z
  have hW : GradMemLpOn U 2 W := (fillAdjointL2_norm T le_rfl hZ).1
  constructor
  · let V := E.indicator W
    have hV : GradMemLpOn U 2 V := fillIndicator_gradMemLp hE hW
    have hv := hKill V hV (Eventually.of_forall fun x hx => indicator_of_notMem hx W)
    have hleft : (∫ x in U, vecDot (L V x) (Z x)) = 0 := by
      rw [← integral_zero (α := Vec d) (G := ℝ) (μ := volumeOn U)]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx, Pi.zero_apply, PDE.DGNM.vecDot_zero_left]
    have he : (∫ x in U, vecDot (V x) (V x)) = 0 := by
      rw [← hleft, fillAdjointL2_pairing hT hV hZ]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change vecDot (E.indicator W x) (E.indicator W x) = vecDot (E.indicator W x) (W x)
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, PDE.DGNM.vecDot_zero_left, PDE.DGNM.vecDot_zero_left]
    filter_upwards [fill_ae_zero_of_energy_eq_zero hV he] with x hx hxe
    simpa only [V, indicator_of_mem hxe, Pi.zero_apply] using hx
  · intro hz
    have hleft : (∫ x in U, vecDot (L W x) (Z x)) = 0 := by
      rw [← integral_zero (α := Vec d) (G := ℝ) (μ := volumeOn U)]
      apply integral_congr_ae
      filter_upwards [hz, hPlateau W hW] with x hzx hwx
      by_cases hx : x ∈ E
      · rw [hwx hx, PDE.DGNM.vecDot_zero_left]
      · rw [hzx hx, PDE.DGNM.vecDot_zero_right]
    exact fill_ae_zero_of_energy_eq_zero hW ((fillAdjointL2_pairing hT hW hZ).symm.trans hleft)

end IsotropicDrift.Construction

end
